import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s32103 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359035) (lf 891813891624452122) (lf 155653)) (node (lf 35736342749213) (lf 119856096378970) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933595545760) (lf 8634058105779951190060) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140752589668512) (lf 16443113520) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 221195) (lf 3342703) (lf 7305766427282834440228) (lf 221195)) (node (lf 94569074278532) (lf 119856968712216) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259970569) (lf 9150485882748046737466) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638249672) (lf 96766150443016) (lf 15638249672) (lf 15638249672))) (node (node (lf 14027202705) (lf 954848892238331932) (lf 1044949475108126800) (lf 14027202705)) (node (lf 95119232770189) (lf 918820092602056732) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 8265123239698251857992) (lf 5302214727) (lf 5302214727)) (node (lf 134155586912434) (lf 8781415867995595816972) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 101715631349897) (lf 9328951350) (lf 101715631349897) (lf 101715631349897)) (node (lf 11437512780695877238806) (lf 1053952271081603112) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14899888326) (lf 128657491050586) (lf 14899888326) (lf 14899888326)) (node (lf 3293453) (lf 7674728321559367811092) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3227973) (lf 7674584212968361459744) (lf 1597579)) (node (lf 123705863954585) (lf 128652189450340) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235375299) (lf 954865381221548086) (lf 15235375299) (lf 15235375299)) (node (lf 1053968771877191842) (lf 1103496271203270726) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 112710479093893) (lf 3391869) (lf 1044936279760633894) (lf 112710479093893)) (node (lf 26940786663433) (lf 918820090991149084) (lf 26940786663433) (lf 26940786663433)) (node (lf 50033081294923) (lf 119859250413626) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411765419) (lf 114358336749576) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161240211) (lf 112155286634507) (lf 8560199085085080240196) (lf 14161240211)) (node (lf 4228259887) (lf 123155772080156) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412365) (lf 954875277900152908) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007723) (lf 114358605185036) (lf 1007723) (lf 1007723))) (node (node (lf 120409073868947) (lf 12482723851) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399583387) (lf 123152013983784) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 136354877866086) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 87970996813846) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 7305766425083811184672) (lf 11074084997)) (node (lf 8265006124671624741008) (lf 85772107743256) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 117111478853827) (lf 13690830902) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616103) (lf 5682263782215928414216) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302673) (lf 83572212285464) (lf 7453376411968333201450) (lf 1302673)) (node (lf 129204361732267) (lf 8633850931400998748188) (lf 129204361732267) (lf 129204361732267)) (node (lf 1679437) (lf 8265060184905422045248) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 82472767504396) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108525703317) (lf 136348502523944) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 1008900880973791272) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 13691027532) (lf 1728595) (lf 1728595)) (node (lf 17248805055) (lf 6125039689778361270292) (lf 17248805055) (lf 17248805055))) (node (node (lf 88521223397517) (lf 13422911560) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 94564711317548) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1103509461450686476) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 108861718052886) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3457381) (lf 8560036937906308562980) (lf 1368199)) (node (lf 15235113123) (lf 9150422813661565763608) (lf 15235113123) (lf 15235113123)) (node (lf 13490512067) (lf 1117015860944044086) (lf 13490512067) (lf 13490512067)) (node (lf 1071984270166999206) (lf 84671522357256) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 3288473613) (lf 85770966990876) (lf 936853188446388286) (lf 3288473613)) (node (lf 24741897609229) (lf 102265050841116) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1116998268758032448) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 828750301761896460) (lf 974947) (lf 974947))) (node (node (lf 711652314142883974) (lf 1116987274648551468) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 450611) (lf 900822184887795752) (lf 450611) (lf 450611)) (node (lf 1744981) (lf 1035944469373681748) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 828753600833699860) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 981901276328181844) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 109962706092076) (lf 175926223028272) (lf 175926223028272)) (node (lf 1827023) (lf 1103490771094913056) (lf 1827023) (lf 1827023)) (node (lf 3522861) (lf 90170288537626) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286739) (lf 3506491) (lf 104463939911706) (lf 286739)) (node (lf 53328528777241) (lf 1117012563415990362) (lf 53328528777241) (lf 53328528777241)) (node (lf 5033730115) (lf 8634085127377715462188) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 134703329247300) (lf 6913040483) (lf 6913040483))) (node (node (lf 1269899) (lf 3424627) (lf 114360215797796) (lf 1269899)) (node (lf 56628540153895) (lf 9150593950447406153752) (lf 56628540153895) (lf 56628540153895)) (node (lf 110514274869385) (lf 8633995063081749282874) (lf 110514274869385) (lf 110514274869385)) (node (lf 59930564976683) (lf 936849886690279432) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1812111379) (lf 1008892087766876188) (lf 7305793463174249873470) (lf 1812111379)) (node (lf 130304007577765) (lf 8043735265026314502172) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448523) (lf 9150566955237920948296) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 8560081960708442816524) (lf 8121147447) (lf 8121147447))) (node (node (lf 828746454143238280) (lf 1138742) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136352328261784) (lf 1008918473160097832) (lf 136352328261784) (lf 136352328261784)) (node (lf 122059885166742) (lf 15033204832) (lf 122059885166742) (lf 122059885166742)) (node (lf 3260687) (lf 7674755343157132083220) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 7674593220167616217120) (lf 7158066364012550996100)) (node (lf 123705863938201) (lf 15435874315) (lf 123705863938201) (lf 123705863938201)) (node (lf 46734143692867) (lf 1116994970222805046) (lf 46734143692867) (lf 46734143692867)) (node (lf 55531981545509) (lf 1103509465611436106) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7526974222789667537028) (lf 3506557) (lf 7674737338654227218470) (lf 7526974222789667537028)) (node (lf 57727649128485) (lf 85768618180636) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416455883) (lf 9150593969139103825978) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071986469458493610) (lf 6051198665889813790732) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5704425491) (lf 119856096297000) (lf 127556503011396) (lf 5704425491)) (node (lf 4228243495) (lf 10469802012) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573325) (lf 8265123241897275113548) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007709) (lf 828744804740546580) (lf 1007709) (lf 1007709))) (node (node (lf 8043618171440365453450) (lf 900825487650652224) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 126450683117608) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410617757850) (lf 1103472077786349576) (lf 120410617757850) (lf 120410617757850)) (node (lf 3391773) (lf 7305658333195195957270) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 7674728328156437577760) (lf 13221601413)) (node (lf 2885984291) (lf 83569594925080) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 116554944118838) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214782563847118798918) (lf 6272559592575707807752) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1433739) (lf 900803497418096664) (lf 936849889374634032) (lf 1433739)) (node (lf 102816082649251) (lf 864776894657511452) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 8265096213702441074752) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 6493947545257412608012) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7822122132367603810436) (lf 837764092583575563) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416605737) (lf 1116987273641295912) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107586627) (lf 9150639015030982262860) (lf 6107586627) (lf 6107586627)) (node (lf 17181687998) (lf 7010483405318030360596) (lf 17181687998) (lf 17181687998))) (node (node (lf 88521223348365) (lf 981896874993221643) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356211743) (lf 7822257251347178405932) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101321435) (lf 101165002874900) (lf 15101321435) (lf 15101321435)) (node (lf 3522857) (lf 6051252716781923729434) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40134926082057) (lf 3408231) (lf 93469494558756) (lf 40134926082057)) (node (lf 6778298403) (lf 8043681219631762702360) (lf 6778298403) (lf 6778298403)) (node (lf 13893165251) (lf 136347495727158) (lf 13893165251) (lf 13893165251)) (node (lf 66527500755045) (lf 6493992579054663139336) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288604689) (lf 774704900767711243) (lf 909834889216999492) (lf 3288604689)) (node (lf 59926672416805) (lf 8265006121918684200988) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323533) (lf 136352327729216) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007699) (lf 7674566187574735667212) (lf 1007699) (lf 1007699))) (node (node (lf 18143619768329) (lf 105562444922934) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959873587) (lf 1008908577555300392) (lf 3959873587) (lf 3959873587)) (node (lf 1531274456545771588) (lf 126458065109076) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 3449251) (lf 7674593213570546450452) (lf 3449251) (lf 3449251))) (node (node (lf 6375858207) (lf 116554944118795) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421857) (lf 918828888695078956) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332690051105) (lf 792723702625468452) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309873) (lf 91269800181786) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 7674737332057157451802) (lf 1204357)) (node (lf 53330676293649) (lf 1053965465221333003) (lf 53330676293649) (lf 53330676293649)) (node (lf 13356277955) (lf 11543543852) (lf 13356277955) (lf 13356277955)) (node (lf 6913024035) (lf 2007224) (lf 6913024035) (lf 6913024035))) (node (node (lf 42334217805837) (lf 3424633) (lf 127554355527716) (lf 42334217805837)) (node (lf 95668720124038) (lf 1116976278525476888) (lf 95668720124038) (lf 95668720124038)) (node (lf 128106595131529) (lf 8265096210403906191418) (lf 128106595131529) (lf 128106595131529)) (node (lf 109412288176133265261412394) (lf 7305793433487435923464) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10134659219) (lf 10469212171) (lf 7674737351848366751806) (lf 10134659219)) (node (lf 6936768500368374268044) (lf 116558702215196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893198023) (lf 1035937872303915080) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161192) (lf 909828289194442764) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 50031738724379) (lf 954865381221548043) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 981901273039798312) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 128657893703776) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162391) (lf 5903651740395191353366) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3391821) (lf 828759099197227040) (lf 1409392645)) (node (lf 106113677861009) (lf 1117021359509012586) (lf 106113677861009) (lf 106113677861009)) (node (lf 46734412161093) (lf 1116998268757737526) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930162274341) (lf 16443572328) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 139275) (lf 9060024331) (lf 127554489745446) (lf 139275)) (node (lf 10920940888539839889416) (lf 774704901438930972) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 129207314784459) (lf 126456320278586) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742821) (lf 7010429357724455305228) (lf 7315742821) (lf 7315742821))) (node (node (lf 1946329093) (lf 9060515880) (lf 111063962566726) (lf 1946329093)) (node (lf 12819243183) (lf 136349911810076) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556881) (lf 119860458373196) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105581) (lf 6272586620770541846548) (lf 2105581) (lf 2105581))) (node (node (lf 18143888236557) (lf 1116998270033264704) (lf 18143888236557) (lf 18143888236557)) (node (lf 846779546229620890) (lf 15435874344) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6241869901) (lf 1103509461182251016) (lf 6241869901) (lf 6241869901)) (node (lf 3178785) (lf 96767089967126) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 108862389141536) (lf 7231862348606289805445)) (node (lf 11208532131) (lf 8043555118842196099096) (lf 11208532131) (lf 11208532131)) (node (lf 918844288368394372) (lf 1117009263874179126) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777123) (lf 7231790284410349322248) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695879) (lf 981868290710913048) (lf 7305793455477668479024) (lf 1695879)) (node (lf 8633859947400709554314) (lf 1008892084880850972) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 8265123235300205346880) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407411994831) (lf 7305604284502109274124) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 954848893111279748) (lf 954857684640038923) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 106114751783085) (lf 116553870131240) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 8634058127770183745620) (lf 14698586323) (lf 14698586323)) (node (lf 2105569) (lf 87970862596116) (lf 2105569) (lf 2105569))) (node (node (lf 846764701413228684) (lf 112156897542151) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953575611) (lf 7822284272944942678060) (lf 12953575611) (lf 12953575611)) (node (lf 1843423) (lf 1103490770423824406) (lf 1843423) (lf 1843423)) (node (lf 3260715) (lf 7010483408616565243930) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110511187435657) (lf 3359083) (lf 7010555471708161441828) (lf 110511187435657)) (node (lf 6778331173) (lf 9150485864056349065240) (lf 6778331173) (lf 6778331173)) (node (lf 44535120453701) (lf 7822284280641524072506) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500754985) (lf 8560027915313891016712) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10805715085) (lf 837755296490422283) (lf 936857586492899398) (lf 10805715085)) (node (lf 11068532859376786292772) (lf 9150449837458353291292) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1062963875027697804) (lf 112163608428616) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 679987) (lf 90169349013516) (lf 679987) (lf 679987))) (node (node (lf 84122774184073) (lf 116553870131211) (lf 84122774184073) (lf 84122774184073)) (node (lf 3422855189) (lf 1116994970222805032) (lf 3422855189) (lf 3422855189)) (node (lf 1531274456545656852) (lf 8634085152666482901082) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 3178761) (lf 93468420816916) (lf 3178761) (lf 3178761))) (node (node (lf 14966595743) (lf 14227767307) (lf 14966595743) (lf 14966595743)) (node (lf 141300197744801) (lf 8043735273822407524396) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401457348640) (lf 909817292937314340) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3473717) (lf 7453250302382673575962) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 6272631663363885400096) (lf 1335431)) (node (lf 88521357631641) (lf 15033524320) (lf 88521357631641) (lf 88521357631641)) (node (lf 13624729795) (lf 9150638997438796218412) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 16443228222) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293082253) (lf 3539321) (lf 8560081975002093977638) (lf 95118293082253)) (node (lf 1035923583015338118) (lf 136349643374616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044945627757707400) (lf 9150539925943575281722) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307900334283) (lf 7674737322161552801800) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 10403111059) (lf 9060139048) (lf 108864805060676) (lf 10403111059)) (node (lf 8707709974640019669132) (lf 119857237147676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714439) (lf 128656283091016) (lf 16040714439) (lf 16040714439)) (node (lf 140754200461544) (lf 104463000387596) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 120407194837147) (lf 102261292744715) (lf 120407194837147) (lf 120407194837147)) (node (lf 11585104751532957909034) (lf 14227767336) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357895706) (lf 15704342628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293463) (lf 84672461881366) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 891813892027105312) (lf 4630683653)) (node (lf 7084274890716363292816) (lf 702645108377616408) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 55531042021381) (lf 1117002666804314166) (lf 55531042021381) (lf 55531042021381)) (node (lf 13134568224772871192612) (lf 5460866824533992112136) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 647215) (lf 702645113813434392) (lf 12349423658) (lf 647215)) (node (lf 90067113590792198824411146) (lf 7822194192156302082076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634004080183119200394) (lf 109964048269376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315693613) (lf 7674512144379207122956) (lf 7315693613) (lf 7315693613))) (node (node (lf 86321931657363) (lf 128652189450280) (lf 122059347443786) (lf 86321931657363)) (node (lf 16040452267) (lf 900814488306286632) (lf 16040452267) (lf 16040452267)) (node (lf 941365585509941392) (lf 8634085144969901506636) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1941693) (lf 7305604288900155785236) (lf 1941693) (lf 1941693))) (node (node (lf 10478164982626875817996) (lf 1053952273296474184) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953559213) (lf 918828887084285996) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 765688910721662988) (lf 6510321693) (lf 6510321693)) (node (lf 3359011) (lf 999900282413105174) (lf 3359011) (lf 3359011)))) (node (node (node (lf 319495) (lf 3514795) (lf 828753601907441700) (lf 319495)) (node (lf 11476983971) (lf 83569595039768) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 14630469686) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 828744803935240200) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7600842271574581133446) (lf 1035911486239457304) (lf 7674737344151785357360) (lf 7600842271574581133446)) (node (lf 1417261) (lf 1116978477548355612) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 9150593972437638709312) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911055) (lf 8781343810401557757964) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256524826167014998022) (lf 1008900880973791243) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 97318457409680) (lf 128649974431784) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728707) (lf 8486511196778003169364) (lf 1728707) (lf 1728707)) (node (lf 17248821441) (lf 7010501419716539875348) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214846487) (lf 13690830859) (lf 2214846487) (lf 2214846487)) (node (lf 12819325087) (lf 105564659515436) (lf 12819325087) (lf 12819325087)) (node (lf 1827035) (lf 1103490770692259866) (lf 1827035) (lf 1827035)) (node (lf 3391789) (lf 87971265249306) (lf 3391789) (lf 3391789)))) (node (node (node (lf 900803497552822404) (lf 3309933) (lf 891813892295540772) (lf 900803497552822404)) (node (lf 94569074278532) (lf 954846690597830680) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453641) (lf 8265042167208377647162) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500509225) (lf 91268592222216) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11879456905) (lf 918820090991050763) (lf 936859785516154954) (lf 11879456905)) (node (lf 103915728511147) (lf 9150485866255372320796) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465227) (lf 954873078876897352) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 828755799320117260) (lf 2007219) (lf 2007219))) (node (node (lf 101715094462601) (lf 123151745204235) (lf 101715094462601) (lf 101715094462601)) (node (lf 20669825044) (lf 1035933474257109032) (lf 20669825044) (lf 20669825044)) (node (lf 134154714382484) (lf 14630551642) (lf 134154714382484) (lf 134154714382484)) (node (lf 3178765) (lf 12349243412) (lf 3178765) (lf 3178765))) (node (node (lf 12819095703) (lf 1008926169741606923) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 8634031084182186917932) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025113761) (lf 16443031590) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408183) (lf 8560054946807259938842) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 12349292570) (lf 286725)) (node (lf 53328528793629) (lf 1053962168901124186) (lf 53328528793629) (lf 53328528793629)) (node (lf 9445602264933595480224) (lf 119858310889516) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153045214564843680) (lf 11812167728) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 352267) (lf 3482023) (lf 104464611000356) (lf 352267)) (node (lf 11544076420) (lf 9150566928849641881624) (lf 11544076420) (lf 11544076420)) (node (lf 57729796874249) (lf 8043699252721969889338) (lf 57729796874249) (lf 57729796874249)) (node (lf 16644907208) (lf 8560081958509419560968) (lf 16644907208) (lf 16644907208))) (node (node (lf 7674638256168252833928) (lf 981870489734168604) (lf 15570763880) (lf 7674638256168252833928)) (node (lf 130303739125901) (lf 8486421093999130017820) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 981894676641169480) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 828759097855049740) (lf 2040053) (lf 2040053))) (node (node (lf 6789122479188201341064) (lf 128652189450294) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136902151184537) (lf 13422362664) (lf 136902151184537) (lf 136902151184537)) (node (lf 14899888278) (lf 9150639022727563657306) (lf 14899888278) (lf 14899888278)) (node (lf 3162383) (lf 107762072190996) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3293509) (lf 90170691190816) (lf 1335443)) (node (lf 123708011454623) (lf 819211) (lf 123708011454623) (lf 123708011454623)) (node (lf 8338874188302428700867) (lf 1008908577555300406) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139264549) (lf 16443293766) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 112711552835717) (lf 3416479) (lf 1071957877524906022) (lf 112711552835717)) (node (lf 57727649128487) (lf 954848888546983964) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979623499) (lf 9150566947541339553850) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207851638955) (lf 8560226073697495678984) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7748434236364146507923) (lf 116557292929064) (lf 114362363281476) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 9150593952646429409308) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395977) (lf 8634031101774372962380) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007707) (lf 122055186694156) (lf 1007707) (lf 1007707))) (node (node (lf 6862900449933387776138) (lf 12483387450) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276715) (lf 1053965465221333032) (lf 105015911276715) (lf 105015911276715)) (node (lf 122060489244874) (lf 136355146301546) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244315) (lf 6272631657866327261206) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 7674701306558673305632) (lf 13221568645)) (node (lf 8265006124671490523280) (lf 9150287705672744402968) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 117111747289283) (lf 1117004865827602486) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 5903624711100845686792) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433745) (lf 837753102634795032) (lf 7674737340853250474026) (lf 1433745)) (node (lf 102815948431523) (lf 94568469331996) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 112163071557696) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 6051225687487578062860) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108257235077) (lf 136348770959400) (lf 117108257235077) (lf 117108257235077)) (node (lf 1450033) (lf 94564711235624) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1117004865827799116) (lf 6107603027) (lf 6107603027)) (node (lf 16040845503) (lf 6272613642368306118676) (lf 16040845503) (lf 16040845503))) (node (node (lf 103914654638235) (lf 1117002668079775816) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356244535) (lf 1053936877918666796) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034767) (lf 1103466581033435156) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408169) (lf 8191246163922941165590) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1630343) (lf 3506533) (lf 7010528450110397169700) (lf 1630343)) (node (lf 8338730055520019054755) (lf 7822284261949826400280) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893181639) (lf 126450683117622) (lf 13893181639) (lf 13893181639)) (node (lf 1044962122311188646) (lf 828750301493461000) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 5435957261) (lf 85764591550475) (lf 12752191550) (lf 5435957261)) (node (lf 59926403964965) (lf 9150422815860589019164) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871693) (lf 126456722931776) (lf 130305886871693) (lf 130305886871693)) (node (lf 974931) (lf 7010483400919983849484) (lf 974931) (lf 974931))) (node (node (lf 1253401) (lf 1116987274916986924) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 918836583665713192) (lf 483379) (lf 483379)) (node (lf 51132995625029) (lf 1053958868151599188) (lf 51132995625029) (lf 51132995625029)) (node (lf 3260675) (lf 7010510426915794632724) (lf 3260675) (lf 3260675))) (node (node (lf 6375596059) (lf 1008922871206674443) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028256) (lf 7822338316140471222316) (lf 175926223028256) (lf 175926223028256)) (node (lf 1826975) (lf 16442982432) (lf 1826975) (lf 1826975)) (node (lf 3178801) (lf 6272640667264605274138) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 7305793443383040573466) (lf 77978150488493595035746308)) (node (lf 53328528777233) (lf 1117012563684425818) (lf 53328528777233) (lf 53328528777233)) (node (lf 5570601027) (lf 123156845821996) (lf 5570601027) (lf 5570601027)) (node (lf 7181475939) (lf 134703463465030) (lf 7181475939) (lf 7181475939))) (node (node (lf 1400971) (lf 3252619) (lf 8191291207615796346916) (lf 1400971)) (node (lf 30239724199971) (lf 1035911484024848408) (lf 30239724199971) (lf 30239724199971)) (node (lf 128107132035271) (lf 112162668904506) (lf 128107132035271) (lf 128107132035271)) (node (lf 61030076604459) (lf 12349145096) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5570207763) (lf 85771235917852) (lf 107764890763326) (lf 5570207763)) (node (lf 130304007577741) (lf 8265096193911231774748) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 1008916274405441608) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 855785093665898508) (lf 7986798647) (lf 7986798647))) (node (node (lf 828750302635278472) (lf 136348770959414) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16644513944) (lf 112156897542184) (lf 16644513944) (lf 16644513944)) (node (lf 1794139) (lf 1117015860944076896) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 114359142055956) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 3293511) (lf 91270202834976) (lf 872488965)) (node (lf 106113677893777) (lf 15436177510) (lf 106113677893777) (lf 106113677893777)) (node (lf 46734412128323) (lf 918839882200645686) (lf 46734412128323) (lf 46734412128323)) (node (lf 59930430971973) (lf 16443375696) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 7527046280383705464964) (lf 3539325) (lf 108862791794726) (lf 7527046280383705464964)) (node (lf 57727112224777) (lf 1053928081825529884) (lf 57727112224777) (lf 57727112224777)) (node (lf 129206509478091) (lf 1053944574500438074) (lf 129206509478091) (lf 129206509478091)) (node (lf 1062978719843958954) (lf 6124985642184786214924) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1946361877) (lf 123154362794024) (lf 130855037943876) (lf 1946361877)) (node (lf 7449468967) (lf 126454307012636) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573321) (lf 981896875664425036) (lf 123709085573321) (lf 123709085573321)) (node (lf 893021) (lf 82473304375316) (lf 893021) (lf 893021))) (node (node (lf 8043618172539877081226) (lf 954868679756480523) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855787295844221098) (lf 128649974808616) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999919527894007962) (lf 1103478674856214536) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440925) (lf 91269531746326) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3490139) (lf 107762877497376) (lf 11074183301)) (node (lf 6644080675) (lf 1053925882802274328) (lf 6644080675) (lf 6644080675)) (node (lf 117111747289221) (lf 1035944469373550646) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798886) (lf 6493920521460625080328) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695883) (lf 918817895927611416) (lf 12349472816) (lf 1695883)) (node (lf 129204361715875) (lf 900805692213346332) (lf 129204361715875) (lf 129204361715875)) (node (lf 59928820162629) (lf 954868680830386240) (lf 59928820162629) (lf 59928820162629)) (node (lf 1648378493627121710) (lf 828747003226963980) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 954848893111279762) (lf 837764098019508268) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 91880723694654925561987088) (lf 102258474139688) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107586579) (lf 136353133035596) (lf 6107586579) (lf 6107586579)) (node (lf 140753462083774) (lf 7231844334202947633172) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 103914654638221) (lf 981896878281670732) (lf 103914654638221) (lf 103914654638221)) (node (lf 96111964126363120197550110) (lf 8264979109117012951084) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195727) (lf 1103489670777962516) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162411) (lf 6125039693076896153626) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79790579942186610048679940) (lf 3424615) (lf 8191120070829955956772) (lf 79790579942186610048679940)) (node (lf 3020234789) (lf 900803495069286424) (lf 3020234789) (lf 3020234789)) (node (lf 15503777987) (lf 15435874358) (lf 15503777987) (lf 15503777987)) (node (lf 57731273498697) (lf 828752500516749320) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5436088337) (lf 774704907143184412) (lf 936856486981271620) (lf 5436088337)) (node (lf 59926672416781) (lf 864776897073512476) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886822541) (lf 7822338331533634011208) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007667) (lf 87970325725196) (lf 1007667) (lf 1007667))) (node (node (lf 18143619751945) (lf 112155286749195) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824099) (lf 102261292744744) (lf 12550824099) (lf 12550824099)) (node (lf 1531274456545771540) (lf 128657088397396) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 3514795) (lf 91269397528596) (lf 3514795) (lf 3514795))) (node (node (lf 10805829787) (lf 1035944471588290644) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389105) (lf 8486421102795223040044) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 134702523777060) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375413) (lf 6494019610548032061466) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 108861986488346) (lf 1335429)) (node (lf 87045020344130017658339344) (lf 1053965467436007520) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13624713411) (lf 1116987273641754668) (lf 13624713411) (lf 13624713411)) (node (lf 7181459523) (lf 1507451) (lf 7181459523) (lf 7181459523))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 828759099599880230) (lf 80999653353768227677749252)) (node (lf 1035923583015338118) (lf 126454038577176) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035209) (lf 954865382295502906) (lf 128107132035209) (lf 128107132035209)) (node (lf 109412288167125515646877738) (lf 7674728314962298044424) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 10403094675) (lf 10470121500) (lf 108864402407486) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 9150539909450900865052) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972619) (lf 13422592072) (lf 14966972619) (lf 14966972619)) (node (lf 25233924214) (lf 936849886958714892) (lf 25233924214) (lf 25233924214))) (node (node (lf 85231410240267290920763402) (lf 981886979388424203) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576115739) (lf 1008922871206674472) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 9150639026026098540640) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 6272586621870053474326) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483134469) (lf 3490125) (lf 7305703374689027883040) (lf 2483134469)) (node (lf 123705863905425) (lf 1117021359777448042) (lf 123705863905425) (lf 123705863905425)) (node (lf 55530505183301) (lf 981894675969933366) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134568226422340206660) (lf 16443621486) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 385035) (lf 9060139019) (lf 7305703380186586021930) (lf 385035)) (node (lf 10920940892388331913224) (lf 6862963500321660567580) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 129207314800843) (lf 128655343566906) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742797) (lf 7231790286609372577804) (lf 7315742797) (lf 7315742797))) (node (node (lf 5704491029) (lf 6711214091) (lf 114362497499206) (lf 5704491029)) (node (lf 16040468655) (lf 94561624227880) (lf 16040468655) (lf 16040468655)) (node (lf 123709085524113) (lf 9150566957436944203852) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105533) (lf 828747003763834900) (lf 2105533) (lf 2105533))) (node (node (lf 15944730714125) (lf 981894679258415176) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559227) (lf 15704342568) (lf 12953559227) (lf 12953559227)) (node (lf 6241869853) (lf 1103466580496564236) (lf 6241869853) (lf 6241869853)) (node (lf 3211553) (lf 891813891356016662) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1105927) (lf 3408225) (lf 114359947362336) (lf 1105927)) (node (lf 11476967587) (lf 774702705502683160) (lf 11476967587) (lf 11476967587)) (node (lf 954873085387358340) (lf 1008926169741606966) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 128108608643271) (lf 7305577260705321746440) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1433759) (lf 981868290979348504) (lf 7674728336952530599984) (lf 1433759)) (node (lf 8633913991695816810634) (lf 85768618295324) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 100344827939109294114947140) (lf 119859653066816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407411994799) (lf 7453178237092054122508) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1237015) (lf 981879285827190828) (lf 1237015) (lf 1237015)) (node (lf 106114751766673) (lf 123151745204264) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 119860995244116) (lf 14295916739) (lf 14295916739)) (node (lf 2105537) (lf 6125057704176870785044) (lf 2105537) (lf 2105537))) (node (node (lf 846763051944411276) (lf 112156897542155) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575599) (lf 8043645201829859950636) (lf 12953575599) (lf 12953575599)) (node (lf 15101321423) (lf 16442900502) (lf 15101321423) (lf 15101321423)) (node (lf 3309867) (lf 7231844337501482516506) (lf 3309867) (lf 3309867)))) (node (node (node (lf 684626317392527492) (lf 3391851) (lf 7305703376888051138596) (lf 684626317392527492)) (node (lf 6778363941) (lf 112160387203096) (lf 6778363941) (lf 6778363941)) (node (lf 57729259987013) (lf 105565599039546) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 6494001586253917896712) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879456909) (lf 837755301926486044) (lf 13289062470) (lf 11879456909)) (node (lf 11068532857727317475340) (lf 8265042150715703230492) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062962225558880396) (lf 9150503904843137646664) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13651140118577370775602) (lf 8560027917512914272268) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 101715094462613) (lf 116557561364534) (lf 101715094462613) (lf 101715094462613)) (node (lf 20669939748) (lf 918839882200645672) (lf 20669939748) (lf 20669939748)) (node (lf 134154714497220) (lf 123159932829786) (lf 134154714497220) (lf 134154714497220)) (node (lf 3211529) (lf 96766955749396) (lf 3211529) (lf 3211529))) (node (node (lf 10671579287) (lf 14228217940) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171377) (lf 8265096202707324796972) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457250336) (lf 16443015204) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506485) (lf 7674611231267590848538) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 828752502127362080) (lf 1597575)) (node (lf 106113677910173) (lf 126452897726564) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161600707) (lf 136350985551916) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 1103490773510832196) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479126669) (lf 3187075) (lf 891813892429758502) (lf 112710479126669)) (node (lf 26940786663461) (lf 774704900767809564) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044949476249747592) (lf 8265123232001670463546) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307900137643) (lf 108860778528776) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12013723795) (lf 3624206347) (lf 8191246189211708604484) (lf 12013723795)) (node (lf 8707709976289488437388) (lf 9150566931048665137180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845519) (lf 136352864600136) (lf 16040845519) (lf 16040845519)) (node (lf 140754200461496) (lf 107761535320076) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 102814874558611) (lf 1053944576446644282) (lf 102814874558611) (lf 102814874558611)) (node (lf 11585104751532957909018) (lf 1008926169741606952) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584816600607743361050) (lf 1117021358502264932) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326231) (lf 828750302432985110) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 936849888300892192) (lf 4630814725)) (node (lf 8264866511433774596240) (lf 7084252369413516525592) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 97926090784102505085681668) (lf 954875276826345526) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134568226422339960868) (lf 5682227753418909384712) (lf 13134568226422339960868) (lf 13134568226422339960868))) (node (node (lf 81605370723245044590002182) (lf 702645114081869848) (lf 1044936280029069354) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 8043555121041219354652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478226456714) (lf 9150485886046581620800) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7315497005) (lf 81373255860236) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108257235091) (lf 1105960) (lf 122059750096976) (lf 117108257235091)) (node (lf 12819226791) (lf 918828887084204072) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 123158993305676) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140753864851644) (lf 7674539170375017906196) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 10478164980977407000588) (lf 13422362631) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 954857684640120876) (lf 12953559197) (lf 12953559197)) (node (lf 6241820749) (lf 134702523580428) (lf 6241820749) (lf 6241820749)) (node (lf 3227941) (lf 104463671476246) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3375461) (lf 7010510435711887654948) (lf 581639)) (node (lf 12013854883) (lf 10200989720) (lf 12013854883) (lf 12013854883)) (node (lf 43435608825923) (lf 123152013983798) (lf 43435608825923) (lf 43435608825923)) (node (lf 128108608413863) (lf 82472499068936) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187857) (lf 10201653272) (lf 108863462883376) (lf 1187857)) (node (lf 26941055131685) (lf 7084387479601361141788) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323595) (lf 1035933474257403968) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911023) (lf 6051252709085342334988) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256632915856673923078) (lf 1008900883859898412) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105564995960976) (lf 442408) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728659) (lf 8634085149367948017748) (lf 1728659) (lf 1728659)) (node (lf 3162371) (lf 7231862348601457147924) (lf 3162371) (lf 3162371))) (node (node (lf 4228128799) (lf 13691347020) (lf 4228128799) (lf 4228128799)) (node (lf 864796144299262110) (lf 7822320301741961707564) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14967070879) (lf 1103509462390210586) (lf 14967070879) (lf 14967070879)) (node (lf 3440941) (lf 6272631660065350516762) (lf 3440941) (lf 3440941)))) (node (node (node (lf 900803498022609030) (lf 3211631) (lf 936849888569327652) (lf 900803498022609030)) (node (lf 11544076450) (lf 8486457120597125791768) (lf 11544076450) (lf 11544076450)) (node (lf 57729259986953) (lf 900822186766958650) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 8560036922513145774088) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14026940553) (lf 918820095219302428) (lf 13557497930) (lf 14026940553)) (node (lf 97318390292621) (lf 7822338307344378200092) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 8486457146985404858440) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 7453250294686092181516) (lf 1859795) (lf 1859795))) (node (node (lf 88520954912905) (lf 123154631229494) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638307581975) (lf 12885426216) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967005383) (lf 1117012562409193562) (lf 14967005383) (lf 14967005383)) (node (lf 3195149) (lf 104463537258516) (lf 3195149) (lf 3195149))) (node (node (lf 14966579351) (lf 1008926172627337306) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695665) (lf 116559775957036) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345375905) (lf 11141079078) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424567) (lf 7305703371390492999706) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286727) (lf 3440955) (lf 999900282681540634) (lf 286727)) (node (lf 53330676293663) (lf 14630469643) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602263833815416992) (lf 1008900881242652716) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 140752589553824) (lf 1103509463866605616) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 614411) (lf 3359091) (lf 7674737337554715590692) (lf 614411)) (node (lf 1368103) (lf 1008889886126374936) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 918836585276473402) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 882806691161735176) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 981870486713761803) (lf 1044957171689521246) (lf 1204243)) (node (lf 103915728511141) (lf 112160655638556) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731147) (lf 8634058121173113978952) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 7305703363693911605260) (lf 2007253) (lf 2007253))) (node (node (lf 720660063086346376) (lf 1105974) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12886417560) (lf 954875276826345512) (lf 12886417560) (lf 12886417560)) (node (lf 14094483606) (lf 136354072559706) (lf 14094483606) (lf 14094483606)) (node (lf 3211535) (lf 7674737328758622568468) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3162439) (lf 8191093047033168429088) (lf 1597587)) (node (lf 88521223381137) (lf 1138788) (lf 88521223381137) (lf 88521223381137)) (node (lf 1613893) (lf 102261292744758) (lf 1613893) (lf 1613893)) (node (lf 59930162520133) (lf 1103509465343000646) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 112711552966797) (lf 3441021) (lf 7305793449980110340134) (lf 112711552966797)) (node (lf 57727112241161) (lf 981870486713860124) (lf 57727112241161) (lf 57727112241161)) (node (lf 99739700883462732043010058) (lf 1008908577824047162) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458690250) (lf 127552476479496) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1220629) (lf 116553870016523) (lf 8560226106682844512324) (lf 1220629)) (node (lf 4228243499) (lf 1035913683048103964) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395921) (lf 116561923440716) (lf 53331750395921) (lf 53331750395921)) (node (lf 1007675) (lf 5682272796012252938260) (lf 1007675) (lf 1007675))) (node (node (lf 8043492070650799079562) (lf 1116994971229945914) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276699) (lf 15033172008) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060489244826) (lf 16443179131) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277083) (lf 7305649325995941199894) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 104464342564896) (lf 10000375941)) (node (lf 1335331) (lf 774702701744554008) (lf 1335331) (lf 1335331)) (node (lf 117111747322053) (lf 981901273039798326) (lf 117111747322053) (lf 117111747322053)) (node (lf 65428391780423) (lf 6051198663690790535176) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1695889) (lf 837753102903230488) (lf 114360618450986) (lf 1695889)) (node (lf 129204227498147) (lf 9150359765465805717532) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921869) (lf 9150503900445091135552) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307833036972) (lf 6125012663782550487052) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 117108525670533) (lf 94561624227851) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737416622125) (lf 1053936877918584872) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933443) (lf 126457528238156) (lf 5704933443) (lf 5704933443)) (node (lf 17181819102) (lf 6493974571253223391252) (lf 17181819102) (lf 17181819102))) (node (node (lf 86322065875085) (lf 954875276826345483) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244527) (lf 11543167020) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913153249393756454942) (lf 1103472078591655956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3424553) (lf 114359276273686) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1122313) (lf 3539301) (lf 7305676355290286866468) (lf 1122313)) (node (lf 1351717) (lf 105563317338136) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 128649974808630) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071983720075411622) (lf 87970057289736) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 2214731785) (lf 85771235426332) (lf 1044939579503476798) (lf 2214731785)) (node (lf 59926403964941) (lf 7527136358968959959068) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323589) (lf 128655746220096) (lf 130306155323589) (lf 130306155323589)) (node (lf 974899) (lf 7231844329804901122060) (lf 974899) (lf 974899))) (node (node (lf 18143619768341) (lf 102258474139659) (lf 18143619768341) (lf 18143619768341)) (node (lf 417827) (lf 954865381221548072) (lf 417827) (lf 417827)) (node (lf 46734814781461) (lf 14227898452) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293443) (lf 7231871355800711905300) (lf 3293443) (lf 3293443))) (node (node (lf 4228112407) (lf 1008922874092453972) (lf 4228112407) (lf 4228112407)) (node (lf 175926222913568) (lf 8043699245025388494892) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 1103475378200330276) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 828753601236353050) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1106053) (lf 3309887) (lf 8560172040397571784730) (lf 1106053)) (node (lf 53330676293661) (lf 123152013983755) (lf 53330676293661) (lf 53330676293661)) (node (lf 6644342851) (lf 9150593961442522431532) (lf 6644342851) (lf 6644342851)) (node (lf 7181492323) (lf 134703731900490) (lf 7181492323) (lf 7181492323))) (node (node (lf 1663115) (lf 3375481) (lf 8560226089090658467876) (lf 1663115)) (node (lf 88858040197222780681601030) (lf 1053925882802765848) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595147913) (lf 9150503897146556252218) (lf 128106595147913) (lf 128106595147913)) (node (lf 109412288176133265261609034) (lf 1044936277747367944) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1812127763) (lf 1035913685531148316) (lf 8560172060188781084734) (lf 1812127763)) (node (lf 103915460010125) (lf 954848889621086236) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966989007) (lf 123158724870216) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 882806691430170636) (lf 2039929) (lf 2039929))) (node (node (lf 828750302635262088) (lf 864793387331960843) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 136352328261784) (lf 1053954470104891432) (lf 136352328261784) (lf 136352328261784)) (node (lf 51133398278219) (lf 126458870415456) (lf 51133398278219) (lf 51133398278219)) (node (lf 3195157) (lf 8560226080294565445652) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 828755800662294560) (lf 1409359877)) (node (lf 123705863938193) (lf 15704342539) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505150531) (lf 105559827677238) (lf 55530505150531) (lf 55530505150531)) (node (lf 59930430971941) (lf 1103509466014089296) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 7527046286980976582794) (lf 3383707) (lf 114360350015526) (lf 7527046286980976582794)) (node (lf 57727649128457) (lf 10469310492) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410282221763) (lf 12483067962) (lf 120410282221763) (lf 120410282221763)) (node (lf 1071985919098699946) (lf 6272559594774731063308) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 46731190542357) (lf 123151745089547) (lf 8560289157077627813956) (lf 46731190542357)) (node (lf 11879702699) (lf 128653330300956) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556937) (lf 8486484170782192386124) (lf 123709085556937) (lf 123709085556937)) (node (lf 208915397443676) (lf 6051225691885624573972) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1286173) (lf 981890281211904064) (lf 1286173) (lf 1286173)) (node (lf 855787295844221082) (lf 819240) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510321755) (lf 134702523547656) (lf 6510321755) (lf 6510321755)) (node (lf 3490077) (lf 8560036930209727168534) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 7453376406470775062560) (lf 13221666949)) (node (lf 2886000675) (lf 10200875032) (lf 2886000675) (lf 2886000675)) (node (lf 954875284611965122) (lf 1053958868151468086) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 108203214755541699262988326) (lf 828743704423596040) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1302663) (lf 954846692946640920) (lf 1044936280431722544) (lf 1302663)) (node (lf 129205167022243) (lf 918820090991263772) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388872717) (lf 116561118134336) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503516619794991923246) (lf 7010456379322219577356) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 954846693886673028) (lf 900814492802809900) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11215841098488869093392) (lf 105557411676200) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12470404363979179180050) (lf 8265123246295321624660) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 15973728446) (lf 7305631310497920057364) (lf 15973728446) (lf 15973728446))) (node (node (lf 720662262378037388) (lf 1008918473160097803) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691405487) (lf 8633913990591875072044) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321435) (lf 16442884116) (lf 15101321435) (lf 15101321435)) (node (lf 3195179) (lf 6272613645666841002010) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760533807327459983364) (lf 3457383) (lf 8560054952304818077732) (lf 79791760533807327459983364)) (node (lf 55528357437477) (lf 8633977029991542095896) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486430125394151096454) (lf 15704342582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498665) (lf 7010501413119470108680) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5436219409) (lf 85765531074571) (lf 13154844740) (lf 5436219409)) (node (lf 59926403915789) (lf 8486367050803601473564) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062963875027697860) (lf 8043699260418551283784) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 811091) (lf 6272631652368769122316) (lf 811091) (lf 811091))) (node (node (lf 1261025489527668744) (lf 112159514787894) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12550824083) (lf 1053944574500093992) (lf 12550824083) (lf 12550824083)) (node (lf 1531270608053633044) (lf 136353669906516) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3547567) (lf 6494019607249497178132) (lf 3547567) (lf 3547567))) (node (node (lf 10805829783) (lf 1053958870097805396) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389089) (lf 8633995055385167888428) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332555735073) (lf 101166076616740) (lf 53332555735073) (lf 53332555735073)) (node (lf 3391797) (lf 828755800259641370) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 111061009776666) (lf 1597573)) (node (lf 87046200935750735069642768) (lf 15033491552) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161584323) (lf 126455380754476) (lf 14161584323) (lf 14161584323)) (node (lf 7181459491) (lf 134705745166440) (lf 7181459491) (lf 7181459491))) (node (node (lf 81000833945388945089052676) (lf 3473785) (lf 7305703377987562766374) (lf 81000833945388945089052676)) (node (lf 126455045701766) (lf 128653061865496) (lf 126455045701766) (lf 126455045701766)) (node (lf 936859236700815496) (lf 8634031091878768312378) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407546245323) (lf 107761266884616) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 12013707411) (lf 1116978478823964700) (lf 114361960628286) (lf 12013707411)) (node (lf 8707655931444491223180) (lf 8265123215508996046876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714443) (lf 1117002666804543560) (lf 16040714443) (lf 16040714443)) (node (lf 25233924200) (lf 12349177868) (lf 25233924200) (lf 25233924200))) (node (node (lf 85232590957989897410068490) (lf 981886982677020730) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 116554944118824) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961290) (lf 136354475212896) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227927) (lf 828747003898052630) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630618117) (lf 3277139) (lf 96767761055776) (lf 4630618117)) (node (lf 123708011454617) (lf 16643981323) (lf 123708011454617) (lf 123708011454617)) (node (lf 55531042054213) (lf 1008916274136809526) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134568226422340206628) (lf 1103509466953613406) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 647179) (lf 112159246352395) (lf 96768432144426) (lf 647179)) (node (lf 1400875) (lf 7084324429206577840156) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 136351925076026) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315742765) (lf 7305577262904345001996) (lf 7315742765) (lf 7315742765))) (node (node (lf 5704425477) (lf 9328951336) (lf 8560226107782356140102) (lf 5704425477)) (node (lf 11745452199) (lf 837764092583575592) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322191048) (lf 1008918473428697164) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007277) (lf 7010456383720266088468) (lf 2007277) (lf 2007277))) (node (node (lf 18143888187405) (lf 1008916277022687304) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107373) (lf 1117021358502264872) (lf 12685107373) (lf 12685107373)) (node (lf 6510321749) (lf 1103472078054785036) (lf 6510321749) (lf 6510321749)) (node (lf 3244321) (lf 936849887629803542) (lf 3244321) (lf 3244321)))) (node (node (node (lf 73735) (lf 3440993) (lf 6272640672762163413028) (lf 73735)) (node (lf 12013838499) (lf 94568200896536) (lf 12013838499) (lf 12013838499)) (node (lf 954875284410613892) (lf 119853479051318) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608643239) (lf 7674512142180183867400) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695903) (lf 1008889888475185176) (lf 107763951239216) (lf 1695903)) (node (lf 8633913990596238000266) (lf 1035913683047727132) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939109294114947084) (lf 9150566950839874437184) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943823) (lf 7674539165976971395084) (lf 16040943823) (lf 16040943823))) (node (node (lf 30238650343447) (lf 981879282806915083) (lf 30238650343447) (lf 30238650343447)) (node (lf 864788446912544912) (lf 6711328808) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 9150566961834990714964) (lf 14295916691) (lf 14295916691)) (node (lf 17249018081) (lf 6272631656766815633428) (lf 17249018081) (lf 17249018081))) (node (node (lf 846764701413179532) (lf 112159514984524) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953575583) (lf 8265006130714777223212) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 1103469879971020826) (lf 15101321375) (lf 15101321375)) (node (lf 3326251) (lf 7305631313796454940698) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7379382255801213173892) (lf 3457387) (lf 96768029491236) (lf 7379382255801213173892)) (node (lf 6778298373) (lf 9150503878454858579992) (lf 6778298373) (lf 6778298373)) (node (lf 40136939708425) (lf 7822320309438543102010) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738601) (lf 828753600028393480) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14026940557) (lf 864776894657298443) (lf 1044943977549987910) (lf 14026940557)) (node (lf 11068532859376786243596) (lf 900805694092541980) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1062963875027648652) (lf 8043735289215570313288) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007267) (lf 7305658327697637818380) (lf 2007267) (lf 2007267))) (node (node (lf 88520954929289) (lf 119852807667723) (lf 88520954929289) (lf 88520954929289)) (node (lf 20669939732) (lf 954868679756480552) (lf 20669939732) (lf 20669939732)) (node (lf 134154714497172) (lf 9150593986731289870426) (lf 134154714497172) (lf 134154714497172)) (node (lf 3227913) (lf 855785094202769428) (lf 3227913) (lf 3227913))) (node (node (lf 12819095707) (lf 1117009264881107028) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171361) (lf 954857685714108460) (lf 106115557171361) (lf 106115557171361)) (node (lf 1585320401323032608) (lf 1103509463061299236) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3522869) (lf 93468823470106) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 7305649331493499338784) (lf 1204363)) (node (lf 123705863954589) (lf 128649974808583) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235342531) (lf 864793387331960886) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 16443277380) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552868493) (lf 3219847) (lf 936849888703545382) (lf 112711552868493)) (node (lf 22542605918217) (lf 85765531172892) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044949476249731208) (lf 981886980059775034) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407411962059) (lf 8560181037701221892104) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161207443) (lf 9328574504) (lf 8560181070686570725444) (lf 14161207443)) (node (lf 3288719403) (lf 1008892085149630492) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 8043735291414593568844) (lf 1712209) (lf 1712209)) (node (lf 136905574121656) (lf 7674737324360576057356) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 120407060603027) (lf 1053944576715079738) (lf 120407060603027) (lf 120407060603027)) (node (lf 11585104749883086422042) (lf 1053962166686400552) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245066955) (lf 16643981412) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408153) (lf 7305631311597431685142) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3473749) (lf 12349341728) (lf 9463472261)) (node (lf 8265006124671624773784) (lf 702645111464624152) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 97926681079912863791333380) (lf 1008918473160097846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 5903588682303826657288) (lf 1892455) (lf 1892455))) (node (node (lf 1187979) (lf 83571943735320) (lf 107763548586026) (lf 1187979)) (node (lf 90068884532267569981440010) (lf 8264916049926136627228) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058123378647646346) (lf 7822338327135587500096) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429720636300764741676) (lf 5682272791614206427148) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108525670547) (lf 327691) (lf 127557308317776) (lf 117108525670547)) (node (lf 16040452263) (lf 954857684640038952) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322158224) (lf 9150593979034708475980) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17248936159) (lf 84672327663636) (lf 17248936159) (lf 17248936159))) (node (node (lf 10478164982626875768844) (lf 13422878792) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12684992669) (lf 981879282806997036) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 909804098797781004) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 107762206408726) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122439) (lf 3391845) (lf 7305658340891777351716) (lf 1122439)) (node (lf 15235080355) (lf 837753100285984792) (lf 15235080355) (lf 15235080355)) (node (lf 12027628456416746422278) (lf 1053965465221333046) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143297191) (lf 5903651732698609958920) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1140957193) (lf 10201686040) (lf 114361021104176) (lf 1140957193)) (node (lf 26941055131661) (lf 8043618171436002656284) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 1053947873035321408) (lf 114912724082829) (lf 114912724082829)) (node (lf 1076488969238724782) (lf 6125039685380314759180) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10268893331) (lf 11543085067) (lf 10268893331) (lf 10268893331)) (node (lf 105564995944592) (lf 136347495350312) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569923) (lf 123159530176596) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 90169885884436) (lf 3195139) (lf 3195139))) (node (node (lf 6375612447) (lf 981901276059746388) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 8043681230626878980140) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 1103472079396962336) (lf 14967070927) (lf 14967070927)) (node (lf 3457325) (lf 6493992588950267789338) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1138699) (lf 3285391) (lf 12349374500) (lf 1138699)) (node (lf 94569074278532) (lf 116558433779736) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874309) (lf 8486403096093294919738) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080093896) (lf 93467615510536) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 11879587985) (lf 954848891969896476) (lf 1044946176573243466) (lf 11879587985)) (node (lf 130304007577771) (lf 8043699236229295472668) (lf 130304007577771) (lf 130304007577771)) (node (lf 6376005711) (lf 116561655005256) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 93467883945996) (lf 1859763) (lf 1859763))) (node (node (lf 101715631349909) (lf 9060515894) (lf 101715631349909) (lf 101715631349909)) (node (lf 11437512784544503578662) (lf 1116998268757737512) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967005335) (lf 8634112174264247173210) (lf 14967005335) (lf 14967005335)) (node (lf 3244301) (lf 7305793440084505690132) (lf 3244301) (lf 3244301))) (node (node (lf 14966841503) (lf 119855827943514) (lf 14966841503) (lf 14966841503)) (node (lf 141300197630113) (lf 8265123224305089069100) (lf 141300197630113) (lf 141300197630113)) (node (lf 140752589668560) (lf 1103509463195516966) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473719) (lf 96767358402586) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286731) (lf 3473723) (lf 1044936278955327514) (lf 286731)) (node (lf 35736342732825) (lf 14630871130) (lf 35736342732825) (lf 35736342732825)) (node (lf 4765294659) (lf 8486511174787770613804) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 134702926594110) (lf 1859683) (lf 1859683))) (node (node (lf 1155211) (lf 3391859) (lf 108862657576996) (lf 1155211)) (node (lf 30239321546787) (lf 123155503644696) (lf 30239321546787) (lf 30239321546787)) (node (lf 128106595147973) (lf 8486421110491804434490) (lf 128106595147973) (lf 128106595147973)) (node (lf 59930565173323) (lf 891813890416492552) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1543675923) (lf 981870490002604060) (lf 1071984267011932264) (lf 1543675923)) (node (lf 97318390243469) (lf 9150503880653881835548) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 119860189937736) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 96766418878476) (lf 8121147495) (lf 8121147495))) (node (node (lf 828750302635278484) (lf 442379) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16644571321) (lf 981896874993221672) (lf 16644571321) (lf 16644571321)) (node (lf 14899789974) (lf 1053965465221365856) (lf 14899789974) (lf 14899789974)) (node (lf 3244303) (lf 108861583835156) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3211591) (lf 7305658338692754096160) (lf 1597603)) (node (lf 106113677893785) (lf 1053968765970890854) (lf 106113677893785) (lf 106113677893785)) (node (lf 42336097181763) (lf 12482723894) (lf 42336097181763) (lf 42336097181763)) (node (lf 59930162520101) (lf 16443326538) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 6346382602072256233604) (lf 3473789) (lf 107763280150566) (lf 6346382602072256233604)) (node (lf 26940786647049) (lf 1008892084880736284) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291179273090748661770) (lf 123157785346106) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071986469458690218) (lf 5534689831825006821388) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1946329107) (lf 116557561364520) (lf 122058944790596) (lf 1946329107)) (node (lf 7449468971) (lf 1053928081826021404) (lf 7449468971) (lf 7449468971)) (node (lf 114912858317001) (lf 9150539935839179931724) (lf 114912858317001) (lf 114912858317001)) (node (lf 1007725) (lf 5903633724897170210836) (lf 1007725) (lf 1007725))) (node (node (lf 8043618172539944263818) (lf 1116994971498381370) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911211163) (lf 1117015860944044072) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060489179290) (lf 134705744666728) (lf 122060489179290) (lf 122060489179290)) (node (lf 3375389) (lf 90170020102166) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 7305793446681575456800) (lf 11074117765)) (node (lf 2617548835) (lf 954846689523728408) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342661) (lf 1008922871206674486) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808136231) (lf 6124985639985762959368) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302667) (lf 864774700667502616) (lf 882806693846089776) (lf 1302667)) (node (lf 129205167038635) (lf 837755296490635292) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928551710789) (lf 8043735284817523802176) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 6272586616372495335436) (lf 1957999) (lf 1957999))) (node (node (lf 702645114753925252) (lf 94567328563244) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35737416622121) (lf 11543085096) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933395) (lf 128656551526476) (lf 5704933395) (lf 5704933395)) (node (lf 17181819070) (lf 828750302298767380) (lf 17181819070) (lf 17181819070))) (node (node (lf 103914386186381) (lf 954875280517398604) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356211759) (lf 1116987273641377836) (lf 35738356211759) (lf 35738356211759)) (node (lf 1576312652513787934) (lf 1103478675661520916) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3457321) (lf 122055857782806) (lf 3457321) (lf 3457321)))) (node (node (node (lf 22541666230281) (lf 3359079) (lf 7453250307880231714852) (lf 22541666230281)) (node (lf 3020202019) (lf 9150449835259330035736) (lf 3020202019) (lf 3020202019)) (node (lf 15503794375) (lf 819254) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 6125057697579801018376) (lf 1908841) (lf 1908841))) (node (node (lf 3288473609) (lf 774704906874748956) (lf 891820490707484740) (lf 3288473609)) (node (lf 26941055082509) (lf 8043645193033766928412) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 9150639008433912496192) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007715) (lf 7305631306099873546252) (lf 1007715) (lf 1007715))) (node (node (lf 13745439023113) (lf 102263909990454) (lf 13745439023113) (lf 13745439023113)) (node (lf 417811) (lf 981886979388424232) (lf 417811) (lf 417811)) (node (lf 51132995510293) (lf 1117009263874310228) (lf 51132995510293) (lf 51132995510293)) (node (lf 3318163) (lf 7305658332095684329492) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 116557293060180) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421881) (lf 8265060173910305767468) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690051153) (lf 1103478676735262756) (lf 53332690051153) (lf 53332690051153)) (node (lf 3244337) (lf 7305658335394219212826) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 7453376403172240179226) (lf 1138821)) (node (lf 53330676293657) (lf 123154631262304) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033746499) (lf 1053936877919043628) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 134704134553680) (lf 6913024067) (lf 6913024067))) (node (node (lf 1155085) (lf 3408249) (lf 122056797306916) (lf 1155085)) (node (lf 88859811084653856798556166) (lf 10201366552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035269) (lf 8043735281518988918842) (lf 128107132035269) (lf 128107132035269)) (node (lf 109412288176133265261609002) (lf 104462731952136) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 5570224147) (lf 1053928084040663068) (lf 7453376422963449479230) (lf 5570224147)) (node (lf 130303739076749) (lf 8486457122796149047324) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 9150593976835685220424) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161192) (lf 891813890684928012) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1269787) (lf 918836583665713163) (lf 1269787) (lf 1269787)) (node (lf 136352328261784) (lf 13690830888) (lf 136352328261784) (lf 136352328261784)) (node (lf 51133398278171) (lf 9150621011627589025888) (lf 51133398278171) (lf 51133398278171)) (node (lf 3227925) (lf 122055723565076) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 7305676353091263610912) (lf 2483101701)) (node (lf 123708011454621) (lf 15704612970) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042021443) (lf 12885426230) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139018789) (lf 16443490398) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7527046286980775231620) (lf 83571943604235) (lf 122056931524646) (lf 7527046286980775231620)) (node (lf 10920940892388331929636) (lf 1116978477548240924) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 129206375243971) (lf 1116994970223149114) (lf 129206375243971) (lf 129206375243971)) (node (lf 1941613) (lf 828743704692031500) (lf 1941613) (lf 1941613))) (node (node (lf 5704458261) (lf 123154631229480) (lf 8781695121958818873412) (lf 5704458261)) (node (lf 11879702695) (lf 9150638988642703196188) (lf 11879702695) (lf 11879702695)) (node (lf 114912724066449) (lf 8634058123372137234508) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105589) (lf 6125012668180596998164) (lf 2105589) (lf 2105589))) (node (node (lf 18143888236565) (lf 12885426187) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844155546) (lf 136347495727144) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241869909) (lf 16442785800) (lf 6241869909) (lf 6241869909)) (node (lf 3522845) (lf 7305703369191469744150) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221798021) (lf 3162463) (lf 7674737335355692335136) (lf 13221798021)) (node (lf 87650737709102135901454371) (lf 7379472332187444281368) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7822338331541218279556) (lf 14227767350) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118569510) (lf 7010429355525432049672) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1433735) (lf 954846693215076376) (lf 7305766433879904206896) (lf 1433735)) (node (lf 6862972516324592599178) (lf 954848888547098652) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928820162573) (lf 9150539929242110165056) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943847) (lf 7231817308207136849932) (lf 16040943847) (lf 16040943847))) (node (node (lf 954848892909928580) (lf 918828887084204043) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11215908654132681342992) (lf 112155286749224) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1745107) (lf 981901273710936148) (lf 1745107) (lf 1745107)) (node (lf 2105593) (lf 7674566191972782178324) (lf 2105593) (lf 2105593))) (node (node (lf 846764701413228692) (lf 1008918476045942860) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691405471) (lf 102266124582956) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321423) (lf 1103509461987557396) (lf 15101321423) (lf 15101321423)) (node (lf 3244331) (lf 828750302701420570) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760605864921497911300) (lf 3539303) (lf 828759099465662500) (lf 79791760605864921497911300)) (node (lf 2751766533) (lf 109961363914776) (lf 2751766533) (lf 2751766533)) (node (lf 1646665) (lf 16643981366) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 90169080578056) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9731940489) (lf 85771235541020) (lf 1044942878038360132) (lf 9731940489)) (node (lf 11068262641749675245580) (lf 105563585773596) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 936861435992506508) (lf 8265060189303468556360) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811059) (lf 7010501415318493364236) (lf 811059) (lf 811059))) (node (node (lf 88520954929301) (lf 116557292929078) (lf 88520954929301) (lf 88520954929301)) (node (lf 102266595197074) (lf 12482723880) (lf 102266595197074) (lf 102266595197074)) (node (lf 12544200348022960848916) (lf 1008926170010091610) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3383707) (lf 828755799856988180) (lf 3383707) (lf 3383707))) (node (node (lf 12819112095) (lf 1053958870366240852) (lf 12819112095) (lf 12819112095)) (node (lf 106115691323553) (lf 112161729380396) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457348688) (lf 1103490771363348516) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424565) (lf 7010528444612839030810) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 114359544709146) (lf 1204359)) (node (lf 87046201075363972919820304) (lf 15033171979) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235326147) (lf 128654404042796) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 127555697860712) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000834017446539126980612) (lf 3506553) (lf 96768163708966) (lf 81000834017446539126980612)) (node (lf 126455515504774) (lf 9150638986443679940632) (lf 126455515504774) (lf 126455515504774)) (node (lf 8560226109437932765320) (lf 116560715481146) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407546245291) (lf 8560172030501967134728) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14161191059) (lf 94567060045864) (lf 7674737355146901635140) (lf 14161191059)) (node (lf 8707709976289488486540) (lf 981870487385358364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972615) (lf 126457259802696) (lf 14966972615) (lf 14966972615)) (node (lf 141303956185273) (lf 1044936278015803404) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 102815008792731) (lf 1008908580441292858) (lf 102815008792731) (lf 102815008792731)) (node (lf 32439015923739) (lf 1053958868151468072) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 15435874404) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277079) (lf 7305604289999667413014) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483200005) (lf 3375445) (lf 855785095008075808) (lf 2483200005)) (node (lf 123708011454609) (lf 16644137080) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042086981) (lf 13422362678) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134550210374361710628) (lf 1103512766159634536) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 647175) (lf 123154362793995) (lf 8560081977201117233194) (lf 647175)) (node (lf 58827831877675) (lf 7527046286976412385308) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043708269824413548682) (lf 8265042170506912530496) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693645) (lf 7453151215494289850380) (lf 7315693645) (lf 7315693645))) (node (node (lf 83418980732527781374738436) (lf 126452897726504) (lf 127556637229126) (lf 83418980732527781374738436)) (node (lf 12819226795) (lf 864785690750451752) (lf 12819226795) (lf 12819226795)) (node (lf 8265082710607389065360) (lf 8486511192379956658252) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007229) (lf 7231817312605183361044) (lf 2007229) (lf 2007229))) (node (node (lf 10478164982626875818004) (lf 109960491728968) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12685107357) (lf 16643981352) (lf 12685107357) (lf 12685107357)) (node (lf 6510321741) (lf 738667312957390860) (lf 6510321741) (lf 6510321741)) (node (lf 3277089) (lf 12349259798) (lf 3277089) (lf 3277089)))) (node (node (node (lf 188423) (lf 3490145) (lf 6494001601647080685604) (lf 188423)) (node (lf 15235063971) (lf 900803493190090776) (lf 15235063971) (lf 15235063971)) (node (lf 954875284611965060) (lf 1053962166686400566) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 131407277777095) (lf 81372987424776) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695919) (lf 83571944226840) (lf 7453376415266868084784) (lf 1695919)) (node (lf 8633913991695749628042) (lf 10469425180) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100344827939107644646129676) (lf 123158187999296) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943791) (lf 84671790792716) (lf 16040943791) (lf 16040943791))) (node (node (lf 84022336846697872777953286) (lf 981879286095626284) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105564995961004) (lf 126450682740776) (lf 105564995961004) (lf 105564995961004)) (node (lf 1794259) (lf 1008922871475208276) (lf 1794259) (lf 1794259)) (node (lf 17249018049) (lf 6493992585651732906004) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214846491) (lf 1053954472319729740) (lf 2214846491) (lf 2214846491)) (node (lf 12819325103) (lf 864785693166534700) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 1103472078994309146) (lf 14967070927) (lf 14967070927)) (node (lf 3375405) (lf 7674566195271317061658) (lf 3375405) (lf 3375405)))) (node (node (node (lf 900799099506311300) (lf 3539307) (lf 8560081973902582349860) (lf 900799099506311300)) (node (lf 88255274378863047984037892) (lf 8043735262827291246616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874311) (lf 8043681238323460374586) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731139051561) (lf 7305658325498614562824) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10805715081) (lf 864776899690758172) (lf 1071965575314260038) (lf 10805715081)) (node (lf 97318390292645) (lf 109961632350236) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 8265096218100487585864) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 91268860657676) (lf 2007251) (lf 2007251))) (node (node (lf 101715631349911) (lf 119856096297014) (lf 101715631349911) (lf 101715631349911)) (node (lf 169328146415636) (lf 105559827677224) (lf 169328146415636) (lf 169328146415636)) (node (lf 1098995421161226388) (lf 1053962166686482522) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293449) (lf 882806691967041556) (lf 3293449) (lf 3293449))) (node (node (lf 14966579355) (lf 1117009265149542484) (lf 14966579355) (lf 14966579355)) (node (lf 106115557105825) (lf 8486457131592242069548) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345490641) (lf 1044925281758674980) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359031) (lf 8191120065332397817882) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335435) (lf 3195205) (lf 7453223284083444187168) (lf 1335435)) (node (lf 106113677910169) (lf 128649974808587) (lf 106113677910169) (lf 106113677910169)) (node (lf 14161633475) (lf 918836583665713206) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 1103509465208782916) (lf 15772442787) (lf 15772442787))) (node (node (lf 95118293049477) (lf 3375485) (lf 12349390886) (lf 95118293049477)) (node (lf 57727112241189) (lf 864776894657396764) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 8634058113476532584506) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 111059801817096) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12013756563) (lf 105562176487464) (lf 111063828348996) (lf 12013756563)) (node (lf 3288719399) (lf 8486511165991677591580) (lf 3288719399) (lf 3288719399)) (node (lf 44535523156041) (lf 8265096220299510841420) (lf 44535523156041) (lf 44535523156041)) (node (lf 1153058410180968632) (lf 108861046964236) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 120409073885339) (lf 12482723847) (lf 120409073885339) (lf 120409073885339)) (node (lf 105016045559979) (lf 14630469672) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066907) (lf 128658296356966) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490073) (lf 7674566193072293806102) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 1044936279357980704) (lf 10000343173)) (node (lf 8265006124671624773776) (lf 8486204919017992585240) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 112713432342723) (lf 112156897542198) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029942616135) (lf 76974940848136) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187975) (lf 83571943850008) (lf 8560172049193664806954) (lf 1187975)) (node (lf 102816082665643) (lf 774704904525938716) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478159274122) (lf 8043699256020504772672) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726093) (lf 6272568601973985820684) (lf 15906726093) (lf 15906726093))) (node (node (lf 86321931657349) (lf 1138728) (lf 130855843250256) (lf 86321931657349)) (node (lf 16040583343) (lf 981879282806915112) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229187940496) (lf 1053954470105088076) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17248936127) (lf 6051252713483388846100) (lf 17248936127) (lf 17248936127))) (node (node (lf 88521223397525) (lf 13422362635) (lf 88521223397525) (lf 88521223397525)) (node (lf 864795044787617948) (lf 1008900880973873196) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6241755165) (lf 16442818572) (lf 6241755165) (lf 6241755165)) (node (lf 3227943) (lf 7674737329858134196246) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1237127) (lf 3424613) (lf 91270471270436) (lf 1237127)) (node (lf 12013887651) (lf 102264782405656) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 15033172022) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071984270166999238) (lf 6272586614173472079880) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 2214731789) (lf 1116976279532273688) (lf 122057602613296) (lf 2214731789)) (node (lf 59926672416811) (lf 8264979100320919928860) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871749) (lf 12885721152) (lf 130305886871749) (lf 130305886871749)) (node (lf 1007735) (lf 6272613637970259607564) (lf 1007735) (lf 1007735))) (node (node (lf 10671562903) (lf 11543863340) (lf 10671562903) (lf 10671562903)) (node (lf 1466419) (lf 864793387331960872) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 9150593983432754987092) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 6494001592850987663380) (lf 3227907) (lf 3227907))) (node (node (lf 2080595991) (lf 981901273039798283) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 8265042159511796252716) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070879) (lf 134702523744288) (lf 14967070879) (lf 14967070879)) (node (lf 3506477) (lf 7305649328194964455450) (lf 3506477) (lf 3506477)))) (node (node (node (lf 106507) (lf 3309935) (lf 1044936279626416164) (lf 106507)) (node (lf 11074289796) (lf 9150539907251877609496) (lf 11074289796) (lf 11074289796)) (node (lf 44535120437257) (lf 109963645616186) (lf 44535120437257) (lf 44535120437257)) (node (lf 16644907238) (lf 828759097586614280) (lf 16644907238) (lf 16644907238))) (node (node (lf 14027071633) (lf 954848888546885643) (lf 13960151120) (lf 14027071633)) (node (lf 103915460059301) (lf 8265060165114212745244) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449747535) (lf 9150539933640156676168) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 8560054939110678544396) (lf 1728691) (lf 1728691))) (node (node (lf 101715094446217) (lf 6711328779) (lf 101715094446217) (lf 101715094446217)) (node (lf 11437512784544503578646) (lf 109957874253864) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14966907031) (lf 126458467762266) (lf 14966907031) (lf 14966907031)) (node (lf 3260685) (lf 7453367392674450538516) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 119853479051275) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545776) (lf 8486484153190006341676) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123709957996704) (lf 1103509463463952426) (lf 123709957996704) (lf 123709957996704)) (node (lf 3522871) (lf 855785094605422618) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p32103 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7b402f816f241104260408109035e064a94cc61d00514a5e2738538a49b1fc43eec8830fb948ae073922aa46b13a42fd41758d860c4a039c05f03da05d403942bd810607841ca82bd03251e9601e805f24690d3614d834c857b0af492687a4a52b03fc29c480d90a220328d5c04123551e8644d87a0a527041c0b28156a5230c64947c0f306b54a3604481f724f94a2e0898028a51309c48a9528784a209fa942c15f0b094a0e2338584a2af022c8ab52818a2e19923c4c03d109d02ee3c480baa46b05e491a527f8082213a93ec10124f7143406c5221a442025a039c161002201ca1efc3df042549e628c8588a4ef20943b85275898214e2939c08b065a036225dc08d097549c607e823a897f023425f526f818a035c1ac400186f60002932d265097d49b60158096a4d703141ad52698eea1f3a933c4f900aa103c23c845ea4cb006c06c415980aa05a40ac52638182034c1ac524f82d2493a3c1c7830175481e16c834c910f228c44386f28f83015414e802f00d500260b480e505420c7c000c055000221443e0828d0012000c903400180aa1ddc3cc8000a4c30304069835aa4bf0b641aa47d390a21f4a905c08b241520864458820a4bb094c18b525b822248da416c80f1059488691080baa4b3011c180825304f11e163c280baa4af491c1f25255a466084a929c05501ba024c03692518eea1df28eec06123b90ae604182b8a3ab0d241f247c5a3aa1f12401c8a31005493e02a80e503b2084c0ab87950f69493643e87d0a49703f41ad52498fa621443c0430781e60c1c1aa5227810e03cc1839226a48f224440a4291865e0a42388c711248b1cb444788a31141490e3f887c791061f1a8fcc17d080547b62a185af23d91dae3b5883ea3bb0cbc8fc484591462112400d1dd1001224644988909073228c41c524186c60dd291fc3e10edf1dbc400523d86c60dca91dc66922a501ce07b817500e548e628780d8a46f017c0fc8160a45f0d8c91747cb91361f2a91ac0ef00e51efe44587bea4671ed43bac88b0ee948ae02c82a1245548c602b8158a45f0dcc8e9839aa45b22b440047e5a3c61c423bdc7e50ef51f363e687e58fca0d328cbc03f232d48ae016806aa45322743bd47e38fc60d328adc6f30e5a456c44252018de6480442d5227808e029a912c89d0f99488e1178404a4431e0c44d8778a43f0384173834ca43b00f401f81d28f0f1e1c05d4829911620a2000c06b0002055a3f2c89d0fc9486e04692198a1203623f4c7e901751e2e3c580ba8f2b222c3ca47e98f2a222c3c3478b8f121e5c0ab434f81761e2c1a787678ece1fa23c8c89b0f2147f605d91fd0ee1485e19d921580c20a42909c87d0f49480e0bc85848f7b480c3de521183be055a907c89b0f79483602e8072a417094c16b4825913620920d3c089034d1d8605d87870ec21e540ac520982220582903c15700d648163c8920391361dc23c6c89d0f19480645688848507022c141518b811a462a439c8a310e50a0e19b82d284f709ec00982828357022408c81aaa3ff0d2c3f1c0bb0fc647f644d8782a3f7018419d91f984a20a4203cc05d00f1227e44f872ca3ef03e41ac51f5811206aa8f9c4590b091ffe38284450ae51db63b687fea3a7474c400471b8e0a1c6a8f8c25b04ba1c028ddc3bb237547be381867b0e3147b62b591eb907e1c4c3b5c76b112d47a62dc82090be1479e04d84f4a3cb06440db51e3911e1fb645187ec8ed322443b4881507c147861a183e090234634014476f8ede204213ec04704f9477e10783e2a3bb1dbc40883e2a3b70f8c1bf88110fef22b43fb51d9841a0f8a8ebc7050a9e05042ba47ef8fde0f8c8eac7691029474e45687eaa3a30dd48c7c72d231e1fba8e7c36105120df2444c8890de547363d5883b912620ea421c843115a1e9a3cfc76b0f3d472e42588591011472641b91c7915a210a8e2c3ad075e0dac16851c38f56470644987eea37f008c0128620a37b098419c82d0a37708ac04d81d0a3731bd48af51b7866e0b3a8dac33505a146ce2f7853f9122224c42a45358a6a031429f51b184aa094c1d851af875a0ec40458253066e0b428d6c3d1075946ae02e80f900e545be20c916ea35302342888419097d469e0b78111028d46966a08d4b0cd235128d1cea108ee3a6a8d0c34d0f7a226c3f1519f876a0ec28cec75323370ee439d5199818a035411d519780ba03dc0bd80748f2f21f43cb519588da194c38051938c764646396885f231f224c452518d84aa095c380518b8a2612fa8c4d1890d861afc31c860b182d46263618c10a30f306c8c2c3b51969460e28d80d8a3031bec2c1471f8eae1c7a427c0f700ba060403942439136213a11ec243018208f28bfc05d092601da8bec7030e3545ee2fc91798a1a14f28bbc35b22eb034c11f517380ba03e403b517181fa0fe41ad516f811a144425b45fb8bf61cea2fbc5f70e7545b60f88239047645ae3ac873aa2d3023420984d90a1212da8b3c72d07c222844518812a2cb1b0c37b9163877a1cea8b0c6f722bf0eec39d515d8e5a210c8adc8ad113d456634b915786720b4a8aac259059d454e388863522a3223c42ec8a310b9453e2d68596a29b14ac29980d8a29704840d251498cf21c528a3c7090e2545162a985550051450e392836907860e6214cc259066a0a628a0c289055d) (ReplayFast.packedGroup 6 0x4df61c1917ca6f71064236537986ee115e3778638889b113400a8456a6ef03d4055537586c21fd41b95373907e21e29b8c5ad0be14dbe2a88574a6db1ac498d536b9072217431986ed0ad14da62dd843709ad4d9e2a88576a6cb02949b1c19f03a54d863dc88710d254d7e2a78574a6bb12c4977535b900a47049205359858e467a9abc5c10b494d561178400a6a712c42d15351884a15ca9a7c19f0b494d36423934b907615aa9a4c88f0e254d1e448856b0dc61c4a9a1d34306e94d160a28576a62f16e498b53438dca1c4a9a0c56b0ad2049421281d509ea07fc28e85f4a67f15442d1533d833e4cee2ab85a4a6730ed439d53118b5e4c4299bd24707c50876116821d01b14cd60a08574a6670cfc36e5331826606ea997c7e105e54cb643887b8a6570f041f15329a45a1e9a993c2c70d4d4c9639686df0e254c8e44f8363245a0e72990c5d90e914c7e16383aaa63b0d8c1ce531b810a020c9895319a48a1c4a98bc08100fe4c5610681b8a627182c34953118a86166a987c08701e20362986d1bb0776036404381d0a61701240545309809609fa983c2ad081e11ec22f927700dd49ee0f880ff24f54c163c88778a607185c3525301a1b611d486a52ff807a02a297ec3330a1e1b7297dc5d725f3155c2d152f783e604640d152f58d8613ca979c59f22954bc6198835882af07941bd8156a5df155c2e485a2831b06340b052ed822607ac0df81a2a5d7038c01a84cd012d4ba60d181a70242168a94cc61f25314b9e3108700a5cb034c0b0441d8ba217f220dc41d08361c02971c33107d64b72970c3fd07ee1cea96fc50b08d91ef62a78572851b091c3e087bd05194b76080835aa5b703041ed52d980be07e406c52d787e61cea96ac7510ba21d22969c02b08fe1334036925101294b460888173028d4b3e0fd8160a59b1afc35552cb8daa1d12964c179246e004490652c783f20cc41f583daa52700fc94952c586660d62961c3270f0d4b063a98746a57f0c2c39d52bd83fa0f6a95dc3cf01b14ae619881fd24f9460e0fe91829137092415d889b04ed4ade30b86aaa56b153c3ff52b3880e117294ec1f900be4a72958c41508a5460e19f9182a55f1e3c3be52ada46608528a7c02b01ba453a955c363073145fe07d917ea553009c13f52a7a31a09fa449d2310f2f1e5c3b1430f81e2224a186c30f061a1cea952d22d113d05660ac8770a343468414747a181d21e82949c17f241949b643e86caa4a7006413c5235a31a0a02917c519082211b2910c6f30fd548461ed833f0e8948163608312862b04440b04311862a1ce418847cd8d7e1cea3d0c31d0f991dfe08b8700821b04340eb87790efe1e843db819304260e441ee83da82b31e440ac519581ea139c05551898822114a8bbc6c1062d453e0499249057522b63ca92308f9b1f3415d44178e5a206c1f14415882e105438048ab808e0c3c27580aa915301ac9029210914f1d3c8be48a58ea217443a248a386e622861be889d8fee1faa44dc7bb0f9d05ee07b817b007e4832449c53d246a14e2445c07f244122263579188864b018c8ca42bd864a0af2442c07f24a5220e07e917691030764949415983b20562004c1d9001121fe03f926c90eb1c94917406f80aa01ba035c05500d501b602a806c8d231c8434846938e421a4a347c7210d1d1a36390868c8b331c8c2cc45958e4616520c9c08103250a3602c828c812f01fc04b42bb81060aea0cac0810329117e02d845e812701fc04944a7810a129a22ec05b08b90a3e02c828e82b7015c0ad415780ae055a252c0850949025603f809487331c941cc459b8e46166a2cbc7230b2d21ae391914e873b1c941ce439b8e4a0e6a42fc89311112166449886a8ff7224c3fd48359126217a418c8a31069207645188308fb3228c3ec47a991461ea23afc88b0ebd1eee44587ba8f1f222c3c7478391361e0a3adc89b0eb5206e40e881a9017207440547f5903a1fd23f0c81d0fc11f2640e87c88f5f20743d7485790b2215a425c859109520fe42c883e9067216441947ad90b21eb2438c88310e921b6441886c90c3220c43046f3915a1bca127c8ad049d219e456887090a322b4433480f901e220235ec8510d7921f6428887e8a9b21f42a647b790fa1eda3aec89d0eb9207e44e881e8e5b22ac396487991521cb241ac8a10e591ee6453872c8ecb229439646f3910a1bca35ec8790d79153641a854c849f1ee4127400b8eca002a3b1c76300151d7e3af800a8ebb1d74005475b8eb6002a904c0e500aa4822908c10d00ae4842084c1d702114a8e077803d24190a460308290a37b022c8de51b5811646d28dbc08b236d1c7e381871ea2f703fc8bd44b7811a12da057c087015d02ae04380aa8973023425c44bd811a12f214ac06105290a4e0308292852f018414b42d781160b5a167c08b059d0b4604582d085a7022c16951558116455216ac08b05a91c6638187188aeb1c142ba515981164562236c06308d9058602f816080eb017403a407b80ba01ea054c0870151029e04380a6815b021c05645798e0a15e22b9c7050ae515de382857680ef017403b471d8e061c728a5c0892295069604481a4834702240d141a9811206a2950c17324b545ce02091728533018414c529f8ea21cea94ec33f24714a6e2da915aa4ab017c0f6817702c1482692a806a82df)) (q (ReplayFast.packedGroup 6 0x4bbc7c8897a919f23bc2de80c7017a02340ff823b036e06449778976917722ec0958133119d22ee45d812f1201231604688d3118a16f42d785b5120e4bbc48448d3803a0e0c00781470192007c90a8651018e02f448088d31fba08ea469c9270706233c05e800f241a021c0448ea711a605a472b48c5918a23cc1b483750fe620fc2b58543280a241a469cf411c863c9c1bd82a11e920fac7a248c5803a0e0c007814711a60d841ba87f3107e231404692ef132a3c962a1856a918b231406380bd132e08ec7c848d3803a0e0c00781470192007c90a80bd0ca2031ca0288d31fba08ec9fb81911f2227ea753cf251d4e06c47934fdd8ca21d5c06580210e324b5445285d107da161c2ff8657091611b2469c3690112234c1ba81910fd63c94797922d06f60e6a7c8c2091ea13b8e2d6872c9d7b15ac505c37513631fd442049ad9d8e0b9c7f5498b810e022c0448ec31fb60b747ee49638aa216a24a3c2270715250e1dd80870116022418883f903a123de007801f04f123aea10837b1e4a3e440da8ebc8ca3031c043801d011605844d193f3128e23dc32888eb280a262c963838312862454505819110ea0994135831112c5262e32889471e6a28da4b4c02b00d523ae00e80c702c223ac79a8915010e02247718fff02de40da475c383135a2452328c8f7128e4fcc4d1801d018e05840a980c9017a021c045801f07b625a41b4898b135a2454472836f0ca20dfc3fc87ed06e6099413588eb121b0d6c18846518e061c2c486874f0e8e1d2438c857d0ca21c024c5c8a7122a0224a028a0b03223ffa4b4c01d018e058405e88ef131626b48be8755280a08fc4b48976935b05dc0b98eb091ef251c9f989a3003a031c0b080bd078250144d688f703224ff496a823f13621d3c8be817327ed508604380891f963cbc0da8ec49363262c1e189b0a7fb1d4c9fe52a58e4a4a941ce541f8772021c007808b003e507613f8318a80321c440353fd818e00740b0937d128e28da47bc8ef122a0f0c47b940126f926b6505897727fa0f0c8be83831359506e3dc88610c653cc6043808b01123b1c7e681b51e615066438868ea82f0c5ca08c0c9017a0d6a9ffc00f003e09fa9f3d32d0d1d3f461bf8f79a7fe1c3a7b8c72510613c2e51786b512bd3b8e04380891e153b3651286b1145d3ac604380891d623b324b4c08911de25a44bd8191041a3f424a3d40527e6268c0a989471ef225dc48383691dc60f04a0a4ee39dc63dc4a0d93f69ee3021c04583951dfa06cc7b84ee3810e4f9c7bd81b31e313ac67588f4903663b8a9f3c08920113de6063894727e6268c0648f7907b64f9c96a80c7017a08fca0c53e78e120da40a993e711ee0f0ca0853e7803a06449f393f69ef3031c00e81611ef2438e3ac8235281d3b367668fd09ef300744a393f31346054c0438089282e49547bc90e2a83700749f3d25527cd438e87188eea82f251c9f989a3282e5066a0c88eea82f4d7ca0b941983224fde043808927ee3cf2a0bc70906d21c9448489010b5a150c8a3888f0fda221c418923d0c4e242a871d4170782438aa0bc369282b1c24a08c37f0e264ffe3b68898a7ef3f640da8ed6928f031ca0293f31346054c0648125280e4ffc1e083db28224fdc39288ef0b6606441b1839b10161cb4357940d233a251aa09c01d001e053aa08c12527ee25daa07c5d10c01503635c8980a81714f4278540986c64742a03c01d001e1c140a753fd87864ff2a02c08d0112500e2ab85a8a8031d4c47b53ff818e00740b0817321c6268a9fec75313594fee015806d24a221fa9f9c9a3003a031c0b093f321c6007406381610192021c04483db07764fe611381d0a7ef1c241b48375113a0dfa9fac087011208a40e850e38116022480190b9072a438a9f9c087011205dc0b981cca7e3021c04481d0a7df1dac2b54ed5836a06bc76a53ed85b24fae06480bd06b14d2e9a58764a7d34dcc2b453e7810e02247bc4f358eae45f2766cf35036a3b32758c1af03623ac2775c1b31dd53c2e7ff8f0b03663dd281bcf0b036240da7bccf79200606cc78a53e5865e0a4a9f1c7ed10620bb41bc53e184be098438053df8e0209841d8429384a20a4a9eed377077a02a29edc059048e1d6a9ecc1f5074e068a9ebc0fd27ab07bc06c53d387f20d5a9e8c0fd279f07c406c53cd865a0d6285ed0bd065a43529e5c1ef06620fbc1ed53c9808201d29e3c6731a2d4f1633786691a254f0e8a8870ea767017c9d953c18c1618e29dfd3a701b202241d84eb3898a130c75953b9a7720e329ded245228d4ee60f793b8a7771ab435f84b6a7734ed412053b782ce3ec29dac755070a45f29d9c0630b0d4ec628c8744a4930b7492453af80960532924c09324920ae29d6c33107b54eae16e922b24a2024a9d4c85710f14e9e045833701b14e9635f86a6a74717648fa53a18ba2160a9cfc11f23e91d8602b8760a4d349a415c539d85ba4e6e12682b8a7331d443a2539786a60ee4361809d062d4dee18e824905b60aea3bdc77b012d1fa6288937a82b707643f4815aa72b07d41d3833707b54e4e1d391b686bb0c2c07980aa86af0d740618356a723470440a538f814a07529c6c405257218129c5c6090c694e26428885aa70f1d5c39d41518226068a0a5c1510022052a9c2c5510ffd4e0e2a88572a70303d429d537f8eae) (ReplayFast.packedGroup 6 0x233247ec12b025e23f26eac27304d624c26e1c88f10ba18ca50cc6b7143121063ac919a907b00fc03c456d886a20f42b686ed0de218e449a8374907b20f442088610fea4de26d9c60b0c6528be37186e51d7928ae2ab85a30fd2162250cc4330ce618ca509c1ef274d27ee25884f293cb04f40ea49cf877a1b0c052831685eb1ae4136834905e926b602480ae9317023404592b68e3f164479a871e930715048ad471f8cfe1c7c064801f242a16444c4893f14560a24850497b8eae1c6238fc6670b221c7c4728a3692ef119c33149738eca25b68e0837285c70b8c4d1495f8e1618348ad48bb82662452171c2e3117628da489c60922b5243e04680890b4d240600f92149177164479a42e5a75217c2171c9890ca216444af82e311762404489890f0192021c045801f011216cc0c883690e4a3fb47658f9505ca1cb4405839b06f648547f2495b8a9e4e82480c95f05c6164445d8913120227cc15b86b506d2021c00e800f011616f4952895b1df206c40d9902d1ede08d40a4495b86d21ad415b85bd254a0644a0289fa9203257c17188bb12261c9448089e50b7a283c35c88ef8e5a1fd4477490192be0b8c2c888bb1226021c044890113de234c4e380911d9606444ca89e092030b8c45d89130e4a16f448087091e164c62485c235120f14b4302490192be0b8c45d891311a6276c2c88087011202447658191132a281a469c08d010e008400786bf12b5230641f8568917723ec50c42e392be22ec46088d305c523be139923c91a7231439288d3120e16b48a3888f10621ae448548d3810e02241dd81d3024a233e427914685c7230417188cf0b6a16b4a0289e0919f0bb40ff8725011a021c4bd88570bea14748a3888f10621abc35d84f111a50bb61dd93f085c7164446087090e4a021c04589010b6a1c4c44787ed106248f417682e31df123062f288ef0776233a45dc95f0b2219440458089131626b44b988c512ee064445d896d1fea0adc4c148bb835a179406380bd011222ec460496d8a9e1c14043808b01123b5c7fa809105ba0b844b68ffd1fc21ffc35f92e122e6062a4d6c5b912be1c9451286b92779262e4af85910b7225ec41f8561035a1c94043801d001e04cc0a7856b0dc61c4c75793e3111d25ee392889710f2451ca0649679e8e3ccc0d88eae917708ec1048fce909f223c3f692408b2319442c88a37109e268c45d895e92b713cc278852d08a5255e1ba894b8fea226438948bb9286032400f921513120fac1fc88bb0772021c045801f144a4c244a583189177021c04481cd1226259c75883951175252e49f87090d5e1b0451782710c1624fc33a91529287021c04593ff062124e631a893590c21fc2497c36102560dd248ec36106e9213e42789a291f70eec04380891295233e392940d12f6233c92089430fea25cc39688c50b5a25da475cf3f03623aa2472c93f0cea289245dc087011223ac758484f8ca2164416c800f11f60fe41f6884f117623944e788f713152396064801f242a022c0448f931fc63fac7f78e5f06f6247245dc8bb11ca249e11a838a923b0a8448e48e587da0fe4064801f242a0b64043800f04f2239449c8927072a24d449749398e4a24744bd940d0b7209ac494d18f2479249e16c800f003e09e40458935124d23ee3288591146e22ec494895b11f6244c4b381912826243e4628a0691f70b6406480bd11ee243c1ac88fa921f0adc49c826b135923eea02895711f61afc3a9890e91f723ec0c889ca935b260c3848713111e1fb491e495b85b2003c00f895b27da273c13c898a92b7032416c80bd010e022c0448ec711ee3f6c17383591fd524a6043808b01120fcc4ad8929135a273e043808905c20b6c764492987ce0fcc47281911252273c4b3495b87ce0fcc47282d9001e007c13c898b0322256c49489cf872a3ac2472c2d9001e007c13c80c9242a021c04588ef11ca09ac4c58927072a24be77782dd20e124a616c800f003e09e41f983e70192485405e9413252623144bb892f125124d613582731269265e3058634932b023404485cd0b4d259e0458f3112ce06c40d98f4292cf3cc4043808b1d5a06bc76f495b810e022c77681b12031243e046800f0116007c044873b0dee1bd4a03827f0b521aac487895b1406259c494490f801e007c13f808b11ca243c4b3c26b056e37924adc087011206446d98dc3036a37524abca071226021c0458089032202444c58ec905b63b1a4a5c22f03a1250e2da88790eca20fc9a348d38d72275245dc3bb010e02249fc838a8b231d5c1c188bb07764fc411788d307060eec9f8822f07f21d5c3818087011223cc462873b03a61abc09285911286252c4ab895b0e4a49042d6918e9287003c00f827f128516463578361001e007c16c827906ea1fd450387230b221cb2497c08b04d6262c493839520b639b41509070924f418c7d1837b20a91646046808b0b6216b44cb892f139e09ac35f898b1426164415b906691e7021c00e800f011223ca484c4a30b29234e043801d001e02244b3897b06c6233c1ba87f511a623ce0a681d291a71c9438188c50e7625dc3578ee28d230adc34848cf810e022409281d291770e0c45d801d001e051c9af48c5811a02244b148bb803a0e0c0078147117623144b388c111de25cc1b183750b7a1fcc3d6883f119e15ac046854312ee))) (q (q (ReplayFast.packedGroup 6 0x3e1282ec46f1ff9415600d800d08a53f5681b9054926f06d449b4f7d9efa3f540d98ee69efb06d40d78ed09cef05a47954e5d80c6017c7ce81671e99394e25886a49c73394c23f8e3908de39720adc37b0652056a72ec0630036003488c8dd508a5394e71c8e4380ba018c74d4e3d8d86029427a4e399c7238ee087846f0d0538e623b847900ba3a926fdc88f13d71fb41b9484f909e1c524c2c9851c8638e40d88e40930b261471e81b31cb926160da81af1c7525f613986b90c7524de04a92af026d24c61db919a924709c41b9491988f211fc7be48d99ca611c472848d780be017494948c993d6248a1f9c47908fe439a087c9190eae1c64087893111ae0fcc46448d7926219ec1f988d911ad0fce49d891907e601840068019256e09fc49b92e120be0fe41539096926f0a74150934707f241d248fc12f0ae12466498937887e724c406780cd017e018402e800d003239e445383f3048239941ad8e8104fe39bc14d891f11790fce02e8017001a0fcc45e8dd5029a248c0978e5687e7018402e8e7900be396c006801904fe39bc14d8e8107d63a3c1bd827112f9043e498805d021e1c0c05f806300c2006c006801908de229c3a7898512323a6c73c84711d2a24ec13f84511cde0a6c74083eb07e61d1c39d86c325892466031806100be11e449b8fc121560fb446d911300d20dec48c4985819a02fc120893711b6033405f824100ba399402f8e5b002e00340b292c71cad24de46d806300be11e47e0816920a124c64538383125724ec06780bf00c20174006801904fe24ac73c8e6f05364e82495c0cf017e0184006801904fe24ac82f82a7274524ae06780bf053a0a841ad9074922f018c030805d1cee417415390949163018c02f8584903f0a244c2410fa71e058c3a78719122e033c05f805d001a00649f9867b06b609fc087893b276e18a614d829d1d0110ee49a8372821f003400c827f017e033c1ad846f01a2018c030805f00ba014c73c8dfb215a3eac855905f212e123c29d802f054e039c85384c100da22c44958919126e24c420386290c621dc43b9870b06c209a43ad881f021e4a6c21d53b780ba39bc84482a1276d44fe031805f1f8a44cc1bd8647222a1d0c89f53f381a2033c05f806100ba0d6c29e8ea1215a4374150893aa7db0d6c86e53b7819e003400c92dd04fe41d29d1c35b212d4e861ad8e80a71f245c9bcc385114d4d1e02f805d1f4e39bc0b49022a5c3018402f805d1cf23eac0b4902a922f229c030805f00ba005c0068383122e39e47d588d702ce3dac963cdd50299235e45e8061001a006413f88d704e2417a6eac06300be153c2c249eb93d60a244b74917914e017448b8ea100be017472d83830eae034406780bf00c6005c00685850e32153c0a68e5711fa375446c81651cca0fb43a386dd0a761afc8b04dd581a202fc9634917914e0e0c031805f002e003448b8fc50b0a153c0a68f8b02ce236a48bc8a7122e0e0c3ab80d1017e018c02f8017001a161438c854f029a3cac6ea88d9258f19ec29e4dd580be05ac7d083f9276e0a840978922922f034405f853d0eae1c641c1875701a2033405f806300be005c00680190cf6236413f853b02ce05a42c292b5029a3d447ae823b1baa0a748b28916a1bf4b7486f48d9917a236445f52b7a54a058c06680bf00be3edc0b4903d1e6a0902952c05d1d154a4e7cd92931c9a017c02e8e5982ca3962949c05f1f3601747314f9b9f3605a40b58f289f373d1c0b38f9a923f24ac107891ea4930f748384e8385363a0a8edc3bd271d466e0cf81cea0f31fb41ba48d985122362838c0cf017e0d6a6f2c3d10766100a47ec8fd1bc9418e4d89240a0b71d3c38d505580c2017473a9093054e416281bc2a1053a41ba816c2a111794066031805d1d0e0a7483c4fff801a006413f4ffd81a202fc29e4fef8e6e50727f6c1df03c2476a7f5c6fb0dfe098a7f2c3a506dd3f8e22f80b9051d3f7601e80ef00e92086410882e9f4714642364f938c2e1ab27c8c4e1082612da7b7c59f23e93d261e893a29e8b47c490a4f43876e1cea799c31d24913cc62ac84210e013b8e08a8013028d3ac605f80bd082601340144eaf89524bea754c0ef00ed39b63ea880f0d9108ce3848eb1184e4b54452833f0e1226241ec89850e0e31ac36c80d90ba2256c3a8823315ae4cf410e8eaf0c0639b42988c4084671c2438392d5114a3ac42e88f3112b6313c3a8833f13120f644c28c6b0db2036461783c10dc616f47368c410a62180c0ff823314b604b41f1856b10762052736c8a51dc61b1c36f86e10d663aa444f88671cd93cc61e88c269d9317f49d9914c9d631c2438388a51dc63ac4764839125aa229419f86c70ba21d44383870918d626244c28c590db23aa46208f3103de1802798c3db01b23c9e11b85310c053c2e07f86009df30ef4777c1d11ddb075408991f49d630e447584ee398d61b3c6364ec987221c244ad8eaf1d6326542ab85d12676229497785151d613af628a869d084212e2758d2d5114a0cfc2e88751281e160c9d9821d25ed256e3a8935f281e05bc4ad4eaf98b216bc6274ead843a180a754c6df0dc2128c3598ea78f7221c4346484990e22122736c8a50d8e31ac62c86cf25de31b424f868c94f329e451e812f161929e6095813314f1397e02f805d046a06126f2c8b90266) (ReplayFast.packedGroup 6 0x114c824415980c6017c2fb8279039a05640ec8fc082b3390c004816b00c6018402f828721523efc86c810702b10a1e721800902d60394016846f00c6018402f847f0f0a08543da87750f1e0c049158fa9050e4292180c06300be43447d78287a0aa041c2b08136839b09e40e68e4301ca00240168063024a033c05f806100be0a1c1808785060a382c84d8fb307f60fcc0ec92ad03aa4064455916b060d0c1618087851c8611fc1438279001205ac072802d024a11bc06780bf00c6006c00683a1020e076418283eb042a1ed41aa878f23b604dc2b0844f22311e162f28e38860b11bc0048e4304f20c0423f919b0742041c92483048743018c02f8fc0860b05ac072802d00c60764927821306f61ed4884878f026e158482a430184f217dc721800900c6018402f90f121523efc083907107ba0fac949924e850f09e4721800902d6049402f805d1de909e62fb8e43001205ac07280cd017e018c030805f002e00340d681b5035e09e48548fbf1e3a40440ec80a703460b641c88287244e0bec84290c30f82091c1919268850f005c06681a30722017c0318fbf00c242a486c830124560a84000877122221f2c9ec939b218509e6031805f1f82466c00481ad1c8611fc13c81b500c60a1c78f415982b248aa143c1cd0bee390c00480bf001a02a405386c3050e4a94237830525c24b5a182c0631c364b5a143c305060202fc00680a9014e1b0c0668017034a068c1c8847f00c613842d08e1b22361cec2f584fd050e1d4445b43058602033400b81d903460e440b580e500c60c1414384f922610c1604180852182435c1d382a10002443a180c063002e0c7c1948323219e4f648594287817e003405382d903b2041c0b580e5005a018c02987830f0a1e2c3b8922500d648ac456828706020ae48594279835e06b40b580e500c602fc030805f00a600346ec8f7d1fce40047cb900b0152076427084eb201e4b5c04284f91ff648ac18f91fc839b17dc39986050bee390c004812507f60e8413c808f036a073471c806100c642a447087b305423c1418290d884f317dc1fd806311ce0e8439b87331c86002413c8e390f6705ac072802d019e0334031806100be42a47df9011210a07640d7829d2412238445483dd076e0dec1ed91108743018c3d983a111cf38e478e43fb8bee018c71c90f0874300240da87391c86033403180171c7237440d183b50742239c1fd90c29ba3018403190a9019e02fc00c83b7077a0eec16790c31ba20d5486c4dd1836a05ac072802d2755245e91480928f67033405f8017001a071c9d180a687f70b7417083fa8bef11bc06880bf00c6017c3d981d903ae07747cb8fc30bee508c2e6853c8bef1ecc0ec805f00c607747e18dd11c8600240b5805d024a11bc82e85f728660614a1681d511711ece23780d1017e1ecc29e43fb8e6e018c78283fb20e522b69db8063122e0a7483947b39c860024a1b87b50f661dd40b5806300c2017c7878fa9020e22b2787d01302d60174092846f01a202fc02f922b030a22e429c80cf017e018c8ed84e706b24c023d9ce43001205ac092805f00ba1ecc0ea94331deb061445c47b39c8600240b580e5005a1ed43ba87b3245211bc06880bf286a3bd493a80949e0b003492943fb819e02fc1fd83549deb1cdc39c8063019e01847878ef5245650ac782543582d6033c06680bf00c6018400b81ad036a3df477a81a324560ecc1da9434a86f1794721800902d60394a198214a86b0d54782543380c6002480981b51e3d404e0d781ad019a02fc00b800d0152137480992ef0349404e0319012a85f06d4a174301817e003418080a6a863020c126875ca85f037c04a4279801a00641868278926f00c406f8936a85b034405f84e90a713a0e23b8e82a8570fec96e52ad82d24ab4035542985ce025a44ac8950e294b5e83883fb87f64b5aa13c3eb20e1509615b91428ed71dac38a5423819a005c8fa83b7034950863fa837880130024a0ec5c12765478e38791e306e9504e3ac873b07ea1802952c063254a5036879940788f243fa9fed3f927f944de88c8481226d388623a847b2251386e710847f1c354ff6031805d23463a929fcc47908f644f29fbc6b904e60de49f9c9350c754fb69708e1ca58f034405f92c6a76f0d0c1508916a1bf437c89d53a3876a068a9d0c2e70fc54e3e3f2891c801300249a3c5d127654b8600d800d0e0a114a963c4e50a714b1606780bf06b13c962d78f249297252c92052b7a07611e481c5049a08e11e4824400980122852957c6e506e94a6e44787ed12394a4e1bd9110a337018c03090aa9f1b44cc2419136801317940044e938fe21f1c1584e8388e63a4a2f9c60b0d6218d2004c00908de034405f853d0be539ee37d858492833a0c73d45f39c72017475040099f1a199c71c846f12821c5444788970fda215c2f985ef0b7200241328378a12b18243194e3b86520002004c0e501a2033c05f806100be4ecc29e8fc5215a42240b481d9005e0a74123806b24121dc41ee920f27da0184856805f1f8a0c7c004913f051d250671d8e3908de043c06880bf00c2006429e90ad2612422414e89409f1b38e423780d1017e018c7c6853d22653e3623d8e3908de034405f853d227938ee71c846f01a202fc71d909508f614f47c650e78fda0de284ace3908de034405f80630a7a)) (q (ReplayFast.packedGroup 6 0x29f2414c10101fa17fa406c479050d1ece3d991a28f9703e41ad47c18f663a923ddccf902662bd23d9d3f91f191e4668a93c51a211e3e0908f6e8f1b03bc97f47858aa216923c1c1f702a11e062d991e48efb1c0420a87778c3600a23b9c6571f451d7612c91b48bf707d41d3833702320f6c8fa85571e9216022fbc03b08fa18bc21e4537823248da20ec6bf0c3a12bc35243fd87fa09ac1388abe87fb2a6c1398aa887f70b1c18943f3844e0eec3a984008797101c27d92eb0efa20a422e43558d6e18ca0acc7070c12370c387402d86c2456a004c6090cd21c3c447885d110e1c9c319400180be11bc000802d06aa11e47e28ffd00be0184016800100120d547d5846f00ba11e47e284751f7a05647d882a1024a50747e385f9030a3e840b588bc86ab017c02e8e5a861f06d41e542778efa1eec13b403980721c52183c5af0a8615a201cc88f0b5e150c01c428d824a4d7a0e5d3a90be902562d081a480a71bdc2c44039907215a2016c009020e00040928061007211e40b38053005a42b404a8e5f20e24374073922b05420c7c3b88791241e3ffc844828d048e0a3c0e6913f227502560298001007211e40168009012a1d44302830703964372183c061215a059c816402d80a6002401c8167020e50742e8802c860b06d40d78ed6805b11bc000847527da02540048125224e0fcc18792c72826000423c8009005a033c03090af1e4644e486f807f081e48ac3b893db1ffe423a029c00108de043c82e868327f900e6004810700020494237805f00ba0c141838e65030a076402984fb0a023a849188e9f1baa1e4c1f988cd24523a542188039119650bc26e8e3e80a70c1402e8009024a017c1838185115e39940308e79012a0004029837b1d1e0d5402e8009024a017c0c28ea10f0a23541fbc7510c090d560ec806100ba39e408392e31d020c7c074876080a722bc0ec805d00c239e4083846f019e02fc02988810f260d543c580eb01be03a47508e3f1d020c3c74a8407007250c473e82fb06b10d56030805d1cf20c7c1948e81284e3a3a183c355060e0e863a8841c860f033402e8009012a041c182800106aa3a8427d84711d2a0c1c05f823f048211bc8eb9054860f018402e8e7900a60fe41f68e811d1e0c7c076837b03ca22cc3c5430580ba0004004846f019a02fc0b181651cca0e8474a84711d420c141838240860b04947fe857906090e862378009024a4d7c82a40958012017404a83a102ce3a2a1d0c05f1f6d025602e80951d150c3e06880bf252d025604a80e501ce0374000847908ea11bc1d090c9218e3c0c18790308743025406e800108ea11bc06880bf074214e478a84e721d90e86031800108f2025406e8f1301ca4adc70780cf017e0d6c1ac83fd07ee4afa04ac00108f2018404a83a1213a1f047ff907a8743000423a90ed001200b404a806b08de05647ff8fd482b34b1c97080d1019e02fc96e853d10820d6204ad2a5012a0d543b887910ee600240168001024a11bc030805f00ba014c0c188af074240f47db909f07e622040ec810721f6140420781588743002402f87710f22000423c903b1f6a0a2e0ec8279820e48c20acc1590eb907360f3923082b30a2c3c14095800211d487640019c86018c04a800108de50341838ffc812b000403181cb21b611bc0e692e10002002472180630742059c04a815923360a8418f922b0ee2483c7ff9087048e0a3c31e868082b3018c23780d1017e00340ac8f8d04f214dc9ee85fa87e7006c00684d922d2055e9b7844e812b0e840b380e7005a11bc031919b24561dc43b9879124523ffc78f801b001a02542608450812b018c00c8095012e06cca1482d905ba055c7ef939320c90c3e97080d1017e003418784e727b90f2e173809282af018c02f8fa52102041c0ab41cd8002390c03181cd06ab4174183c5f927650c1611a8301845e23f2143c28708fe120489a4287a22e120c88e427988de018c7c692c7226d073688c847f2265072e1fc907082b33e342739136826f072c39d40019c8600240318159207207348198001258a0c2c0318de125ad0006031805f1f3a041c0309027024a3974016846f00a6006c0068ee700fe037400082790efa024c04a82d909823c1480e87c1048e1dcc3ae878d084e04dc8238561089d09e6000806300be3e740838061204e049472e802d08de1e3c3ca813702ae1584820905525c6411c23f904e8003018c77380dd00be3e740838061204e049472e802d019e033405f8017035a3df40d18391050e41040f2832906f6055c0008799053a203480e83cb07ba0d5416c82f704f240ba143c017019a068c1c880cf017e018c1f593d9205e497c13cc06100c6409c126832301ba01fc23780530036003415c87cf0fa61d7c3c0887f0982109c2289046839b0024031805f02b23e740838061204e04947218e5d019a005c915831f0ee21f2c3c88157208207340d682791dce3df49ec81a3205e0e449ce42798012390c0ac8063039a06b40928e5d00c2409c91587770ece0c7c15080e7017e003490380a6839b018c02f8f9d020e049472e8061204e48ac3b887730f1a48a4073802d08de014c09b8561039a413c13c9047086210a404a94311dce40bc92c901d27b6021445a84dd209909e6031801b001a113c26084e7012a3b9a0e6c06308de006c006851d08fe) (q (ReplayFast.packedGroup 6 0x1da63b4870ea65f1ac49e18db2a65b0d0c94453238d7220c2460c8c110c54c761398271166d4c062de930090fb46446d9482b90fa20aa98dc22703a94c4e097856a88af115c1b95307886a15a2980c5af0b6a2c5297fc6b510f14bce2a193e8a5d70d844439348a5c710dc9b552e18b5e16ec2da8d28a5af008c16852d384e64552963c26b17294b165058570a57f0f643a452b78b6a2b4291dc6090e0e48ea957c3610e161bca8f0c3c123c14ab649a8378a54b083c0e5529b90364752606cc6124b2303294bc2731bf737ec8a35293a6ea2192854c09b03a242a40e9528b811e06f2944c1ff07c949d62338580a4d31c2c3348710a36b1c1c8da525f846a180292cc27324af0d841b94de1876e3782929d4210e592fa63588be8a49f1bdc39d5249a6ea1cb2923c7f506ed48ae91586b90d6e2fb2915cc0f0d7634fa5f4c6b50d662fa2913c13320cd2bee913922b15f616dc585522b8b7216fc68f52278b7616d42de8afea44b011c054520990c621943fa883f24120dda910c3430625482e28485fca0cf28bc83352098de215ba903c6b30d6234d28fec6b30d62350a8f6c0f5015147961328372a37b09c49c551b58cd21c3a8d6c7f30fea20fc39686e90add468e35b8158a3373c4c2b7516ba6e615c28adc4190a2212e28aac7210c161ac489fd1910c6937ee1b08dfa9d4f1c8430586b11d4d2ea6920837506c23092337c6790cde2ea289dd02f0e2544e604691450ae615d4209813d005144de25f850909e944c604685730aea104c9455127804a12fa88dc44b2689445e1dc8feea2234bb4300510f8e9e1d224d4c0011351442606a8160a1fb008c01282d701ae12fa87dc18f263943b601280150299437e8528714a1b704941ba50d986c20dda86bc52f01b143460978374a19f156401450c986860f92863d2570e25430e09791eca1831ac498950b384320362857c4250cce36ca854c2250299429644788971072215c9a0508f8ea61d12843c725281142162b79081907e218a71cc89f1f7e471c71c507ba2ba4c42839c15d005141c61b09221123941ae0f981190349419e3898f1d911e1fb441c8f1ca0cb03fc29e505d9bf61c5282ac3d11fe141364478714a09320c43b2888f23824abc38750479e6212fa820c20d037940e69b9856ea0671fac1b9503182c21622817d0e7111d4076099901ca05b00a41b687c18ab61c023d9c7b30f81409e9b5888ea03b083480cc91d20274e441f250118cea4a22807c3e5248e1c3a805c01504fd400623388bc9ffb006406782d69ff70d4c18d4ff18ea61d227f7c703270d14fe29f87149fcf4c748e9923c9fbf14b42fe4fdba536451a7ecd337228d3f5659881331ad93f1e8e083749f87470448e4fbf8e424d827dbc32d06b53ece19c920b06353ebe447870e9f5304cc7ce4fa584fe0c6a7cec57113620de27cbc20d036d3e3e099820d1ea13e3606180c105ae008c0d14f6f841a33a27a4c6b116513cce3588d649e0b1c843588f049e473d447c585eb1f1d3c762b58f138de20dd2787c72526453c1630593609e07491438a41fb8a024c1a0c6c1fb031905663348158861f03a41874ef58e6a3fba775c0e11e652afe07e8abe901b147440643fb8d820fea773c03328513b5e02c94309d0711ec7414e219c4244da754c2290c013a7e33493c69cfb0cc49eb4e5f8ea2503a72ec3b726c9382e07192d2910b00ac4424df184b60a5204ac1f7012936f6018942e9b731ac49e0488180ae220243fc0dd10fd28461d991ac93f3191c514478f83ee1e3a43bc74f0e311f863aa917c8faf00f4754469b83ee4bca26bc69f237913563a7874684fb0cd48aa41b98b7e2732057c6af010a01fc04189f90d822574511827305e61f8426a80af1b7a1cb2057c4d513f2288c43b807f010a1abc04186c112ba09cc17987d7245a28b44d091c70d0a1304040827d1fe2419c0dc80470b8202bc2cc819f140909f626a89f9144601fc04286af01061b044ae827305e61f5c9168a2d13421f84166827d1be21cb226ac9f9144601fc35780830d82257413982f30fc21a6c26a8db90e5913564fc869b144601fc04286af01061b044ae827305e61f5c9168a2d1342471c3428739010206e42e08599140a16847ed91b104f906e6042807f0d5e21dc041895d05e61f7c41984d50a3a1f5c9168a2d13421eb43f084c11422135c0dc8e0b140a1c8c39641b9810201fc0418911015e06e402385eb20d5390e25d84b90aa2104c2bb4e3f8e621d1271cc6ed0b35386e0cf85a69c171ce46f0c19f0b4a1bfc1d84a2d8102020c98e4a118e6217f24fcc9f91459283628d833901b124f6135893c93f31c843578a23265a4c6a4f1c27305e5135e43b86af010a01fc0418a110d822564506827305e61f6c3eb87df2382471c41984d7084a10dc4f189f90aee04941bc49f9810202142a085510b3627e26ecc22f0c0537460cf878490ef288c357807f010637444ec86bf145a257498d8273265e21da6e8c6c313b1351e1e8874699f319b413686b927150cbe197829695eb008c008827e957f0fe411f48e784a20a52470c41b25bd23569dd86a691970fb49dc40ad81ea02b245ec5570bb2160245bc5d9267522d63a887489167012c0a748afa1fa441c34590ba915b22ac6cc86b71a8d22ae35986b11a810c161828eeb1fb122a65478a73086e) (ReplayFast.packedGroup 6 0x152c76b8c451af2209c5474ed78e9e300c4138a54988b152c1398c450b5a360462c94b917ed31161398765238220d492b8c6d14b630dc9698db908fa4a925fbd257126a265a4afc7230e4230022fdc74f0e063d0c1db819f21521bfc1af82d10b520ebc27183c103a2074c0ff81250bf60f8a491c74f0e063d0c3578cdf19ca2f64617872104e60d841b987f10fea21843968db90b6a10943de8ccc90b309cc21dc43b132d209e10785ad10620b94409932a8c974a6c5c146498e461c846bb4549886a52921d1c0f703a90b461b583a305a1149e3dc860b28311176a5b874f0e063d0c35783b708de4de4a6688770cce19ec13d8357208e063c0cf852707ae13543a486c7067217041d5835f08ba15242a5c7230e4236022a4c5b510f21d9442591c11a9a527a22ecd51293a1d9422e91c1172e248c6b1445d97ee47443b287b9161618348e0885910e2257c92b870b0d1e311432586490d1a152c2a480371dae1404413845ca08f21dc3a7917d299a0edca42943e9fd7477c2fdd39106e9149e43b867b0e9e45f404483b7052e411c06885270bc2118ca6394d30b0205cc0bc81770bf615647f581d5092a0124a33504790ee19ec0cb819f01121d3c3818f430dba13541d29047021e532486b80d909d612441128102a9ab0a2432554d38e9e1354a68c51b0e9153260cb8089076e435ca6493bea87f533ca1f86ff06d60db42c280630916118424391a909de021c0508028a87f0edca3a93d707620eb4009801900460cdc1ec94c7287d533e0b98177039d5336222942ca153532c1db947527ae0ec41d680130032008c19b93e107b203642a890a8a997177425485a6a993026c27754c78bc253162318586a1af149c86b54c390921a32a60c4630db95296a528d4ca97f09ac5d554bd90ee0dcc3338938a97710943de4963833e258a857d42d215e21da995c5c126561d22a5cc66710ed52de381874f076e1b1439d42d189aa0ce416854b5839e0744a59c045029952c619e8f44a95f0d8450552ff8e424bfaa56c339258152ae2ac8700a95300044de44238ab21184211529b841e4a6c39644bb8a2612eaa53d1c70b2d5296423883b060d31166228bf0a947148c67e54a18092074a505c12f14163c92a4fcc5918060d84a228b9ea93b16b46a95499a9323572a4dc12f23a1514e1e89452a93316ec69d52898e26255c44c812510364a240e754978e4220c2a4ac5b71a49524e0978f24a9230d848e8548f84921d7c3e782b8988b31141b0837304d62e42a46c4670cbd522e2cb92e18b821d2267bd2e119ed52263719318a3d71c248f5830697c72f8c35d86b317f12f8e69186b517c545768ae8d4d8a8621aa227c013004e113a68ec7230e4235c267bccf70b6e16b468e4cf79a3e16c46a64ceb99d616dc67b5487a64a1fd41b986eb0dca4c62a42c5d92679354639187211aa1312e38487071895520e8d48580a90316bc6b9547f86c21c241be547d82de160aa3dc5b50b5e35d2a3ccd750a86357aa05c087011a02f4065940aa8ef51941d542c98032098c16480d89aab16b46aa54758112007c9eb547381fe479aa38c5130a2a50baa37c1ef039d51b61d683af01165192a35c08901160ebaa34c54f0e014fc605e80c704824fc2a33c3b728ca00a40cd93d6a8cb0dac1b68028a8c7022404381d2a8a70ebc0459452a21346a425d91090b1151861e88400a8bf16b46c2545d839e074c0788240a8b70f043a454598e461c846c1532591324c9289bd13709e5515e27980f50a79515619682d0a8a71d4c1e891c5075e514619c8746a89f1cc43a3544d8756135c380544b882612e2915c1251f8d2fa65f4922a9e273c4c2cb54499b021ad460154478456100a98dc1412635436e2a086f121b551161358372a88715042b950dba1b615da629cc530b6230f2a20c18f0b3550fe85480d8a87b09ac92b52f38e464bcaa1dc8312873204c1f25437841a50a40de4db7812236daa1ac02906d61df28c9c273232550ce1738378a8630824172542f8e9e1d1260bcd990d72305a7e3cfc70dbe1bac4ab49eba2a6223c37789eaa2771b9421d502fa05e1c5222bcc091b0e1ae46048d8704e644ec3898125111e15dc42e87ed084a115aa16c1410af150ae9a88638a8531eac3d791c10e5a1bac1ba4f978b723e5aa13c6b9281944ee89d8d92a84716dc2d68d2aa84309cc1388b40a83b50742d885ad1a7950766ba85b71a65504e1c58400a81b09cc92453fd8c361c029fcc27327db09c45a453dd81e6029a58dcb1b1aea16cc5914b1b8b5a16e458d53db912246d20b6c06902d94f660e28576a7af0ec41d6833705a14f1e1b08956a78b316c2d68c54a78709cc59f4fbf9f7e0eba574cae70b5a2ba29e0c7130aee223c09290789f7f0ad47df500f841a403a9ddc6fd07554ee68e0883506ee4e6c31c53b7809a11429d5c12512394ea62db8b1e9f8f4c643b286e51f8d4e76212812527394e8e1358ba0a73b4ab46dc539b884a04942bb539392720de29c3d387160e16dc59153878b7e16e469e5365a6ca16dc2dc8b00a6eb04949b74ae595ca33042df8ae895cb16dc2dc8ae4a6e716fc55353659a6a16fc58e5361824a15d29a4c5511ac3013c025857697ef35849698bf6a68b1acc3588d20a6832fc42d68bf2961731249698bba96132c242d685b316152c266a685b91611))))) (q (q (q (ReplayFast.packedGroup 6 0x10368a38c5484cf2c2c102c2051b225214206802d0c161ac4102826706be1bfc22b8bbf17fa1c244a944578f0e317a206c2d11b2a081622b8205290a10342d68c57252e3002206c26708ae0814a42835f182e4c943fa837304e6257c606420588ae0b4460c8267040a00b437f840d28b2360c2d6875c881b115c1688c1904e628c41028a33005a099c1b586f90dfe0edc0cf934f0b521174a2985dd081a35240a081450b6e0e241408ded0eb9175e25d910888af115c1339485005a1ac4390835f0dfe175c2d6884998a615d22ebc60b0d621c845d08bbd0e124c6461a85b717ba4ad45f245998d1a21242cc445788ae00b4133835f0dfe0b4460d860b0d621c8413993b928be1d9222bc02d04ce0dac1af86ff05a20edc6e8819f0b52175c2068125028a115c4b0913888af09cc1bb87f110c24d446dc440d8aee074c2708e4284cf00b413382d1081a364c2a784570e1231724a9c54f0d621c845ef440d805a153c4a986b10e4210341338a5117fa2efc384836117bf30d45ef92b517ce4d7c2d88c53824a474261ac673265e4e6c4ab4a51805a153c4a9860b0d621c84206826704e61d743c38a510ce62252604d13b0c69294662992b518691dde38086198c321dda4a9c26705a236521e7c125079d099e52889530b5a1c8c133802d0a9e302460b8c0da77a2f0a604c6b90eb92f4e0ff82e494a300b435889530b5a099c915935e92a70edc016870512a6170e2a785c2912b225431a495384ce0edca3a802d0e0a475c2a7840d289230244af8bd3177a254c528870906c21c04107931912ae3f642db812507822f942bb83ab2236110c1309466981310342a787050e02181c5d0cc590f0f09cc1b083730fe22184a15475d84e61d743b24267805a153c13385ad0e460b44102876527f21d7641a91c106f20dcc09286ef1a0a15da1e7c4250af1099e16883cf04ce36122e1c3d1289a4b021e7c3cf26be00b21e7c02d079e42bc206c5d91ba10f3e168802d02820e3c13d8705076e0f3c9eb83b104c251a21e7c1bf033e406c66a820f15050b26358915084cf0edca3a819f076246bc9eb875d076e067c1d88261004e0eb41e7933d0aae175c2d482c9237612e2108c49f2805081635c86b1183100b601682051aae52146b78c5b1b0e1c8460286b50b5e2e82102cc09005a0edc1029453031e067c3248211182e25b482a85c104ce1c248ae8c5484cf25b498c4211805a0edc1029453033e25b43248d6317ea1ad43b291c1181a3122102cc09005a34742da8205182e303c39093bd17810816604802d1a3a0edc66e94850c924a9450e8a1f1aee31942a185b520ce04a409a8709228e0d849de92d3111e22643f68839108a206c92b830705d2099c20683e507c24a243af8211040a0f1c0c787870b863532952c6490b6a1ad49de948704d62d5266ec5b519ba1c8435a93bd1859347668e948512d934766248d630e422fd435a8765238230369639256981300b4585c2d11b3900b69528c0d290a2c2c68e92eb18122ff4358860b0b5e150c5df870900594bae58592a5181a5214a4092eaa54b2c2c6ae4867a5fe227c42588670b2e4cac3474c0d96160b446c986b11abe5214a3d8d1d231e3032585d48516164a949ef895f0b6a4fb460b904d8b6a521c41892f30c5e41329f6c95f18022ef435893bca7bf2c2c95285b525d54f0e37e865ea5d71ae41399486a54b2c2c2da948505a251649528c190d621d948e092eb178d4a96168948528b22c2c2da86b90eca470495252eba7da495a952d25918dd22564308894989b17843a24b0ba90a4bac5fd949d1aa24a94a068c4d16164e7633a8b50932f265c38a532b8b821b1c3a652eb85a235b2969c70925d54a9635c86b117f145463878997a2a2265a94dc9b10add4a4ea5387eaa4cb511c06c50a9886e10d46784ed7886e10d4677445d833e154485485a9223611725d0c3610eca4704a228ba085a30b446c482d11b220b4460582d1290a09cc9328ed71ab949961398d730d621c842d7924918bd2e6e5c485b11735028605081d4a393023493250d186c24342857c2712785411e0c781ce9daf1ef49ce935e982f305c35a86b118213416212863897b716d49a0487d876e073ca2e80d303de4712435c60b0d1d209e1388bf68bf74f7c9eb45498e4221f222ec4ad28c90b4638183b70e9e52dc7a186af05a2514c82a8089031e067c0cd81970b82043c9bf816108ba17ec2a48c671af22a3ca578d648a9329a42a5882710d6300c2a48bfa94d316d4a4e486b84e621e43b2883f109621ac6a98a81149f10d448f496d8b6a16b46a7482792da209c5278bdd17b604bc6a691c91e4925b62da85ad19e9209e13988270e4621e43b2884b10d721ac378896c904f29a46198d0519ea0d84390949a8bf71c0c2a787bd223621dc22194350d0111761e894d309aa067c3a783b70e3219ec36e94ad06660eac20186ff038216142458487235213ba168d4b70e9e1c0c7a186af08ba17ec168854b104e30446338d790b5a1cb43fa925704d62eb2413c827188b09cc491c271168d209e2a588270b6a16b46a98d8118b24a4c85748278e5a1d943fa883524ae31b461b90af1b7210d462742d18e9e1c0c7a183b7033e532c85486ff05a216a49a783af011a138c2ef83d703a2043c11280d88bf71174a5b874f0e063d0c35789230bf6) (ReplayFast.packedGroup 6 0x20c0408ec6a8bb00942284e43804e009472143358eaa181212cc259066a4852972c5f7052e0474972482ba8ba07b40e7403f807e0532364c82b0d9152fe02b805907011e5e1c0923100ae1e5aa5bc4b10b51482e2e685a498130cf414b45cb8b96482c2d149eb93d61b8460449eb93d61c3aa53c1330b7a419aa52c04f050148c61be838103ca48c2a4fc513096d527637f8582a9371afc7f75483a28a15ca8ffc4b50b45197632e849881db03b427e91fea317462ca415381809e399226ec4dd270152663aa8718a5f3176497c51cba396165a323c6470c8243d2a4acbb30d662e3a90cc1eb011203fc90c54818d860d5aa3ac57b27c117de8f8829485a7130c2fb426185a60b3c13086a487e30fc41f4873a910336f49828880a87350e44094fa782d23e9aa33c3c125c15186073806ea8bf215c2e085f0a8a3185c97a54498b6a419aa23c3c3246550fe2db8830a873200c919499b8e4a1c844cd49038b5a16e4481543382662472919c363073503961b4837c80db0394109923300d9449623a9124a32346441aa48d78716235aa11c06300be155c2ec8588a1b71fb4392836321b61bca9f7d3ef0e1d4c9e1b483c306f94c7e1da931ea6034bd416393baa5eb1b0499350098dfe1612187c031061d0a2e0b2828a9fdb1d4c8044ee7814a4bd2346c6b10d1921ae358886a9bb31d646ec4b09a6022c226d9c6b11b650fee1da83fa93f70384773478b8d7e27ea147c74f2845056e02c815a83af015c3c5406b83ae3fb2001c06b00060a3a9f1c2eb2865404e809924085d71c9c17593e3287150ce418876510264704a1983e4a86b0d4c1a880d8a85716c43b246038ea2180aa11c745067e1d22a0cc6db0e8d4bf697e874aa82704cc920540f81fe48e2a06c7812807470c92053ed8e8e0ce413383af023e069299bd3370e1d4f7e0958956a39b12a42d1456b8b66150c096856b239a1e029ebc3ff27830ccc9e851fd87aa0f4c06c46038b9a180a804c3b328c13fee10685b90be13fa68fe8da29fc302647fd4f99808601e2730c27d0cc938ee7308fe120123fa47cc829d1c753966043808d09e53886044808d0b5111ce7108e9508e63a92091d465005204e40cd855b0245331e07780aa997f396465f85bb198d272e2d785bb13953c1e06082251e0d4bce2d792f2a7730eec11781d4a737150c2b752fb8b4616a497d81f701b133ae67585b50b7633ba9c9c5510aaa47d29bec3c30fdd4cf6a31814127e14cae0f591f4a16307540e88113275d4246014819b28d9048e0ae81229f374244752829d21610bc615b82f09cc7172499d4e598b5e16c465e4e4d9f36398c72c8e4c84df09bc91e532585b60f8297fc54f22354bae044808b076142d639981d4a0d304fc0284f07a3ea0742732c08d1cc93bf60fe83ac9de33bc485a8f0705c241d2778cef105b60b9c77e4ef19de20b748344bd597a216d45ea52bb8b6a17d262ec19d18b94a9619683330d4d4a2619682cea4570adc1cc411983e604640b04e7783ea47d2732c4130051396e0b58f511cee395a0b5ce651cb605ac7d04e6582ca059c7325073830a017c83951c98d160aea8d7c41f096d46561e087ef8fde0dca8aec51708d911ce2398e9aa06f06642d24e7f9cfe39ac81b9058a2a309ac157513b84d648f289cc1fd0b0d3a1e23b84831d0d42ce02491949cff42cc73f51098b6e44226c1cd8328b9442629185f4a1670a9c14d8e74a15f0e1c881501ba28a00a409e85749df30d8c82e4ea9814a13c273fd093206e39fa721c36f08293746026814c9b7306642d4477f822a1dfa6cdc0c501aa09026c7c2252165315e62b9093054a39fa6c1c1f1039d3526a4c85b529293476380811b0b09314e2918c5299db2e9c1448d8e99bb02640e8421d843a036404c8ef898bb157c2d24c5785460ab473a4c538862448a61ac6c1233930661e692ba981b1b04420401b801a006c02e806308aa12525efc759045e503a5eec3330e8d2f4e1399392974319d45a349fd805a256c01683b70ba24b5472f93b307b20f5c11488f313f91d762a185af0eb92c2e9f9837294a31614967858094631a0c8814693856a1a4a500c19f0b511a4e24f869293fb1d4410289618bfa18142e9821c8d1b182c346495f8a2a4722335c66b1b41254e33986751705232e33a8b7a881b10dc206487d8452397a116c7550ba208b496a48678b9a4d3a424c3d125a91e1e3ac822f0c0908b63f08ea90c0208b4465475da94e227a2fdc75523dd170e3aa937c88bb0edc1ec81970759103621a8cf285a310dc21a8cec84cf0f5ca2883aa840b14c429480d8805b08146c48205005a31941688205005a366c60794bf1bf500b601685ad08ba0d7c37f8267040a170ca429423278a28044fe911b0e1210322e1c02d0b6a08146b2440d8bf65192016c02d23ae103460b872105a20edc3a983d120aa17045e9941288bb103401683b70e0a170a206c205290a1d741db840d005a08141339485182e475c9f8835f0dfe1c84418872d08ae474440987f5185a2f0462a8a59024a477c1b9820f10fa0f0498c83e5031e1b84371845c8bf7110c9e0440d805a1c1460b948504ce08141db854f23ae1c042fd8607031e10343aec5ad1af1103639088311026223c2068457185a296410791df2632521c1f283c10dc62f0422ec72105b6219a22bc3611091)) (q (ReplayFast.packedGroup 6 0x4048bc53df86c24f7a2b8c5bd0266418c2b8556185de49341b9555f888a15e28c7d18f2879557636082c70d55556e3c584430052187c166947b89624b32a39c0bf28e603fc9c084f0a7ab1afc361802c9aab51ec6aa8d5ea16f03d40535077876e129a3aec7230eb93aa63618ea8a0db0cfc9ea4e9f82c6052c72642e18776100a16ec2dd216e0b8483b42dd85ce0b7483647918f223a7c68d53cd81e60bec9e65559830a0e128eec25923ba0c62aa3c4112a8d48e60809238aaaf423c9ca555582f24832aa9c69f0e0148e61999238a3930c9c8e4555188321dcaaa7d3e105ad44e626c8538881307e489c42d388120b4aaa6c05d01f20362aa5c49300f50d3616d834c883f144c20f544b89b2512aaa4c5a123514d6e9ad9232873f0e7c1de91b6aa8f121c3b95545877a02640ea55438aea4cd40a8519fa33e3a5423c9122a33f11c423a8ea0993f1c8464f4ecb8a9e160a4b3cecb12cd3e262bd91f09d730ed48cf4c9f8e461c9464f4eb39d663e0275bceb71f12132475c4eb7899a130c75b5541820e075aa9fc04f08a94fee06e93fa89c30124382841309c1416638183871b5939d638183871c2939ae2098452854b0a7c83f90a1053a3a3214fce75054a0a7c7354e75a0b20aac73a519fa33e07d41d5534da4e61c02110c2210c01415e5df827318b539ce2a1934d0b2939a62da85b91545399e08f81a29283250473990571cce250473990571cd139ce4a082a905560a7c7394e678546399a74bc47908e23a5aa9ec0f900f552962298027294953f6009802708a552e6106878091cb2394a5c4f398d6e1acc51049e18b764c624e5c13329f90c161828f3893171abc4c58ecc938f272c4f085b1138d54ee043808b22ed530e25186b329861652a9cc3850e3954de043801d001e02240a7817d03a154d617082dd1ead458e360898a9f271b0c8b14f3f811a022c7c942878cce11ec14348eb91d63cb276dcedb1f9206cc79f5057854a0ab415590569efb16e4392820d28753b760d98edc9d6b3df475a55338192031c17183daaa63022c044952caa5f022c04483b5075d54b61d983aea97352e451b54f18c2e53c2749ce9306ed49ce013802506dd209e35888269ffb0c6418d8ffd24e553b639592658cea53b2668c5b90b6a2c3264dc3bd24c92b7e56f8c9b0b722b7256fc5b30b5a2b7a574cae90b7216cc66841a1876a06841619476834300a40d0946caa570b1c1da83fb2a530c6407980a886cf17643a2412786ce049c1ba5525886e36ca928cdb12a4a38b243fd25110fd4f2607b93c89c4b11e423f8e24aa4f12ac35251898df21cdc39a808b010e4bac18b82e29c4b4624712552588f2389293cd2790e89548e12c95069deb1be439b801f0116003c04392eb1dea0b8aa90c6b713d5508638487e524ad4aa602792a908a54e8ea1093a3180921d6377837290df09c443a476d8eda21baa8fc4890b0954763818682aa37010413f825304f61cdc39a87d722e60c5a932d43524c9491692291b4a9eb1ae4a7a5519845e1802a8bd2010c65462670f804f231113862708454aa2b139c985427983ca09e2a89c6092835382670a84871c11544607e831a95f304cc57c45498d621522a87c6f90e6e032497583daa66f1c2499b51898e0a4622764c5cf1d9154360978b1293ef35943348d689177049439b87030e0a518c45d89f691631bdc4584d8f8e6e363c06c80f303a9542e38194e48b331acc25185b10b31542615b839caa0f198433284670d05541636095038c2e1a9aa6ac70b29a9490e9219150a7af0f44a69910f09aa0ecc3a993d71fd9540630b94ff8d9e1a9a910c3c322860f8415a9220a9fb16f48e851678e4a459aa7dc70522c553e612c8664883f107c2ce84bea9ef0f441ff47838b521e0c2d154f584e627aa9b5d36b1f5d53ce161919ea9e31b3c32f54ef804e4852a76c27113d553a607b823aa783146c9e054d18d9e50ba70dc4b11c354b462f18748a133146c28993029dfb07dc77e50618d9e1982738c557235d039614480e4928341844a08e70a0c34184150829d20ed418683082a721310d961b28374842f17ac10b4cc78e720742410c027003e006400983b728ed129e382873a887b10242538821087900f601e8cc6a127153c9af8573009a4b427e7d35f009a15ca04ac6c1058e0ebc1d586fd023e02543554ecba1263f3c765523f81160ce4a075093836a3b2a7fcc1b5035e3b127e9c08301023fe27a6d4d10db93d2e19c82d69e831c2c14493269e7b450c1e1923e9e5f3cbc83f90cd05364282797cf2f05520a7c8494f2fa0de0a8c82c4f0b8ea647f43a44ee59e1617f2770c5bd10613b3e76781b3035e3b92767cecf036a3f4a75acf2f1d693aae7708eaa9e733aec79e81b11ea13cde79b81b11e953cbe7a681b11e713b8679781b11e813b2e77081af1d953f3e0d98fcea9cb539ca728bb6a9cf539ca748baca9d709c41358bc0a9d319a45d854e78ce219d46cb54e59b3a19b46d049fb8cee367213bc03305ce09dc4fd490192020362a71c33b1e893e9e7d38e6ea9c3008c0a354df8efe051aa6ed18d26110b2e36982cb0d4d536e0b992cea9b30eec0e852e9a7c20b3a0b4c1f5074e4ba2036c1d902d201b2a6bd3e1236d14063868682881f103c280845ea8971424a2554cb84f63912a2ec01128b953261b4839a9d8f) (ReplayFast.packedGroup 6 0xf141e083630e66092438986e30b36214c97085f08b37200c422839d1136166a124c20d06c6223c44b88990f52200c42b881b262a0e7488483e5049209daa0ac20d06c61c5482e888f113209943d4880310364c541ce83e5011e5802789c221077a0d34789813315a13c4e110812526be0d34623489b8d12226a071c0e31e254846a1c83e29efb1c947be89290e5a3c3c1a182650f5e0ad4188808f26290d36092935f069a4842638c60d29a92b9e0928adb02664d7c638434d844257bc1dc83bd069a2ba4392941502662b9c2a18dfb277a4b4c3138aeaa82b0ee41a6828d19990d361b487090786451c7ec9415111e223444c828b10061fdc40d879922860df41f08767064603a41a68dfaac270e1c0c356118a2a12da2e7c5cf0c01583e1da83bd2c1b0494b05d35f2bed58260438310ac030ad4b005607803a051aafccc8b0d6e32b20c4c00d002e01740c44239a2ba39ea0f6c60102ee07b411c550d832204ccafc529383224a4c92051cb8b7a06442a191caa99309c458551cba396532260ed433183948461de83b52bed06260a7818892d317449084221aa1a1ccc2e88221076a0ee490892d481bb03744b456058a9e51a432985849e27131427c888a8f4f16cc0db87ab0f4e47048e38f12aa9716cc0c8812b280606da11ccee504721802a86c3bd07721ccca86551981f6552aa86c5d11dca180411c81ef25a1397e3a483a12a32397a9a1c3e3102620543f688912685418e8318f2494ff29fc095950c94ff29fc0998a429cc7398c9af56038e4a0f0c20b560186860c42affc5570b0555a6ab48a9881bf16dc2df8b20812f037c04b55ef876a0ee439995ee825b04ac2de812d0de24742afec36304e210eaa04c5bd02665022afdc3bd2bbd57e6a0195c2abef325c0998ae09f873f0c3d555c98aae5722afacc670d6231b2af9ca8f0d622a52af8c5570f064d7aaf7c5d9116e1d240fa958cabdb1c6c8498584abd74c2c1884a65950e29941068a409edf36547b78b30abd315c457b4ebd9d7a168aaf3caeb0266332aaefcb291aca489c6ce55c98bb24bde45b9111a5ee160a731ce630b9244429abc18f26ad4ec62f093b0ab7b1b3c46a41a9823e06a2acac13b028600a28e2d46b2389562e30b95bca5c71adc971551981fe5722a87d5af2bbd4c1e088958a9d2f16d49834e738b5e39ca23bc4771d2d51a63829468812b0ed404a42f18d6a0bc27f0c3bb1fc14cc62de9330a62b16e498a525f8eb2497a830c7592a31031e063950e8c37185c83042cb8c360b2a26ec50909b93f7e3aa8fdeaa2b1d44aca4ec780fe3b1a0f9c54f1f9d06ae0f981aaa95b03d4a8a53ed87ae4fb271cc7231c710f2e23883caa1230edc848443b8d6210ea826c7232099002638380089fcb047c7f248598d6a21625fbc6b117ed278e35c89e2a8a70f4ca5641fb81ce07ea5edc5e517b54e861d99452a57f177c95f4f278eb23c9a8cfc0f12615204602588108f6303849d045c58b8a090c3d84e9ba33e3a6c88c55e58926124471e433b86760a5a9b5c5b7086e4daa50cc7650e2220d43708a18a04f409c38a55e38bb222f48ad933eabc3536c38d55df805a3d0e3618f428b3f1bfc82a859f142153063a9874924ea16041e994c0abbb08ac20255918ea65642aedc70b01c957661298f4a9b871c4438786e71b85575e0a195d5889215daae9c69b0b094e363ac83bb271a4d52ae8c4410ae5573e36194faa08f049482352e38b764b8aae6c6c32671572e30494d4ab93143c8365133889a3e0a74dce9b2265571e33d871cab8b3b9429c85fcab8704cc2de81b6ab8318d449a95b2ab7f060403d52fba06e03642ef8f0aa06f177436a908e89674bec25980d90bb7176c81b55bd8d9e4c0c35686c104f956ee30b861b05ad512e2a8935f0b924bbca25858302de17fa120c0fd048156e6939841aab6f16140888a50aa8f22f41b39547270556d61e886cf09a956ce1b18376a86316e4a1855b1a55a4e2aac8d5910e91536e2a7935f0ae60134228802508221604a6d8584ab5f1afc7a155ad8aae17daad5c7090e2156a61e8959120a9569e138959eaae74b0435383c12ae553de3a983b329ed56963928369110d568e2ec95a18aae4d4aacfc7b90e5a21843fa8874ab3b1ae4139885d0fda21d643a8634ab3751ec37d94b6ab3316b42a450a9a15233f42198d24842b076410a4b0b86c62c2aacbc659181156562e995938db21d12ac8c75308020ffc9e08746aadb144cab6558f86764af27d4c5bd1f5156369088748ab1705cc95092d102c156260e88045039d561e025804703a556160f7823f01860f6a867c7650dce18ca08bc117219d560e3609116a3db044c0d24f91808a47b23c8c6ab063214547c8466b8f2219ac337c6730cdd19ae3358d9c9ca71afc72942d5804e0b3c16a83390839560613890e506f155fe1d3878eaafb010403c557b8d820b1c1da83188a4f1ac4293557987a2534aabbc43706a955d63739152aae70ad41cc55718dc61b7c2de934aaadf0ef40e750e5926a18da803d0e521760e54803556d882612faab5c6df1e0504b62de812d26954f3e1198d729e13009400a81469dff04bc0958b109de7023428993ce85bb0b747848ef305b63bfaab4c12b1661559e398873907fd559669886b71af1558e0fb91f4a6ab1d641dd93549d37467c23f8e9aa2f3))) (q (q (ReplayFast.packedGroup 6 0x1f543af880f016e016c365864e83c357bc1de8b190e661cdc1da83bd01c2082caf78d53012e039410695ef076a3284a0987ed102607841f14097abde08841de87330e6e0ed4070820b1612039416c8d730e661cdc1058ca71642064404b8d59188e511c4028b930ff63d0204bc1910a8604cca86941304021fac3f991c70f5a20fc9888597266215bc28184c9006a025c2e382430ef1039611083b919ae0394af783b919a5039600280e5077233a2072c7330e6e0ee41da83bd01c203941058ccc81cb0ee41da83bd2bde088407080e50f02064457740e595d21ccc27e87f90a861c8c3c0836320c6282c0998135025203945768ac911ea35343858847153e217c14486110c1e1e5a3c0cadb15ce30742cac9b11e4903962e0906302661d245768ac907821c2c0728a9e89fb150c4018839108a3c942cb8ae70b82516c9194277841215aa105c7190a9e1ef4af684fd1c86121c8ae413183ee069a070c3b9000a03846748221000a0ef4af780e1163604c41da8733041609dc2a78781195226944d3820d1852247480c87f306861ec43d68a61037a4d7c04785950ae51ec63f681868f030014af780e11b0a04c4af78221000a0384105876b0ef7500ca5c476b9aea0644372cc610d1324748e9944684ef082c1108005077a57bc0708b1b02620b648c3873324821fac3f991c7245a1eb413b81911b0909de9198f97078235d4a3c948a84170014070813102660a346b641a9a6be357a070c689026209dc11095ef077a0ed41dc87370e6603840d481250266080e9af8ccc8353335c0c886e520c649043f587f3245a1eb491987810782080c1058ccd22fa1c640b1854f26be57b4849960502fe537432d81a91c751b968f789a920c649043f987ad0f02082453188c726be1ef438c871b21265814784804d022a3b8c01440e184ee04c4344819104421b9407094031f2d03860c892410fd648b407046e584ee04c4344819104420494099935f0dca311c5c983c310de355a372c131026609dc3448191041a04949af86bd89f2313a344c13104ee08841de83b507721ccc639960d194e2dbc656827106f21fcc41f88571e4a3fec64b85c109fb153c38d90930b0513e61e18801288d133e1e18fea84ef57bc1dc8cd304420ed4af781311ae635e41068ca1173e31641b1827126f907861e18c5880ef061403b80f901f64372098c3bd000a2cc439983b9077a2bbc38c8667155a0ef41da8ae115ae0f0c1de8b29077a09c4413923d165a1fac91692ab056a1b3ca82400584ee07840028131109e19e41dc8b7a887b1c248f143658fca490213bc00506c604c4af7873324821fac8e3922d04ee0d9421e91e30dc64f3c2d981910736519c2cb443d8e6604c400281e104ee0d94110867917490d9692087ed10261fcc42b843d23b109de098800524821fd444c81e1119e45241de8a9c83c300141b18725026257bc1de81e104ee233c1b284cf15964ad427c85ad0b6e2bf227cd2b523a22b3435b8ad2899f49043f987ad06c61c942dc94b923a230cc95a956486cb04c40f082772bde08841de8b0920ce001492087f30f5a2c44a5c8d5284ef04c411095ef077a0ee45749067197233340988005044257bc1dc83bd15d20d8c39291d1256a233c61686b71855078611083b919ae04c400292410fd648b411095ef077a2c8407081911ae50386a238c5e800b0ed41108ca707720ed463983b5077a04c400281e1111e1fb4070837483c3451c56340e186c22b1a002d5ef076a0ef41108adf0262083400283e5218e204c3729078800b08349a183c10e660384002837909f21fca002cfc7041a4d0c190862d05520d9438986e506ea1fcc3d68857036e06f498b8ffb0bea078427e84cf0f62001413b4365911e225c3d487ed10ae06f41b285f5099e09da070c20d26860c847e383b505b21c54817888f112e1ea442b81b7037a3fec2fa81e10066038427e84cf133e222a2cdc1bd011e165609d83b50e6e390c408959527c20c4227cc74910ae0d3221ec3c10e920d362e08ffa85ff1b3c98142d38ce61adc50c41318262583c1de83b905a6158409995e7153e19d41388ef885f31c1c338870e826304c409982d3824a4d7c1a68c4e84934d146b54131877a04949af8b11044204c41de8b20830f214c409820f0492477a098c3b52bde0ef4399813107824b440d3960f069a1c341dc8a9d070e400c1ca90b905fe0be412c907d21960a6c84f4131877a2ab4af783bd163216d42b0960f06c61c34098905d0cea57ea098c543026a04bc2da813108de583c1b182d904e2061c21e82a922ce0f844098819100620e4422885707320c1c2ca85ef09960b4c34486bd104510f62a185b50e4a1c54781888f112e200c41c884510ae0e6418385950bde132c34484f90879061e1a681250e1a08841de83b507721ccc2e0874914720e1cac6958502be061a1e2c6730ed63a5a098c13102660f14af783bd16310f161de8131026657bc110812526be2c24b0783630e4a1c341e2871520ba3c0c4478839060e18c4afd43c5878a0ef457b43c5877a19e45564131824a4d7c09883bd16210926a3385f0826357bc092935f1aa6583c78981312bde08841de812526be2c2416c81911efa505467e820d032248441e286730cf2092491e87f30fda1eb442b8813262a44241f280e10ef5092610681912422) (ReplayFast.packedGroup 6 0x168c34e82808bfb0edc9b145cb8e02157e000929887e315442e687511dca172c2b9933f227217f21ccc0010b9a26543c0828086032be467f429f8d9e5142140c5cd2731068e1eb86d70e8d062e2e8816a81a31c8c0688d0683131c8c68340d18bb241540684185a6760464515416b8d9e1d120a6c5d9221d052625886bf26a6169c8b0855f0345043e2e687510c0103463928c7e819f1b0439d40cd8bb2160a05fc0011bc24d3c16187e480db1d243a283c10d8e0e64377868e80c7185c3678e3f0d4d017e99581d480bb1a0443b4019888615ca00bc0fd1f6d003630b86c11cc21ab2000c93b000226f402f805d00da0034495801926fe005c6ea814d00c63ffc2fd88c9143604bc1388f5c80bf207c02ec06d001a24ac00c937f002e37540a6806300be017466e830102d501b600c892b26fe236a031c10f0031018636f86e927dd006600c893a80371d641dd9222803352a46ea93b30b8200649a3892b019a018402f805d002e00343a994230036018c458806d029e3ffc0c281ff07ea2afc39d89410d5e2854481867f15b6266c172406d80be00640c44063a846033405f823b00c60f0403688b9119a230c45f91cb11a101b600b800d0292235a031c017001a0524030805f00ba0e2c47e8e9f1e523d8456f8f748037033400b9423034a24ac031805f2012284200cc01b268e285403689f501a224ac11388df0b6a1d4c0ff9423141200641f780cf0e910066030805d001a006413f8e7e81a301b49a38a1513ea16d4495801b044e237c3a981ff07da508c3a48a09019f17042f888531072524a036c92b003607fc9a3806d07f20fb40678a150b6a24ac3a9806100ba003400c87490b8217c442a88910e2a199c13f8940819f25bc50a9147112e215c495875328461d244ee85c126e101b6495875303fe2854031806100be0174036896f228e225c42b942313ba16b42f885c10b121d2437b83f107de1abc1408c571cfe1b0413289e7132e27b2036ca150b6a24ac3a981ff00c201747ff8e7f053e0fbc38a874928be225a00dc92b0776033400b801b296a0e2ca118fed23e9006e0c5892b268e1d4c7ff892b077606b423780d1019e02fc6af806d0782100c1ac8f93003501b649583dd00c2017c6158d7520be3eac815802f00d930ae495805d1d1e39bc1f58c2b1d0135d614e82a121060fac83a4d5f80c20174006801904fe36bc6fc829d1be50a06030805d001a00641408e7e9a9b3d7c725829d1ead33760308f6a9947063ca234ca18b1612da619c3c3264a450a615c06100ba0a9c14d8e78983b1c8ca15443d86c210f25abc3610e46474258dc3bd1635006e29d801a96370294361831a95db1d443a34ae98d6e4daa573c6b70c12464256fc37b117d062e02f805d03152b6e03180611597185c367866495930a9c73c4ac784563372531c2cd0761298602694a094331b041639359075e1be437e873b141b1cfc97a49fb87660f44a3595a8936347f4ac8447788ee3a8c892913493531c1c3848b56934f1bf437f866329624f0a406c6a50d560ce49744477901a11dc74e49a5a35a0dd437586f12071267e3958f9c91d719b48a0489d913a0e02465c8cb11d506ce4cf81b303623d3a4cfcebb035e3ba2467c1911e1d232e76d81b5035e3b0a463c72f0bf9226e39787370809222e881886f90de19e64a98d130cf22eb2437cd1b13f62eda42fd08f07b5213e0ec81e5208520ee03f80851da516762ce8513235d208e1a48c1a901f128c7394801ab2a15da3fec7310c091fee3a894188fcb157c2ae80288fab337c4658ce88f6309443d3c04104fd07b63aa85570fc217240f685828f3f18140f885fc8f031d4472f477baaba145497a476b808e09fa372c5b726e51b2e65c8af7041a343215dc24d06460aea35ec6c10c3e0b143534699876a0b1c8bb46118b7a04cc92940df81be2c142dc8d3a8c1f022c50645c783ea0e94733453d8182035429e459b8c3a187caca459787a2140e1d983aa847308e48c0405980ae01647d644fd8cd619f488144c9a20e191c85043479dfe04cc520426f8df61a642d44243aa6a3aea110c74727821d220f0c1010a7906a68d6837481cb1d4c1e882e081c31ae435b8bee816f1bec2a885532b7a12fa04bc18f2421001600283bd012e2cc411080052bde025c07283b5016e32a4070876b024a06a2070cd75032204cc37240b7800a57bc04b8d85016e06440028097230902de05b813301ca083400295ef012e0ed4ae187ab238220ec7929413194502de072820d044200141de95ef012e2c6c1da80b701c2328c5b8872303c22984095824306ea47443f9879f02da320495a8caf0d6e32320f0c3b5012e00140f0824386c230a20f0d35f024a153c2b995ef076a025c00289a7134a03941068221077a2c6c1ba8c290fe640643d683430b35038604b80052bde36140728191041a1ccc90883c10e92170414687a6816f00146b6809781ca03841de83b50e6e1ccc105809703c202dc1218c970e660ed41de80e101ca1cdc105809703c202dc121820d03221af2121c20d2a1a04cc2ca8133123a309a100c12b0ef502de0f080e5077a1ccc39b83b501c2082c38c866716222b5c5568b2b15c20f0c2a183610e461c2c7a082890ff21ff43fd87ed1006221c436881524ae0dd41378a2d22861844307860d07c204a49bd83470f9e)) (q (ReplayFast.packedGroup 6 0x30660009476920300044804af9800250d2579c00123f92b7e000940e95b7000490c4abf80024242091c0010245286e0008e649433000460c4a158002406a102c00104090876000821c9427000486b4a09800251924fac00128d91df6000877c93db000489849e78002284a4eec00127a1270600093a6937b00049df499b800239f24cbc001261d2656000930c92df000493d49618002460a49dc001257124ae000928c9207000493e40d98002036247ec001229900a6000802891af00048a243019a2a00340688cf303121adc8b592f30602521468448bf99fa22fc3a78703001a235c46d81f91a262bdc47e86e3119a233c1da87cc91fb04cc06887652382247461b4393800217441c948d7917e1d3c381800d01a2235ca878ceb1a26233c38c86672b4e2e0a477c61d2955235e11688bf9a3622fc46b48db8ba2229400089c10f01234643795aa917f0034a4288db117e16bc2da8d00917f346c68988db001a22fc9ea9485076e34346838543209a234437148bf91b6344c45f8d1a91bf157c97a48db8002003496a83d907ae1d442e888a511b60f9c06382051d5a145436a8ea913f9236e45285d10ea20e8428795c491af529c57b48d1814a42948a38c36919f1adc67848cd8d623462371c6b917c1192e000875112c10f9eae695af13f906162ec83e6801b33f400681852b9107e62de85b515e5061637181f918fe06143a787031f26344c6868be10d7216d406888ee8b57034432541f999fa00342ec8cf1030a07e445343e7877616aa0fcc18503f2344c8878c7f001a0f9c2d584372bd116ae9bf8557221e0f54a178c5d25f23fbc0b0869522b6162200dc0011bb248e400d41f9830a00342ec910f0e9e0d9c2ab958d03ea07e42d585892aa221da0c2c1851a3522e6361919c830b00342ec88cd19fa22e4689800d01a230dc0c28d0d0b6a4ef435786b90d622f8468c919d0dee4d4a0c2c00113823c9c36481850a523c2a466cc7f19fa003445c8d13073234342da8c37197203448a383c3111e22647ec88032646206c365914317c223261f082b511870d0c4e748c181a23c0a0c2c5cd030a180a45fccf11a1a21bc1aa48b999fa344c06886e319d633c468d90a9117e52249f446e387320032364c0012a2a3c2a11ac6c3222d061611a818486ab16ec21b8ae90dc21b8c46083548d2f4b8c7d7464584e218241b092af206518ae09792ac8c4b026c78344a1878248ca1cfc6310c56417216bc2d71e960cdc3a34397877a029477381d3093e5102006ccfd073e0e5c0068d1326fe1282303c3bb293512866838c7f09422f8435c874f14de0d8c09782730e320ddc33387eb2b8248b4303860b0c12346468b86bf0d9e55ca250c74f0e060ee43618f93253e2bdc686827726fe29ba210c6bf29fd0e7e67e83970e9e0e7c3338718873f0e5c0068c7f073e341c2d78d1317c21ae413980d12b3d103e35f82fe873f341c3a787031f2632e457b813303221a2461b439799fa21bc68d8d1318fe341c61b87090b5e150c06887110e1e223c41c95a50c4a0c1a130c6c3014a0c6212fc0012b220f544d894352bb900366788cfd001a22b40688d131a0e150c21b85bb27d10036006826100ba1c0ca6886170f1e07dc9cf8700801b097c37b82610e9e0e5c1cf94d10d9e0bfc4618395001a1b04a3a91b6873f0174130c2610d060b46a78861b22de562a130ccf10cd622fc1308cf519fe33ec38385b105a10e5e8d7859d259509862dd866b117e344c21b80d12a26345a12fc25f22de0984a3884b708420e7c1cb8cf0873f1c0c367866529c613521cbccfd1a0e150c63f840f1a250986678825f22de098434194f084c3097c683866b117e03442d8839f04c219f433588bf089a03442a18c7f1a36345c68990a90e0e182480690bf072e545a130c5b10cd622fc06886a3073e19f433588bf089a03442a18d1b1a2e344c85486090e0e387ca8b835f0e01097e12f8261072a0172207cd170c12034443b8667186e55dc1b4870b2401098612f8cf1072a11341308d06872b185c36786ac84c316c445f80d10cd619f4689839f0d0a03442a18437217e0984806912109421a5c1ca8397221a1d0c356912f0c0e1874193951722ba447432286c9081d1a5e6408c7d0e0e2ba42e88c7887271e04452425f84be0e4c381874f09aa4f8436b869711720b3a1c9ccf104be341c1c988c38d9e513c17f43938b6222fc22680d10cd619f44618393073f33fc1cf8cfa8727150c21b910d201a034463f8d1b1a2e0e4c38386092a2d230e33588bf01a23454688839f8e0e1c42168c0d10e21097e15a825f19e2341c45f85bf119e31fa12fc33704be1cd436092e884c344b489085932019097e19b844d073e0b3c130825f0e861b3caa9870305a10e7e16288c30e061d3c39d839f15ed230e22688c30dea1a943a186cf05a319ac33e8e291bb638d470f85931a060b4467a48c387820ad445c875119ee33c406888bf113e48b49558c7b18ea31dc63c904d190122fe35b8d129173001439d48b1876a286242ac2c727765572288c0012ab6112c3c5441988320e9ca5b44198d7e12c43a186a8881b4d4c70d86fb02d1034606887211a3105a6258947b02d2169a0c4ccff081a3452068c18901a2155c2ec88b7117a168c20c851108da1b3c03193950e991f9600087e523fe00a240fc5cd0df6) (q (ReplayFast.packedGroup 6 0x384c98c4af78e4232aa538d4e714df119ca784a6d9aca295c535ccd10b7a2c7252bc70d2bbd270e1da9300937f3aa471e804f1cd526e63f689b7a7564d7a4dac5af0a864a6c92043f187160fc246dc4b50d4923461de88cd814a0742435d35d289513e63ac822f05c10fc611788fb1a0241821aec6d10da603620e0c70522bd03462dc871080bb1b1c15b886a801b003427c835c801b30dc00683f101a24dfc3a981c11a262bdc53788db1a1a0824095892f0fe61eb40db87192a8e01743338d07170606444138c7f2b6a3462301c36d14a103461f881c1001a034457b85b90b663434683860f0c051b8e212897c81a3344c37180d11a36234461b46e387e21b8c1dc88cc9367265c18849639e9a1d1a466c3f10ea60034290c6af094d0fc665c81c107e22bdc27cc5b90b6634341cc8d0687e30fc443b8667001a1d3c27c80d11a262e0c29095a687e307040068af7119a16e42d98d0d07e2341a466c1c115ee346c68984f9001a21bca7a8be1136634344da88cd053e345c61b870712c650824dad265170526ce068875104661484388496384ca403c1a183fa89f313e465c46cb8a9e1dda27cc1c111b62bdc63f86cb09f2572468344f9832213e461b47818f021d12301c7511cc5148635786e3076a129a1aec1c115ed0c0e061917485cb1b3c3a641cba1ea3c5c88083cb21dd0706006870503961d4c1dd873b0a420f44a9881bf01ca0704abc84d500ba258c19995b511d600b20e0c1cb0a4200340df8fed07761d4c38281c10606543c172838a860700340e58521037e03947f683bb0e0a1d4c39d83030af20754024835c83830eec38287530e76070430181bf87a21d4c115821b26be06fc82a952d00021d1a4b1c0e507a254c40e094d9119f065c57c46958bc20362301cfed03aa0c0e0a0838a83830f44185830301ca0704a96452183960eec00687050ea61cec301937f0a42181c11a805d114e21dc171866704f6258c4d9883d260e2f84467869504d63e9c81187530456086c1f694d3283203624d9d36f0aea155402f496389d61ef2467cb7f16c22e041b1885887df1d4c1f782208d2b29ac52b882714d913160818af289871a5426284c31e191a5687484cd1e21180e006854f119e00340e5860329b2148434a8141027a1d4c20b85d90232160a301c00d0396148434a919725da086c11588cf028204f4301814507761c143a9873b0d7e22e491a88b70ae61094221947d0bc226ec3a3915912c623944db89b3136a56644dc4963801a1c1401480d9044247c4a0c8962937754cc57949638cd619f416e89411671233e00681cb0a421f8e2a783bb0e0a1d4c39d84eb0ae5180e1dd87050ea61cec11787e329b2180c73b91f50baa1d22301c5cd0c06136c99f48c18baa1b743a547e391f6026c2748dd90ba62bcc1c593548d2b0eec38287530e761afca3186950aee13ac26f81d303aa4be4115821b26564e7c38091bf0efa036457994188efb1784ac9469587761c143a9873b0aa2155402f84eb0af1017e02f81d28b574be434a83668a4300342a785208a4b0e2c20245219386003220bce7725a247d2180ce7705c108b68fa94d8843b174c2ea83d30439072e00687050602072c3a7822d2a1e5782116c22d039700348eb81ca85cb05043a8822903aa1814859857883d3099450541cb860200340e58d13197229bc5f086e312b600b468685ab0b5a16dc6838cf10962258a0e5ccb905b200346898d1b14de256c686820f039630dc6fd870904ca230486341cb937626fc06888cf19e249942db943b082e072c17283210a4a14840f487e289fb495c48e8265024a282a180c00d0e0a13f45389335028250b443b8553084a199c1808be118fe344c35c827316150c063a783bd1f260c043c7877c94e332e446d8d1309fa1d3c006870518fe29bc686820f14e23e4c5f08273247a1fb440991d5170529c63a795e10019270e38285750ae605144a6ce4308a10c063a7910f0602563227ec00d11b613f447289c3136e4cf41de94f5129913f6437800d23ae13f23beca6108a1103e258840e89fb00342a7800d11b615d409284fd190232ec6878a711872133e1b184ce89fb0e240068575028a04f409287050e2a223c3f6857309fa1df467ec35f06e9282e8ed932d163523061a18b1a917f1b3c8ab4261877a0982415d29106251eee08c882a860307d4a3741f983ee1764688400d99fa003445f83d103f2443ca988d03070629bc61b83611416176468341f999fa357c00688bf07a254c41d987530602342c6c7905525a217842ec93ed10de0364118840315f2346c0fc87bb0dc623026c7c7532a1e35d6341886f1c61342e00688bf19d70e2c4fd47bb9a161eeca2443019abe33ac689886f119e23041804d5f801a212445f4d15846e1812688c69b034a0db4a2648eba0c2192c2ea89028c1f173482a426d84da33e41a488650f9223aa000c0010c1d26c600089b093f700044fd478180021e02400c0011001166e000859a90230004408422180020882684c0012b29340e00093d6896700042594d0180024e3267fc00125f533ee000959099eb000477941178002045a30cc0010c311dde000877699e7000490d4cdd80024e0264dc001247131f6000906c98f7000464d41a18002068263cc001205931de0008d8e98eb00047854c578002520a615c001247d) (ReplayFast.packedGroup 6 0x1a562f1869485931ac41644f9d98923df6a7a8bba9eeb1acc62042c98592182c9978f6184ca10943494e63965256745614afd9cc62bf2590caef041e2c822d5c7310b5532ee1dd8cba93770f444dd4ac787722b1a794c6df1e5138962378e24842f03ac10b4855876a215241dc08110753d7e2da90de9eaf1c849f347918f221a9a7a7c09b28e53d2e2da87109e83034c9f644b38aae12ca293c7210a4d3ca639395749e271c249ef4511918a1442788d3932a8538962418e249e1b16c4a614efd8d8254aa10bc1dd042d24a63928928834354bc0d04c19a8d63062349c2610d263b9a686c3c317991e0e06f8f0300c235420a8c783097203540a88d0c9de7037c64f8ee199ee3c0a2e3c6ff0b8e482a74cc04d08a939ce233854f14a139ae36c89b08ac7182c99785630de539866b28ee116512c5e2d685b9162d2e2662485b518b511ae012846b17112efe55885b9177d29b64b68d56937b0f641eb89bc92af4b042f08af28cf30f444b1462d845e4ee408994d887e31c341f845fd996219a46564397884a0e5a05fc9310bfa07fc04f85f10b8202fa311c1412add14ce6cc8cdf12ae359206fc85f01be398453686790e1a188ca7285330e4239ac357872b115a305c31694cd077a02946b29147214a150c8008d789cd71c248eb86231d32242a730ca6d10fa037a536c67901be29b47308e8114d939867618d5894db242c42f8e6114d9376e472839294db293433a8a8e9217359433a8b988c473bf46c445339b3219d45d944d38ba24b541f685fe874339cc2df8e6a81bf037c26983a088af1d6448540df88ae19e406f8ee488af29b433c8533256a22b46ac854f0c4619a422b8d9e8c47153c4568d5908ae3662299c67914da4ad44568a6d0cf2376c42f85332002152a299c3610e121d948e092570c4614ca6edca6d18ce36642a784578e42115a536ca6d0cea376a06fd2b501bd3996595866916513566633866918d52c7e6ac85b50b7a2c7a6accd590b722c3a731c5ad15fd35f67318ef29717316c2dc8ad2935b2aa42df8b8a93074bf420148fd9aca272c594485f98ce1fee33a8b5a8a67260c22b452b8a5614cc57986c90baa1fec47e48338a1a143c42f44d39cca256c7328679256a399428e89ad0e1a469445680df0a9e578c6be876510f247044198f0d0cd2367c6358d7f24ae128c31784d29e1b115c63349ad9cca19e44d68ebc9ccb19e4786852d1cca3b967728b110b723572772c5b50b7a2c82732cee51cc93c3678886790e1a239478694e49e232bec4568e649e1f4b5499988a49e1b14cc23392d50ba2229494e85869e1731249138ad29ccb399498c87091d463c1ea538ad69ccb1c846368e651ad53bf633a8ba49df30d846134ef39a4a16fc5884ee58e1a577c316c62d0d6237ec6364ee3809615e276ec5752ba23422631c7090e0e318a76dc6b71a45269e37c89a6959b119c56686ff02be3bf42c34ed381b24b642f185829afb1c8c39086490cd235f2755ceab1ff23b747e54d138e4a1c845b64b799a0e1764ac64b0196022de2484c5431211342e5b08d0b1a692de66898b0c8ce319c4334867516f13b0e8eb8ebd88ce153cadb935e9d5b3ab461e85bb188d3ab62db85b5187539a6683855718ba40c271ac025171315645284acd88ce4a12550cacd0b7216fc61e49e193c2311c2dc8ace8dcb1b945c485b915412c062de85bb16012b465688bc10d622f0a568c6b50d723192566cacd0b6e2b4270dce1b187616fc5674e1b8b7a16ec5664cd19c6a16f470d4a6b99a229ac6ab4aa7954e39a45c949ad8e0a2394333854f08ce575c94189a702ba1dda0d4c361026610dc0d440ad815a26b2751d39d18913a7e2df93a89abf357c1894e9d8b7a04cc9624e998b6a4c62709cd691c26489c5954e9187721d4c2534e8f81e20c5a743c70926c24f1a741c6c3094d171e2e685c69d034d7c73ec1251fb5171e2e388b49a2307dc68846cb8e0a1b2a143c2871d063a4423e8e9888f73a1c744847b21e139e6684935e9ce72c5c2d88b009cd716cc6954cb38e4a1c846594e67a5aa17447938af29ccb1c249de93c70e4204cc5964d178b7a345a731c5bd0b762c122b4c6e90ad12a9e2de85b5154d27862de92b692af0d843848721228e529c6fd895711322ca413281251036282c6a088ab13c1203e097880e9cc31c241b0812f12ad397e2188d4085031bec2e68ebd05012f6e5ed93410b5e2ff2725c0470096075271fc071128128ae2ec8a2a9c771d648af493b8802180449d86049c6b2e142df8aa29c3716ec5504ddb9bb62e62709cd690b6a36326f0cba50b6a2e626edd2271559375606180d70a7533c66788b989b1f030c0544d5fa44a0c5a68cc0c501aa08fa4d6c9ad007a127268bc133269534562208a1499b71adca1f467199b619c45bb429385320a4c1894d138b7e348257bc72515ed343e1dd931a8b13153c2c44d0d8f0a144c3c14d0b8b76355a055d58901565362683c5570bb51e0e2a887829a030eec0ea4cf18b6a16ec5c44cbb8456073a65cc7050aa21c02640c005063127b67e789ec98ff31fc2ba85730886342263fc55311ae342422585788ed70c4c3b58316987307cc22887bc986f23f468a80d897c31c949914b838b664a4a5c0c5bd0b5e2c5a3c0c7510f012dfe28d8c7a8db71b6c36c80d896c316dc2da8d209673)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31c215836101be1c248f181250e1e223c3f6802d098f131c593943326be358a263c0df29ea2b04a53935f17f110ae38480df0e1e223c3f68803111a1fdc44c881b1a190e7e447889110ba433a1cbc08b010e505a05fc03706c202fc38480df0e1e478c44787ed148e0e5c0998fca872f2c9c38480df0e1e223c3f68fc715550b260b980cd8aae0332125c7252b5504d63eb831a82531bb42b740bf8e12037c063870f111e22643f6881b09fa184c05f41098e1a0e1c59c40bf8b1a475c01b80c70e12037c387888f0fda4eac05f8d2302121abc69c85b513ae34fc38480df0e1e226440d889710ae223c40183bd06c250841cf826523d648841cb4109806e02fc2c691d71a461c2406f870f111e1fb49d58562817f16348eb80370e12037c387888f10ba224405f8d871ab61adc21b85bb219d02fe2c680c7006e0b2438480df0e1e223c3f693ab23ae3b6c35b8a1d143e3ce439386af0b6e1c2406f870f1132206c44b8857111e211440187ed077a508448e8129026a09949108cab017e1f4c2a191eb25a610ac26584c704961d8c95d931124260422164c5b70b1a00dc38480df0e1e223c3f693ab112e215c2c78ae914420b2498c458fa3ae4ef43928d51290a32522b1cd390b6a275c69f870901be1c3c44b8857277a413439283978fa602fc64442c995ee02fc32441938e4a1c42063c03719c901ae4f98392806f00dc0358c170e12037c387888f0e4256ac2f98e631cc216f4a7a8bfa80d716340c9803723ae21f43908c1701be56ac384870f111e200c0168687005a1c2406f870f111e200c03586b30b1e22da01dcf25060e04941cb4037806e0b2438480df0e1e223c3f6803b28663d2201dc7090e1e158444787210e223984384870f111a1c841b08562806f0b2401b819301be00ec3618005253e4b54063839280771c24387888f0fda26dc3908f33007656aa359cbdb0b5a509464746978116021c18c46879e963d1c65294251809159e1329420807700ec535419381be064c34b85668c2b21ac3de45678e1217cc387888f0fda2ad492c8aea8a6704941328faa8327037c16487090e1e223c3f685f315d64cbc66681930ace3f6a164c70901be1c3c44788730b1a475c01b82c90a65064e39087090e1e1c4444786b10fda2baa01bc1930e42037c5f480372b56291c6be4037806e184e43e858c83271c240c980df0e1e223c4dc88fd0b1a00dc00293f50725163e6518c968327291c01b80df1fb232fc97785c90aae064a124c8352a49064e8ad858080d72fcca128a4a806f00dc03587210e12037c7408afb17c61c44a538ae50d6a2ada035c58d23ae00dc2c780df17d22c143594037806e1c247408afb049100de2c691d7000a163c8a388991036223c40187ed01be1acc5728b05240e0d84a10891d04ca00dc092812900d61abc910406b8d6227444e989d50e5606b48a3889710ae223c422888d0e421c2453680bf1a56150c37986130c2a1a1c3af93110f4601ac0c94b0595ca1c843848f4b007634d2572c72116091ace39093452b5600ec5b0458f8b1e2b94390870901be3d7a2c7c58d23ae1c8438480df0e1e223c359858f10623d2c2dd8cc0990b4be48ad88bc8d671c846648cbd0d6616dc3884123810e048a5f1c0df17c61c42536c6b10d6632124b6ca6d12da16bc6b74327a6da1a348608327291d2c766b785b316392c1635985bb2b55092639093190d660924a538b049ff33fec9ab8f96831b06343a448fd81be1c3401d88fd0e56577a47ec72101be00ec1b088fc999705041da92eb1d7234220d7c3c3288e06bc99b4bd1884a4d9a2e3c5c70e012ad655a943317a12bae575943319953f6638487211ebf163c3884eb986d60b0c1d88eb923d932461de80a51ebd2a3638487210e21292e0168c908b1b1634636858d1fb2292c06f87090e1e223c3f68fc715193eb61618c189a1b495c06f8ff91f5a50f46864ff9968a30cc5b64c0f975650f46074edb9db6358a7ecc0df0e121c3c44787ed0b1a43445238d6a9f97358c5cb8fc784e2495a5c5c7211e062e2c7e38b5316e62a722c6c0df0b1a2d6c6338fc78c161ac413888949f6f285c98b89109f5f081c5904fad8e12495c3b4829b28fd3eae8ed8fa79636005c1304b7784b20c4a523c0df0be71c2438789b9111d16362f9858d01be2a3c384870f111e1fb44978b288be72ddc06f858d0e121c3c44787ed10ba291c2f9458d9d023e9c2c68d6496ef037c5bb4fa78d2e3d1e06f803a96ef1c24387888f10ba52ec6d9469799be037c384870f111e21746d984250be6099430586b110e61fb45bb869304e21c24387888f10ba36cc212860b0e421a5ca2192d29dff0d1c7a343a380f63f7441e83a297af38f450d8ea896c32d846ab4a4784e21534523892f15452dce2dc8f0280771c24387888f10ba17cc6d988730d6222343fb88030fda1c8498c92590a9a00ea34bcb750d2e2dca5bbceff16ee50f45eb4effa63a17ca6bbc0df15a220c45c594f5177d35c62da90569a5f46fc38047d381be35c46bb83551a5d0d1e1a38eff14f9163e3598cc28b1b037c384870f111e1fb48688a8e8a9b1ac48a3888d0e421c241b085632631102e45e87e925f1042e1c980cb1e1d00ee01d936d0c161c843848361123a09a496994bf0816042c00587630fa615342c6858f0d1a4304a2383270571) (ReplayFast.packedGroup 6 0xc6a550c70f111e1fb4a1e944515421bac3884b9da6ce2e72759c1f329be4d7a56ed1e3271e0d8c61341f987a241540fc92c0938f271c1c9487f8e4a2b7206ec87f01b934762ad8d1c9d5b3bf4024957a9d5709aca1045698ad220c23ccd26d0f31393e7b18e4f053a3d62752cf311dcd1e4616287909d43302c2da8bfa9047208c5db4e89882a397a742ca1309e9274e4e98bb29cf7194c73d4e81a54654642774287a7620a1a32ec6590cb9149e3638526921b022c04380bd01922432239c49908e5018e031859d072939a660b8f029cc74a8c8d5831695072a0c2518a748fd31fa47d186a888e7003423992df08fa0032730c50f0a1a1d2a673c0911835208e4118ce899ab199c30d94e6998b331467384a319a9397e8c692e685cb018c17286cf2aad395636b86d501b10da61b495089a3f4be42ec8d1e97371a5463a4b9197222e6a655ccab175938e69f082d69b671d4c1e994189afb185c367958b2a0d35de38483691fa135c66a286b71b2d171e5e286bb18810a062a882810b8d359e25894b70b4e1bec39e8e529ac71adc6924ae7886e2b9a66ec6b7188132ae35b8b8e99072d1c35d8b8e972316b42db8b868f471e8c2d985bd172123063878711111e1c8c373872515d621746479577190513163a984c50805034e3a980d301aa0f544604b1d9956306a58bcb1716392d9e391872516cd2bb63a886cf2a0a05ac57682c119b9356e10284f09aaf0b1c5784d519b461ac46ce4d4f966216e46ca4d3f8a5e0d2a69dcf3109e5042e0858d3991a60e4a2c7c28f0db911e623c800c8313163c0c44ac99592352a697c4a31c7134ae37d861d08a215da691c69524f1347e8ad8e689a33156c6974d0d9d9e3cdc75d4cdd8baa0f6a664d15705061d1a65fc4950cf932f60d381f503ee1d22655c6bb1a95329636a86a499473bf4022957a992b362435b8d3a9923090c7aa48db8fce022c2af88db00511a1ea02868699131b8489f4c4da16e13b2616c6b91829299e35c8bc4916b32b435c8bce903f511c533914282d3173440f81691169303e65385b5192d29a65348d730b5e3572602cbd90d72337a600c6b70d722f9a533c2b5031e566a103c20714ce083c5914af187622f448f64a6794ce081c5784bf990621cb4409880b24412fb621b90852aed2f8e30b93a504fa19825e8c3ab03ea0ec2560c119039d2a265608c1a94872a245214b8b8dbe370a5c0cd1920c92de60cf855d096a16a25b0cb611b390b5630e82d515d12d8635b8d4a964f54a4189458f8b1e2c9c6b34b3993ee35b2167c6bf259a0b3c3524b27886210d46a1458f886610d469342078412081c66c406180c2163a544ca89041a299a58aca730d6e2a3a582c5b91a512bfe31d938b086e351257dc6d518992bae39187251939079e0f3900495d312bc9664ae59aca3c946bc4ac9886e35b2070c0e118221aec6a04ac18d72367255dc31106361b04aa74ab788361612445c68311151ece91787b2956b397c6b24ab19aae10c469a4aab9b1210d46ae4a6d886610d468f4a6b8f7a104461c44798cfa11e2525cfb521c20dec84e4315862a160a3dfc44d0f7d175e8d48a51004a462a25ec5d7004a12f2523ca8f086a29f2465c8cb130928fe452850f1e1d287e1448a3e923324647c084751f09236646c8e54943b3adc7598f7e93e7185ca3449d79c8a0a6c723431581aa0c524e9c6b11759120e012845288fb120c4e9847d08fe3a924e9cea1090244f24e8c519211d260e57989829197232c14e8eaa8c833a6c006463f8c7e190432190f68c7f426c31f90a291fb43cca038e8a859f0ce416747e78d4e1aa4046855e8f7f0a1c006477585123aaa241d1292246120c74a46298522485c201450b8a1618a473782a120e9142e84b8ac920bd0d2e0268452863f030c069823a8007039c18f834b0fce1dd43df800288ef13349fd41e18a160782143c28708ed11ee47e847b090611f4742447b9d1a11fc877447988f63a34880847921e926e62918d4a936f03fc29d493186661b7247ed1011d121204875487d8f72218421a86330dda4fa2435c54f26be1ef424395b6906b16dc2d885bf16291f4e3e985bf0b622aea3e9cab70b662f923d1caa50b5e2a8a379cb811a9e16cc58646b58b6616c457f46b396360984196954e8d0f4be445b84ad033a00a2309cb1b139e38f475482530116013c2098cdd157e317487e458faae21c422c6ccc1086e33220f4cbd1073d00de01b81e918d9158ea428b78899753d455841e983d200dc4c4839288570a3482441e9885607a439580370e42163406f8715111e35dc8eb8b891f3a182c6b88894885707a421580370b1a037c3958b8b23ae1c54447887310ba1cac4f08b890c1622547b08db2898f3c1c62741e9898e10ac01b872101be1c5444788990fda20c440d86af0d622b446168c5b1e16312464890670de204940f48372898f10ac01b87210b1a037c38a888f112e1ea43f688571e061ac45688c2d1302316c8eb935f18fe153c0028ad3024a2ea47fc8eb8885700dc2c6842b01be00dc3908f751e0510ae75691d71541031e6108c23184a0d5460f40bf955604cc5cb40378e12031c06f870f111e1fb405f80370b1a0d848f181250996131c215836101be1c248f181250e1e223c3f68891045224c460780df29ea27f45f68c0117d23072265c037017e)) (q (ReplayFast.packedGroup 6 0x130c9e5875300660fcc1ea8745045a12ec366c3d107aa0eec5798089010e331c7fe422d8d82458c84c8af880671d4c031818b077600f401083d10326130c9e5864707d60f4c1ea81ad0e1a19fc19d871f20fe428481f8e1515f208b401986228c8f53ec18581e903a1188e45680630e1a19fc70b8ee0845b08b41858e3a806713dc883832b05b21a1436087450a26240c28b86a92202191c17d80eb0d9a3c5c43d8033122d177e79787d28b3f0e2c1f68f110c45130e0108063031600f40c9894307a20fcc57984bb8bc2423a215c75315f50fce1dd822b1fc2026466381e983aa044c73b40ab8d823f84a0f8cfe804300f4031818b07761d4c386894706a60d4405592c103d20fcc2cf842b0e921b6401094fb05fa0c2c687838b19f6022400e89a3200e39cc3414021897614ec3a992d10d2a24040078021010e164432889db131211542618a4a8b3f1c34031818b007a1d4c4a3835306a254c434a874888571c34031818b007a1d4c4a3835101563d3496043f387761d4c2158f4d0e921b642ef8c7b118a16441f988f288571d4c2cf819f269e4afc000952c83d31d4c4a380c786a223ec47540ab807a1c34031818b0ea6251c1a9877b25821b3c38f92d11ca900f6031818b01c200f40f4842b0d8a3c7406383d507a21d0c779822d01563762063c6c51e3a018c3a9870d128e4fac9318c9b0f0e00b4063442b807a1b3c031842b13521c3c4478b472b3a2eb2215c0e124ca0e6e6338eab182107a601e806303161d4c38681e90d8a457c37b86f507360f4c3a185a322b6145425c86dd004e485c3318f070d050e6e3a9932083d3018c0c5803d0e1a1b5436786d703d20f041e889bb0736092c215838a873726a45a5870f23c6223c092880319762d1c0c7959d07362daa215c67f15620fac12541e98e1a1b5c1dd8753128e0d64079822b1a021004164838a807b018c0c58193007a1b1478e92c107a22294063ccf703d2320c3628f1d19ee327c070806308561c2449380c6885733dc07088c0807b064c031818b0e1a4b041e983d10856423c01e838b0dca0384386867f0496385c3e9cb9113521c4201ec70d00c6062c0c992c1211e10ac1e883d301c2475c67b86e5007a26a446046e58c2e35f4a8394ef293d00f611383bb0cfe0cec12583eb128200f4325c17f03a9092e19d867f049647dc797442b87a254cc1e983d5045a192c055c0f526ee02ac0088e76849719fc7a441e999ee2fa40f48b4b049621645c641e997d249920c9c75306cd018e3a9870d01be539466a86cf0c2e09643a380630d4e1cd4a71418b83d2062c0c986e519561f4c2158f030e4a2dba215c6e50ea61c341e88281135a2d4c5a78b5906aa15245a88425085526b665586e50e121c3c44789ad0e124e3cad5839f024a1c8c3908425173926b6372949717191f4e3728aa916aa529cad58b950e4a1c845b58ca31755064e0f4818b032609c479494ed0fa63374acf47d383d2062c0c9860f84e25082215c3d12a620ee43a990550a9e4b4496089fb0a3615dc57c91f90715064e9b281931ebe183c4568af70855183e1dc87530d82129c7af424995f23d820c9c75307a20a04456936518ce2a346cc418b83d2183c65581931092062c689895b19a256ac3b28c6d169e09245a8418b995621241dc87530d822e8c66887d3031626a23e9c70d11821f4c2e6816b0cfd064e65589ad16aa2124384819316d5183e307884904661c3c44782710fda48f4afc92648fa71c446d3873a8c1f22940f488490e1a256c96a8b010c1e22b457b8cad2b560d8c56989cb1891183e1ea83b90d821b3c36a871f0cfe30245798af9128203bc18d4281812a1d220f4c60f0502038493286e529ea2d045998b3b0e124e3c1aa870f167e04940f48b3c8503183c42480e11ef23dfc382828129ea1f4c1254f7f99a253d4125cb3504962cca7bcc0e124ca183a5a5c36106c62d2a59fd4f50e221c8c59f4aa184d63042307c60f1541320e6418b6b04962d52550caa10e12319a550cbad01c22a846084f618462100a307cf6117d21c343078af71ef23dfcad58b549eff2bdc5f4892719593de658083a10e0a0a02493d5ab29d624a2307c3b307a2183c9d0892724c606940118011004a515460c492787a20ecc3a994f7124e100a7b0c0e110923d845b589ad15521c9476d895b17293d864248f611ec71b3c4524f61a5aa0f046318cad18ce365c7bc95da94334cbc447888d084a436a3bdc6c107f655ec7f08087013e233c50c877b0dfa157c0cd93589d5b55743bd84b699473ab465185789ebf2ca4a538d64981b16fc5564ba38e0a30325cbc65709292e365d18b8d06aa2e5a467c2c710aa54b44e18515119d32267948c890e213d6623389a713e52e865d08c1092fb24d44be463b886e18ea7a4c33b05492ac61138ab11e5e250401e817f1a01251e1dd82e1128e0ffa558c259052a302419d801300460b8439887e694db29b45584dfd9bea37f414e8db0867f0cfc2014f4784d641ba79cc09f20d13cde2a788008ad320e42b44151abe24dbc9c1841302a13cce008814500bd02ae11783bb015508b6117862d04593c763a981c08073313c01c8c589e172e942db8b8e9e0f155c2ec94c106cd2e6e3be8b9a945f04cc5178f1d0e1d3bf62ec90549db704cc8244ecf97f650cc5614eb9973250cc5564eb781f2) (ReplayFast.packedGroup 6 0x5a4101d50104b2186a0b4c6691cca30546bf87230b66509a068c1af032a19cc0068127007200dc35f85f30cd21c343388e65196203446bf81910d120494099955f167103460b4938501a106be3fd8195824e00e401b81af032a508413280a30e121c3c44787ed087a0494a7a935f1d9d06be0ca87090e1e223c4018269087a04cc01c8125040606bcb054269807253d401b8685032a508413882690e121c3c447880305710856384870f111a1fdc4478803087a0f0c99391431aee4cdc3b482bb02ca03a43e887b704290ae63848aef15c2450c1e193370f421da2100c2650145065601c94f5006e049c1008ad7032a27ac13282b901462ef439185b31db60c9a051c6bf076a0b1cabd80a3013a07740438a0918322f444de8e5509561aa2193d4f507922eea15cd4f5007200dc0938169057200845df42b9a9ea10342618125026610949b380211775065601c94f515ae00dc3958c2f178a0a7c63591b5111e22643f688391036065419382b8840315bc56b8c27131200e46178037024e568c62c839f0e0e08cc6358c5f0d9e529c10086bd189e31fc52d439f95ae14648f18133064f0a3462742b986ea0de413ac35f04ca0f1a0fcc2cd183103463348e12807300e433380df0ce629c400640bfab46037a05cc6cf17c500e609380b90e0a22e405c870500721a140fc80bf017200e435894f501a21c245df83c881a300e405f94f501721ac439082751796034455941f9876607e49d042758c16286438740bf92b602e601c839f098e02fc05c860b0d621c8413a870920222a9cad542758d621c846238b73159d02e616c83910c161ac439081270982132c38483610e1e454c997888f111a09d4134842f10e6221c3fb936d0a86151ca5f875f064e1f3c41784a50172141415c868e8997182c358872113c23b6c2658894817f131c01c86b10e4202fa263c849073f00e43588721073e131c38484f701a2209c2a68b92898f0e7c01c86b10e42131a27bc54d1621132e1388a9c873f0e7c093849b8d86507c1c9439f80721ac4390859f017f02fca7a839f0e120d8406889cb17e50e7ea538bba817f1ac439084cb0e120d8442c8abd1e962ae201cc5c500721c1445c81268073171401c8c6d0e1250849c78271017d00e63a9860f093600e41cf86df0e12131e4f08f02873f00e424d81270e1e223c1cf8b0910621c8c39284f7294e323a1cfc6c30962177c17f842502b22c7c1cf403980721c242634039824e568c3878add111e57dc3f6923d04e218c475c80388937049c0b4849b0c4653b43d14623a4ca2d9c78144f78e4621fa24dc2330e1e223c3f684f70935183e1e882808be7185c367950108ce53e22efc75307721b0c25887cd0f16507c37a809d0d560b0467f45c5a9ea2f1449194208b3f0b8c1c940218962557442a86fb004115bea7a8bc489ef1fb43958a2f17323f1c627449b95ae3f1c556431d804a06920d4d42119b9049e0d48675024e2e3a0d4c00b04ca5084005826519ba27aa093c12703520c7400582650d6e27ac33983dd006e00343338a6e863b002c13286b724763a7ca4341a98016049c13281a907ba13da0d4c6b713d648ec5958c6b0b7e495c0d487f10fea27dc430872d09361b9c6824127863a049c031831c8a330d8c77c431d8a3216fc35b800b04ca3222076c31d01d9146628c806315dd146600582652a4110b61068d88801710b49af812500163f6c633442d80162c0452b4421886e15ba1e4c4c3079e10321e3d31f23c20fea0cac13306f218c48cd400b801619d4307819486e31fb47e3419599ba4992056c29f15d9002e5c7801b006e002c33386690ce630345568b5b001a2ec405686cf19aa2e8412c9504824f1c343ea400b801633442df85f31539002e35b812713d609a413a94f500361c341c38037098610342128437085a04941b88195078e1c24ad5870f0e461c946d2888d0fee52fc005857916ca2e4c59e87510d824ce21e3c1250af22d420cacaa3153a4d9cad587231549049e00d8037169a006c54f85bf0d6e53d4ad581a9166e1c945ba8ca316bd02b616c9427015a1082005c7090e1e226440d888f0fda1ea4093900f262e4764005876307920f1c3b39213032a487c98a44f79ec600da261cdc30dc21b7ca0d449b8af24e0c0928b571afd06a62df86b703510b4e35b82d2884309cc6db42d385a610cc5c540618266018220cc9e71365103682486df0dd6478a1f9c5751f9e15cca2e814685d719b4ae5425f906a2bf2116c6170841085e38287cc841716b435a41dd8c3a2ba200cc5530031062e381820a81570ee412f403d8e560baa019c90f0fc9008620c840c8037018c0c5803d00420f44019822d06a64f2c00d86cf0db21b3200dc75300c6062c1dd803d00420f4411693cb0e1a00cc055864707d60d4c3a183d50e3e395400d862281570fac1a9874307a60f541dd81ad07ba162c055890f0d9a326c73584f70cfe441481f910103ba17ac2e28216845b008401983d1007a018c0c58943045a1b3c36c8af3190a0fca116c063031600f43868943004200cc3a183d107aa19fc604822d07e631d472a850f115a327c6ec85df004200cc3a18063031600f4386894307a208b41f98c750a1e0f5428c867f0b3e130c24d87be89874b242c3422d87a602ac36e81938a2a4be2019c063031600f401083d10326))) (q (q (ReplayFast.packedGroup 6 0x27c79942cf8112022c0438cc706310b26045960884d3345462b426791ae3b720f1c3b703c5010e0218452835f1fb440181ae80bf017c4ad804d00be34e401b422984520fda10ac2c504c106a60cd83b082132de416a405f809a00e402f8109042a217a084c26700bf013401b80390e1a06a41c48109111602941c4805f09621e2c1348ea880bf0b2457a80a5256a0ef485893af03a6017c0cb82410d310b2605283bd0d7e3e9c1308b1b23b6074416082c525ba044c1ad84f11d6213d2134c48f22050426026870d03520e2408492b5146106a601c81a90e1a01341c3816304d2029416c84c10d0611bcaf28f1527f63a2a134c04d0e1a42ba10acdfb0a663f6a0d4c03923ae042602680370d7e042425882ff009a1c3438a888f0fda06a4401827b070e00dc01c867f1c2e41fc9d18f030b6a0a1c625821482131c5444787ed035209a4ab5810883531ae40d4410984d2013408442878d7e0edc143924f05ad0856a7a804d17aa1ca401b8685007206b41648f4b20ae08545e542c9809a00dc5e4881f1ef9078e05081e3073d0a1e0cf8d6684d353d45ed403398ba00ca076c4af087e187421140638a5e479a026c04d00c603b401c826907e103b6134804d0cea19cc0068a4d256a19d442f9147111e20e43f6890b1bc204bc48f862f21b102fe35f8f1d017e03b2134c039044e013413491db024a3f6c42f4269809a099e33a885f252e2d1a0f3c54f1a4502fe10d822b0d7e0eec3a991b9017e26c20f1c19b0272073a076cfed05c603b2087c5dd239903b635f83bb0ea63fb43e68401080a46e48b0833107aa09a408780ed004604e416784ab18ed043e35f8753237246ec05f899480a7449c8fa404d821e013438288b900720134382810f0ea60f9c171870d00a6078c1f7894683c700e4029822b044e086c0268705021e1d4c1f382e30776085c1e98af30d2a4ec40f1858880a700e40268705021e1d4c1f383bb03ce100c386926307761d4c2008f1d00a60e2a0f3c039009a1c14087875307ce0eec10b8f1d0e1a0f4c1ea805309864ad400682670efa26ec4ca87150136223c0ea8873024a04f420b92f906ce127c363868d03ce56743848bc284cf153c95a8f1d07aa014c1e983bb145619f4133824b13ca39da133c753077607444ca84eb09d23f74143424b89d64f62029c3bb0282343c0e784eb272615da026c039021e1c3402686c31172507c37c80cd00a610bc0efc6c3283e0eec3a988b90df203348dc9165014a476ca6c811301da115c20140ed9cee394c3a19352819b1d4c1dd83d108ba099c82a8b7f0e8d014e3a986c3283e22e4052805906a60fbc8ed94d90226014c579845680b3273c0938b1a809b1d4c01c83bb0e1a0334113822b11e60e2c026873b1c2a26c43be867e809b1c3401c80cd044e0e2c13d83bb021e23cc115821b0ea601341ee87350d7e4f541f78cfb136233241e985e11d5e1df40f188330976257c33f824b1812131c85d90cd1fa64404882805929ea077c07641e7ab3a0d945e641e382c2046c25241df83be079c7ca41df83be078c7dc40cd8ea600e408783bb019a1cec386847b080a0e2c22383d12a660f541e9847300a626ec04d81d502720b22029c5e11d5e4ec40d5805288e70eec3a9840523762654a6786952762014a066c70d00720eec3a9847b080a0e2c22383d107aa11cc0ea94d9260e04e406691f488e7043c35f87350e1a00e41dd875308f610141c5844707a254cc1ea83d3013613ac27484e31376131c23981ce88cb1a0c33f8465092911ee22383d12a660f541e987530072043c1dd870d07d611ec39d91611c2a132c062809b237603e40808dbb0d06383c8f384f109ee07540898dd089ef36b40d6816318ee044c7058e0923ea16842c044cb87a60d6223dc44707a200e408783bb25e246ec1ea809b03aa044c8fa810101f249bc35f83eb0ea6176497c855706ce137c2c089310cae119c23d800c88e71c3434a877d276216042ac858702e232fc23944c7a5f21df420b939f1a31130e92d8ac0894b1df468c426987a20f54134809b017e26ea134c3bb04d20752223c7530072043c1dd8403088e026c1ac83332581111e01c83bb021e1c343a98401009a0e2c050840303aa5364a9b8139088e00b493182c9859247d222bc7490e8e07dc199890323ea168427844478ea61afc3e6855f0df24a943a4874724c624ac27884b10d42165c8fa442f8776089c479821b0716222c217835115f2284c2558ea8885f1b0c05289cf16360b14160827f088e3a1220ec8cf0d3110368768dd1226d0f2607d91e6873f10749d282cd0051028609f80a0864f12c435f809b1a021e2c69f84f085af12c450042bb896206642d34269a9b2044c6e8878b23e9013601c810f018e00e402685d10571013647d86bf04d2174c2ea82bb0186026c29891e7277218b46ad804d1ba212bc22b8452857726ec72a92c0857323ec11787590776376479386c90a52260a134c8fb1bb23c9c2948c748353299c7e38b46821f1c5444787ed0036099442e81a910e9031e063810e843b009c805410f845e23ec83084f9021e039410e41f99caa270a0d7d241208e48ca0cac1f9157d05a69508537039d049e12982d681a309ec00d40bf8d7e3954a934039832a00e406880370e1a02fc14f94e4817f06bc0938039006e065405f86670d7e) (ReplayFast.packedGroup 6 0x1d4c01f8e5909520cb48b0810f22be3c741dd8fef09820ae4072889b0806042414189bb0716018c04d83c902c621bc3418db11b820b746fa8e05054e037215cce590bda0a963a9835915e62f7201fc557007d06765a58374807f1b0c35f82b90ea61cd42ef858f2376063c1dd822b0136075409280c31e8a09ec01f819d0d5e17642d1942f221e127c26d86c707820a945a28b43166a1a34a009232854b0a945b48b6d16d609cc2658ea6854b48cc4028807238221c4ad982730d222eaa0cec19d16922ed45b887a316ba17141b4419d81be173421e8b54807f163c06191bb013638842ed810f007e0404aa684ef0b42067488783eb114d06763a98ff107d60a9433f8683172e1d1201fc58f237606741dd822b013607543a984050e9605fc1d187ff007d1d2e08184db25f1163e3a98e210bb6043c57980d92832163c08785db1c4203643a98af328321afc2ec87530e9624c44a345df90ce543a196c75304c22c6c3618ee71c7a3f848b2832d0bb633ca254c3bb0ea609ec05286c31dce177c8b282d70952176c0668af9024f049c18b482d8ea6351a3cdc7390e6211ec97884008ed3255c847458b8b1612fa0e6c47109f607343cd882d2565055e209815722dd0f7e07483de8b6b146c06c4519890e1ef2271ca8f0cd22a62207c4c108990aee3a7942f257a1d1a108cdcf0e75016628c840f0422016415d84e28a333b9402c82d9081e00b4607440f9a92568c53443278e061d3ca8742bb8b6a1da46f041098ea6042435f84b1064e0aec8dc91610d4a1aac6dc80008423378410894ed10f5084643d8ee5077608447f78518864f08ac19342119a92016453482d91dca222c35f8c0f0b6a016415b8ee514d20b644458273081e3f9c3f8818f10e20844860440f80b209cc91e9259081d16d66b585b51b21103e61085b5184501666a48ea11dca103c43f80590d86077c45c941f0456086c37a8e551ca521fe207887f1aaa01344b640599a923a84361840f1dca22e43a9941f0dee1be408785db019a2be402c469399ea25bc754440f881e3522282c1d3056a43ea223c19f1161103e43f84470a0a103a223c87b0e5649946f0440f90fe3a8443d805f1dca111c34988950d26111c6aa887b081e3b941de8287033e39746c988cd024a2fdc0ff891d04ca1fb458d88132191103e2078518873b49043f5922d06c60ef41308b1b056a0d0c1ce9013031e07fc4664895912a025e1e18096912b32642da8ca8881f138c2078cf700be25b2207c40f1a16103c33a8cf0881f037c7728287081e17f402f809707862e2243fc87f1d41163ead18eaf0bb2163a445c287005921fe772859f1a910d9636083bd0636481404f836490f735942da8d8890eb2c6caec89ce90e70f5496846e58dca2992431cd6d19d231bc598901d1b2914ce92b8533123921662a1813320e114a639883bd01325444aa24097812e049492087eb0fda48b440988c92555025e05283bd23b6074c0ff8096812b025482a412b8b7204ac49782090a5121561bb92090fe618e4094c83f025120d64328361248d15b6097899f0ad920c653c805f14fd20be07b95be903f1d542ff8877103e229c3d9c82f0b0111f63d9847c905f161c2ad9254903f1dcc8be80250ab249542c14243848632423fdc01329c11f9604192c28fab013463347d3877254ea3e8c2e718351f3e13d87a31be91efe4a08bb68f474fe45d7826b1825006613082c300311e861b08289113a50f23bdd43d0692490a0c3c5b5025e061c3f6883906ea1bc4989476986920bc613582f1249a44ea3b3c5e719bd1d8e6018349173d1d7e0ea81d1022600fa394c4911f311b9659082091f5e335a338d5970ce110b666f842d16511b869638bf48b9b013401b43258af60c9220ec75307a2107414042b98b9a0ae2349cc510b6a31822a4c6b10a9245543dc842504ca21c434946dfa6b21bf4aae42bb857605221c4c61707111b3633686090c991b2623395b68d6b15ec8c646a981864b6a347c1ef03e2443a344c2c1063119c626a958f285d191e06b926a8c67287c51c433580f6546407b833483d707540f581d28c630964197831089070044241462d9e6212da311cd9b20c9187619884d48c370cec60484d48bdb04048f345e98a364a022f3cbad0692304200bc319002e0c6a2c7c58f285d06ce0d98fd703663b5479d45d3932e0c6a27cc4f9080117168e995b287e33a3c6af4241a31a0fc20f5c1eb0481167e381874f1f25165e76480d88adf1834786454da3d22cc229bc4110b0914a68e181bc8943063c25045199b2a14162da8d6c89f349c41ff44f784e24552274c09d0205138e66b85b51999132e26585e90bce4082265d0250bda422a263c6b9168d090e75d824305ce3db2261c27304e22912257c6c1095e56cc132831b0626023c15a81bd26524aaa257c7eb0fe648b43d692ab037a0ad404791768957246446c44a5831244ca23dc7310e72101222ec45d04d111ce0a28a610aed11760a295d488af36542db8d4a88a716ec573401980324bfc50a4447999e16d466c442f8d7210ba21fc6092b8102861dd822701410bfe17f8632885f09cc89f44238c3a08e217fc6e905fe218a20bcd951372346a1f8d3e1164d097e62684f2841720d412f820b16090ec635c919287130d749d24365858a00ca17fc83f1d2d0b5e37c8f9285ab)) (q (ReplayFast.packedGroup 6 0x2edc3ab8cab0e5a1c943908b6f0c1e2eca0dbc12d024a01745568691174a16e43f987ad036e063c0d183b9037a04b402582650d222e9402e8aad0b7232ac13f892923622dba0dec7051172068e0d189d303460dcc0de81a30d222e9402e8aad16f608342dc812d024a0ed416f8d5706be2d6c1ba90190fe60d0c3d6928b0d310dce2638bac85bf008465541bd80ba2dec3488ba5155a0834096812516de49043f6881307c60f0c5ad41a38d222e9402e8aad0b7204b409281a3210e2dba0d1c691174a0174556812d024a16e40d18bb30e42114a0d1c05d155a04b40928691174a2dec10685b9285206f40478f97031e068c16f8b47076a0b1c9ac957b075e0d7c132919485bf04b402e8b7b079e293409d808f0d222e94556820d0b72049404893e3171e1c8c2888b9e83470174556812d024a1a445d28b7b041a16e4a1481bd011e3e5c0c78b99134a10940d18b4701224f8c5c787230f162e7a0d1d35910ce55ea02ec1a300ba32aa0d1cb5b025a049448e91c103462dbc02e8b8f183a52145cf41a380ba1a44785812d024a0d8c3928cab23a10676a24937f176d017609681250d222e940d18b6f16b60b7c526819d0fe21fac3fa8871245a22648a38bb7099e2dec1dd949b06e62ecc5cc83e10782167c26a8b4700ba2eb21f0c691174a04b40928a4d099e2deca4d8bb30eae0d8c9158e83168d0dce16f8a4d16b6068c0968125033a1fd444c9147176e15843f042df8d222e940968125034605045cc9449176e01645ad8b6f0e4a06743f587ed245a204c9bf8b7b0786025c8a1949107c20b7c5a341a38d22061c1938bb6830f04b40928fdb16b5005e3988017216904b69af8691173201640968bb716b6451c4478187171e2eb465584370ad1061e02f8bac825b04b45cc869106e62dec43b8bad0cce19ec5ad8bb10c121c2c0d184d3155a0fec0c344d38d222e9410694330fda204c1f183c1029a2e7c391885887f71a4402c8b990e4a2b9c5c7859f098e3114494437397320dcc55687e109a50dce49f837316de0f44681838316b62934a57814d173d0dce0d6874f07220644ae48b9e85d324745ad4187864e2dba096cb990d222e94006812d26fe229c5ad8361030e0dcc5cf854309ea04b49bf8b99114e2d6c1b0818706e62e7c17481ff0e462dec348805910121fcc40c887924ae32ac19391db16de30cc5a342e98e462d6c5bd869100b22e642ca87f3103221e492b83e507c609941a182e907862d1c5b7853307f652522cac5430d222e9400684f5907e3a5c5d644d18b2a24720c3cb7b0d222e940068aad1f1e04cc74e8b8103023e2c23f8e56825b1a445d28a4d025a08242688aac825b29345cc812f0d222e9443f874f030e2dec26884f5173e05341f68b5b1b9204b227ad4af16b513465cc8691174a1d3c0c387e116f504b61b08a4d0d222e945569199025a04ac74e90650d5e023c268842509ea2e3a43fca4d173204bc7a847e196b60d845cc812f0d220164a5792c5173e109401f8184823b04743f0487b8b6224221efc1db07bd0c5e1de831686e74dfc1b946898d821a22318c8e70c610b561de82d48847185c21144218b761082403c7291d01035606a880690cf045445948638b5e4e6a167c3bd059d04c6688813090bf1d6461b483392761012411d4c1211d1e4636087908ab3156455b40ab8ea602aa085c95b0215201e06b88328ecf16ec5f640038542000a3a5c04f29490646099854303222e0ca33935a8d2324fc1c944d3a6fe2932218c4310019114ea488b5a879f114c1ee83cf02c64ed2229caad07ba058c5d2823d08a62e640a58f8e88a70f741e78163070a416a173c5b905ce0ba4a1b43cf976e2ab47898b5a83472eb43a791ef176218241ee8cab06c252f41328c45079e1c943908b6f03462eca1e7cbad0e9e47bc5d888770cce32ac3048b8f08a62e644ad8f0b29220f3ca0d411da9324b5445284d310920472346c36b0ed519d66768c608c7f20e4422803a8bdb1b3ca80829f05820aea2f4c7bd1ab911762a7845c834755ec1fd81a3251d12de93988ee872b2bec30b816b072a08b4a8085d91ce212dc39a934c8bbf33d4ac585e88b8b353c7b785c5287633a22e2cce91ede1c8c39286eb0e42361465a8da300420f94431881319461fb48f245c39aba0164527458f88661adc33b827127e63f1a2b1ca7f007229e229dce5511bd145e1dc80ce8a0b145c4e844ef9baa14ec06a88331cc1136e3a98de489970bac9c49094823b0f5408e44c984b247ec189411d8e06174496a84c9099648dc08e80250ee61602265c587293a195c47044c98eaa170c4b444c395062a5a254c63f09910a0e2618282893f1e8c83f43cd8e761be41d543c98b7a28ba1cdc237044636cca8a80d886e71d3c2b143698e463c0a1acc3b3057e0f341d7432d82c2046c68c4045808a044c0e28146854b49bc152403b8a8600ea130c3bd014a14141304317813e0c5a16ec6c119490ae69c588650fea0dcc375959e8507294c1358a4882130a0c08482b907362eb215cc2830212311415c942117890ae608494f50507042413d86671742539443780df070e217c14186b924b2017c33a82730fea2e3c6f6872d0b763d645cc428386ae1d9c7a38bac82130d5c411827b0f460e1c83740638dd652f201fc753007e458472c810f00c608ac2ec8c7480c7) (q (ReplayFast.packedGroup 6 0x396c52f924106c61fc443087c702620b6400280a71d7618c40d984870916118c1218a8b14b20a247238f6508ee3da2121cebb04e2090c9fd811d0d6e4e2c53d424385660d0c26241b39d76396c21985850b0e134c2a085570b8206cc72389850c6506ce1b193fb110a04745c18a76814f3cd41c1814b0eae1c0c1868005014e0c2c88b41859c920a747aa41319cb609ec1418f5c824f011c79a80650706052c1bb875700ce1c64951872909261234219807301e309ec182813080e73aec16c8631030a06cc19d828915ad011e79a80650706052c1bb80670eae1c641fc8047091a49fc3d981f1024d011e03283771e6a0e0c0a583f9008e09ec078404780ca014479a80670eae0ddc1c1814b07f201cc02383f50e32199c053826511ce08d47b582891c36090c12e83790fe221849c589291849097635b8c66848730fc60f8cdd087d029e2b48299052a0a5c31881750026363a039d25500e60e8a023c04703e2160c12e8586808f3cd41fc83830296011c3d980a704f6049e2e894e9063e0a5c2b440a7808e16142ab8f350f6607fc1c1814b0eae1c64ac1841f014e4a8c3948493100e0cec50e8c87281a34b2053cf3507f20e0c0a580a701e3186c2b440a79e6a1ecc1c18e35024e1b0c05380f10629049ea9f84950a1a17e44db40a79e6a0fd41fc87570d86049a023c7031e6a0e0c3ab871902960fe41fa83ed091a121c24584610746029c13d824304fe0dbc023825d1cbe1c048bb869f2581097679a83ed0af6443a121c7030d6a443a053c46308c21c0c2b48c0905320a5414b91f11f12004c12e80c3063e155c0538fdf11aa46a43188a1d04862faa1d1c02315ea0a542b440519e6a01941c1814b06ee0144033433b961e2c9456a8361023a08d458141b39d6a34341e581b282630ff47ae40519e6a0cec1d987570e320e0c38183d120aa0e8ca98814d09aa09ec09883af00a22842219c1192ba6161a028c6ff0dfa0db41b58a51091a121c230856918f24f34028433b853237c419d8502874700143ab83d1050205347a0896286ef019479a8383024a4d7c1a3434f8aae452a053c0a7015200140ba43159e6a0e0c38187b307ea45b2158cf09029611b48ae854f0629082627a814a82db08240b6411d8b7609c435b843710a9019608e806482cf4954096c11b0f8104763ab91ef023a1d5c38c91ef0cce0eec79a83830e0604b4303950f069e1ef4212816705622a3a0b3c70302ce00321a7d50f001a0d3c0b3c0690746059c7c9827b182209ac737434f951e291c158d5f32992297a096c75723de003479a83832bc214d422682b1025a29cc6298a7c825b47bc29a95e1001a0d3c6b28d25294604b21a7c00d089a314c6a08271215215b2158ca871b12357453682710ad9019603287570e321a0415887570e32199c79a838310d631ac5498d971ad235c4138812f106a2bfa158c7570e32199c3038c6b1b2e209c6cf416787463e4c13d8c451cdd04b68f784c10866578429a844d22450196032863d00cf1d5c340871880cb3cd41c187570e060f74096897b0cce09ec4358065178a2fec6088a55051204bc3048c4500ce436430383e70fd632cc0aac3610e161fdc42892af070219342a0815323e5019679a866707061c0c135863d00ca313c52d862b0a210196135863d0e160a24a1e87a10fe21fcc43087c7107e33e48a882b1151e0d0c03281670a1656b4572412d8c7a3cd41c1812d254618c43ab83dd0e3221ac333872909261234af28154830b3da475d8f6707963d920aac2d902aa319c14490a7215a3bdc1e590aa825b3cd41c187570e060f744bd866710d604b47c9815584e218241a7815507820614138870b06c20a24451434f84e229f46278d250e160d84144876682ab09c43048155030b296c66e8c41025e4e2c49a837682ab0b6403388a9162a132c36384d480cf0a241b0870b04e2182409790e721b23a4c3e187f910d21fc402a8067055e0e041be82eb0c9a218419081550a0e55dc4ec834e825b18f479a83831aca2a3c0c287750259061619d86e2825b350451281852582443c0968d790d8e17046cc85430add1e2ea358590825b1d5c96892c129a604b23bac7570e063e4a3b3c6b72716216c43287f70f921fd41c082b102ce436211cc023002246fc63c4111822208e43bf46e39e6a0e0c1f683eb0a162bd49d792371cb51396272853488a7114ca2e469194ea34ccaa58c8c8c3b266c110459592c2100a271c4e3152515a66a689d7054e0a847a9455f86661872299c94100b914466338cf918d513d62a795b689a72a2c51e877514b10dde1bb86f10ecd133e5e0804d178d131e1a48069041e0acc3e291d488a7008c00e8c7f090510be0438c7f0f190fee0cd81dd2b5e157c35f8c190e7e1a9a1f1c361114224721f0c609085d0f3e1de80ce86eb18247e382710cda24e20a8c5510ffe05421b9c5bd06bf04cc094c27106f2560409487f285d31a5488742df84e201720dec6b70b6e569a0cece7f00b904b636b8c7a80bb061c0d1937f16b6068c0c38757033a2d1c02e8aad025a29340a5892f0fe2153c38c88610ae6199c3718bac833b068c02e8aad0d222e940ce8209149a4dfc0c3c187176d06de73e812c833b04b409282e90346017409681250d222e940db8b99033a052a0dbc1b7037a1fd40d1805d155a1a445d285b90016) (ReplayFast.packedGroup 6 0x40f200ec1511d7a00743a981bf0f7a11240a880050e0a4d7c0678146837f06fc141801d009a28dc00e854f02a215d4adb8463050602ae1c580aa837f00740df86c11d2106fe00e854f0ea606fc1a88353104619e438f8694837f00743a987bd02a200142a787051046178c2f0832d0b0a1214244823b037e0bb417084c501322bca0dfc54f0aea04f438287bd003a1d4c22081bf039238e4188918d047108ee3de854f0e0a054400e88230bc60cb42c284890ea6256c2248a8f0476051c72d831f07da258a0a3c147022a346211dc01d0a9e208c2f1875312b61ef4224844102a24ad4002870509f210144fd83d3233e08ec55d80bd231a3a249af811500510ac692e831a83434cac180401d92b6054495a80050a9e1c140d0801d007200dc2ba93f108ba04f406786bd04ae1cf468381611d9500760d082830f7a10946d0801d256a2d846d0845729ca544a00ed2b50f7a2d840a8838d0892110421280050a9e4d8463787210e4a182448e8dc90fe21fb400e8861102618e41328ce9196a368c50483c683430a0c0a887bd0892110495a854f05622d846708d43152231a46c5820f06c216dcb018caf26c23fac8e883c10e4606846bd42b19d0e319a141c7bd02a2153c023935f2b6e099e2439538803b007c00e818482a305443de4257804e05f211ac72d0e221fd492b8d5884170574835802914361b7c328417d8d82187c0be4151a6be04ec382800502a2033c36084410a9e575c8eb92b50416166c73c82c50d7a082439f81a12b91082e36080890116023436f87e70ca21cf4765418b8d8209fc12b817d858a08220a8d35f000a4ad48eb854f2bae0ac411a800b02a2011c51b82670e0a062c0be909325064f84593873108060d444b1418ba56a475c2a795d7056208d40058151008e28dc133870527c200140058047146e2c9c398956708020d441a991a7043e531c06c4151846a11042a795d7000a0acc7d6854f04164a0c8eb8151256a256c15982b1084a575c002870527c22c9c398818b00160a0a105d1d702a24ad44ad820b0566008c64f801f0562153caeb80050e0a4f8459386af0e624d7c84981250e361cb43fa82bd19fa1b2a15ec00b084a0a0ea72828285670ac4220890d1cf10ac62a795d705371c14953423986de397a11ac54f2bae1c1495391d7256a578c220854f2bae1c14005823508c6119c243848910ee08e451b829b01861aa41a98f450f7d0a6e9858ed306620cdc188423980160f6451b8239034a0a7211ad1d7256a578c220854f2bae16140ae906b05360f4414e801f04690a760148a0929e50a6e2a785810e8217842c284092bae475c95a80050e0a38e43288b2726be424c8d3829b0d524eb4af5429b95f211ea14ac04f1dc50a0e64f88ad1b425074a898d9c84874be426190f8846b09fc48641d193ba0742104c6a72c221aaa103c00f0d820014a7d809f1e664d242948689096507c67ee8eb700e906ce3488b06830b00a49f8814682f71b04002854f0e0a4bac9ac82c71a12044c0228811190105b65be8aaf041a2e9a0b3c207148504c697c8e76825333a46ca90411661049e37f8602823710ac63a87690dae1a52082c21b05c103c60f885b4814f011c1c5407b84b20cbc189407382964a8c0bd875e80d325f492c406585620822023c05d008e1d5c38c867b00ca3cd41c18073014e01a4a9e807b107a01e4abe80c300263d7490a8f6b05363dca034c7570e323cd41c1870301e239ec75980a70eae1c6433d800d1e6a0e0c0a5810500d2395a082cf3507062a3a078c0a70eae1c6433d800d1e6a0e0c381811901e2052c082811b046a09ec09386050c024b3c008812d216e195454788cb00d20ff4722412787f2059c32a856882373cd41c187570e32029c078814b0cf61c0c08d83f924aa0c7c2ad8af51e8a15a208dc14b001a049c08d92cf15ea120c09684ab0caa45e42b4411b8296046499d85810236156c0b0853d1e45049e0a581190ca615fc096933b02c214f4791811b9aba316c2688d6e820b19ec006844d156a3e0a078d0931e69029e79a8383024a4d7c53c4073808e01940538f3507061d5c38c867b0e0601cc2a7935f09ea3f3c32994de80e709c479a838302960d1c03990a9089a3944abe8f5a80e703c479a83830cce00341a3807304e2439c3ce814b0eae1c0c21a8b11189e05b44138aab1ad60cd428b94ca81e33cd41c18667001a0d1c039814b04e203c42b68b1081e3199c79a93f704e2439c3ce83830e0605b41bc87f10fe6218441f88890b860cd442094ca80e701cc52040a784e21d5c38c867b0cce3cd41c18703001a01a452d8a4111ba0d8421d8a9500ce0d1c039ca7d148e16f409440678c2e11ac2a7935f13e63f3c3fd877f14120dba028c2710cda56c2023c0671e6a0e0c3ab871910d60ddc0328f350706052c02380a70232014495180f100ce1d5c38c8051091a124c79a83830e524a8c0538119008e01940a5837700e5014679a8383014e0464023805100ca052c1bb870325ca049c13d856907d6498c72781610046004401281050ab6046c94487011ed618840c28685049a04c415e93dd119504c6720829d1e59049e79a8383014e0ddc032814b008e01442c88757000a049c1f5835306a20ba2093c403074648da053c0471e6a01442c880650706052c1bb875700ce1c64333846f024e))))) (q (q (q (ReplayFast.packedGroup 6 0x46400e805900720ef43868115023e1adc0a2872512523c0c13292451ab22fe467141458072051435b8355209a19a42fe94851afd051635b805900721c3459c8f030e46354ca428c96823f017c620870d009a173408a805f001204648d287090e1e007408f8059111e3dc401c92651e061c8c5c3812da90a2d8a08fc04d00be34946618cdd06c21c24393805f00720ef4a10870f04ca189c44788991006221c40d92211916150ca428d308233017c0338bef0e1a01342e681150232019c60a86b7007219a48d1811f06aa109439187250f7a2f24a428bf08233017c0338be7180e30040ac8425086e17a2004c70d009a173408a805f00ce1abc36085ab00122f9c6038bfd27b63072004c04d0b9a1b042d586af0e1a045402f8119025a1c8c37486eb17fe002421284370f7a2fc2096c05f0e1a01342e681150d5e1b042d58119182a047e2db924482332f945dc8beb0e4616b493441158be61b04084411188e62822033c04d00cb0b64022c70d0211005e0079606802b0074002870512b600543608017096e01948eb8f1d00ce044408c804503d6081c05282fb1a5654045158208808b0444002806523ae256c00a86c11e3a4fc43828017096e153c0a2813d008a061440882c519010446002806523ae256c00a86c11e3a4fc43828017096e153c23988b7022204f40c28811042a05f2088d1d712b60452033c00500ca475c4ad80150d823c749f88705002e12dc2a78067022211cc45b8257005204f408ac7bb1b063b2a088c0150d82019478e91d70e0a005c25b895b000a153c08a81110aed04560a2813d008a0ac40c2411180ce019400a8705002e0074103894c80cf0194382854f1636446c9534065802a01944f981f3003a1c1400b84b7000a0444a9d86170d9e1af401486c12606045403380290e0a055c79b4065800a0054088953b0e0a005c25b854f2b9201943de935f02d23422032c01d00c9044600e811f022201962a780650ae90446382854f000a00543de8017023e57240b481f3096e00749af8111025905a68c6861f0f2104b625b836f0416108c380411f8f7a0d0c0f9815f0e0a005400b84b7028e1b044ad801d000a1b3ca808f3f13e64c0c30b86bd056a0bdc17d8029025a047c3bf816902af31fc0ab8d1c82d30e3411e81f11c9a259c52f8a3b1e7a28e20afc705186a005200bc0150d82005c3a98f1d0c1d005e00a82c7053e1b044ad801d000a153c3828017042e568c05181dd231a358460c87e9281631fc50a874102d2162200bc015058e1b04002815f29f6005c9ac83af0dfa283200bc01502be521412b801d12b614d40a3829f0cd619f48eb838d000a4fc416c8197002e1bf47f28ead2aba07e4209916f0132072a00bc15f03360054a428257000a475c4ad93f10d8253ec2a7870511de172c0bd809f1ac2005a0b4c2c720d64d641d7836d07b205820afc7050a9e0054651918d02be22dc4f692f882bf0054163801d000a153c2ba857315e24edc37e84132ab9005600a81478e9e051a0aecb2d104e2b5a0a3c0051d060074af040a9808e4de200ac015006e00143a98e830152002c382854f231a09fc00a8005006e1d4c74180a9052a002a054c005002a00dc3a98e830036005401b8753000a3a0c8eb8d1f1e3a0074184814705da02a20a3c5cd12b6475c06f8715112e215c006803703fe08ac10d93c9028e283c88489d4828f256c29a800d006e1da436d867d08f900562a78705002a475c0a38d1f290a446c359918d0d0d051e00a91d712b600740a3838d02ba366c311815f082e43fa0afc6c3014a13c471e8443097d057651b801502ba057c4ad801d0a9e1c1429e853523b623444e78b1b027a20448fa844307523a920afc95b003a153c0ae917903c216020aec015028e475c4ad801d0a9e057c20b84bd071a40ec0ae824282bf475c2a786c3014a175c278415da1f233141078d94828f00548eb895b003a1c1445c8535082e21bc0a340a98ea6475c00282e1080a05a405441478d060e2c88040a98e0a22e43a9801d0a9e136c17082d5129a15dc09e81a1158e2bcc06b81e6802b28dc0a381750092256c0df8c7f002a0d0c7f485c4802b051c0ba81bf18fe578c002854f03e600540ae85830bc602a434a415d800a057c0ae802901521a5406c84690b0102a61eb82bf02a100560a380150152256c0e487bd04720074272935f02e2040a11cc147002a05d40df81f3000a3e920e4c14702ea06fc0f98c7f003a153c2c287bd08221142054c14702ea06fc0f9801d039200a42a7935f0ae6469c29b4049800a1d4c82a83d10bb2178c2f0946b1e822be434a823109b500560a38175010e06fc00a801d039202a200ac087002a012479b41c9804a114c79b40a9828e05d404381bf085e31fc05480f500520074006854f0ae6536c20888fc837f00742a780130046009c1b5857519961b2c2054175828e256c002854f0e0a07240df823b0472004c8c6824102ea0d0c6a885c4847308ec11c8087003a153c382842f18fe0a0c2bc88011f2256e43204283810e31fc21787051c8601248cf8d0920e508ee2a7870501164f842b98e431cf108e60df8c8104724d7a0dfc6c3037d08e60a1854f0535072600287531d0606fe00e854f0e0a3f3c4a6857282a3306418e83ae828f00140a387531d0600742a783f2828f256c1c6823d02ce) (ReplayFast.packedGroup 6 0x24cab28d7924ca068a049c05f1af1021660194f51af1020e74186f280a70f440298094810309843b78a0a80ff001c0ec810705161d843c9879524521ed40498345042501f6238800c80cf0ac43d34011834e0694008815080a70f441dd8753083a0b1c3a489c301320ebc0fb8e54805319b48de4021939609d43084009824a0982003c0071236014c0db8007826204440298009111e0be45148007053e25740578986800f26840418111130e450c40291c100a63cf4004888f0e121c3c3fc9327054602c400380b3004246d492c91a08043020c0298111130e002444787090e1e3cf43fc9327054624ca004c1310012099403f80292af6019c01080530e1a01f4042800b088e027c04082570e1e0a7c335826916710216051813080530024132806700fe200c3f6813100a601f4516899112ca2474092811900be00a401c40098fda00240a6801500fd020603f80530e1200544b8400981020e643f6800881030214040884526221fb492b897480cf019c0428081108a4c4403f881d100604c4029800b02ae04b40b840678ac201fc09880a300ce02d203fc07f127a257203fc7d900fe020c08f82f30d72288a08fc7ed02b100260298009023d0086010811100a60f740224021802a00844f480530042051c02f89c48043051c0b4884500a60204042931102ea008402f89fe804304c4010880300a6017c08c4175810a0204422931110061ea4098807f139228b4998898f088e23e20b8c9c9088e28b44c74067826204441ee84b10042019c0528b1b077a3aa434492dc82d31f64088807f144605a44a882f5124905a651187d900fe020c4f1894f010a0204422931112aa200c3d4813100fe28b49988949050e23a20a3c1471445056692b894482af04c4029800b13fe111c08c414da4ae25c20a3c891103a014c35b812d022a0e6460e89de8263014c08883dd006d04460298111135d04b6042807f0d6e4da2033c8030f52020403f8a2d00cd047e92b897e823328b44cc40b5908a200c0408085023228b405a4119900628b44c84111809a288a05ad3111325019e99888f080a704644d7805300ce2572029c0530232068a029c26b069204c451a8053010201fc04182ef0fb61f7c8e087ad262e047c0ff9331015e0de44bc8971024a04449b780b4823f1f7440b91d4815f0d8403f8083069209acab04067946a051c057806713e2020403f9331023e1eac4ba91c12865047e040808500fe047a057c12d00ce014c08c8081010a23d448288ff262221343d78fb680cf055c51a80530232020403f814d130e1d3c0ac80af131a0ed403389ab266204cc7e140af829a05642dc80af146a1d3c4c381570e064c5c3d591c1123a50cc092936f267226420acca350e9e0e644c3814d02ae020403f8ca7076a05643f987ad266235749ba8e83037206ea0acc399123a50cc9ba8d5c829b014c0a688ec80cf129c7418067015d05361b08a350e9e014c0a685d906ce1c641e095ff0d8e22f433388e302a6116432b8a290e160a241bf876d0c9d055e02983912b9104c6029891082231d5450b40b58c0a15e42ba94ad22d2180434d883a80a728d408c812d016a281402983270e9e055c04080850e4604c42d680af20ee05644a2896b022225c20acc0530e9e055c19381310b5a02bc83b872302b225444e286bb231e24920acc74f064e04c42d687230102021498888471096470443c895d287a1aec4904131810202144ac8979139a16c405790771aba4c4442391c1287a24b2088c6bb20f502d6029819f02ae00b45bc83b70e0601f43a7873b04de02bc02c8551022232e2029c15700fa0204041874f026251c402980b5221e50bc0ac8ff70d5231f47e68ec70102020c26e8ff30bd6285a0acc6a1199102d6098815700a602d404080831fe902d6a38874f0e06020403f827d19921a8c35084d503fa535c4e0859d01363b1476c857b0cca27e4768405382621d3c0ab870300a63324350942f09aa55fca6b4053826205a4a38874f0e0602d4059807f010605642d081f70f1e06acab1939f00a618b43808ebf02261a143e6869d1d76070c7808edf0f320a2a0acd10f051e07d41ed41318e9e055c381813102b20214040901482d31d3c3818159838e071439d80af26be0162098c74f0e06021403f80831df620ec6648131221e13543c7915909ae2032098c07f010a020c77d883b236e008c0984157877a1c0c00a80590e9e02bc39d4145a6b20b1c1b683af07b214ea014c0290ae904b603e8392823f4c4442193308233011c51a40678b7216dc47c4009822a00540338c0b023200242db800d0ce60b4a08cc06700be2fbc00a811480531bec2aa85510aa6095c75682d500510456004805f00b204646ae8ed7025a33bc64a8114823300240a2811f001200340a2811900b2017c2e6803900ce19cc1e284350e2a1bb42a19027111e2264357885d1006206c31b8265188234c45f78447077a4884645414580be04b461d9147111e30ec1b88b84825b0514339812c828b0024006412d80b20b4a08cc009009a0464666805f009a330c08fc95306a90466004804d00b2017c660858d1aba32dc35b81158ce6409a019c3bd06ca392c019400980be173401c804d0e1a045408c801d00b2002464a8d5d023e10dc61e8d3724ca49a43918725025a34a208fc1591b19002602685cd0012)) (q (ReplayFast.packedGroup 6 0x1b5423780a30ea60ee45d1808302b614b446981918f3e217a0afc8a502a5056e38685630322199c1688d6520c617f20a9c0d302a21c343a981530d9e185ca91839482a700cc008846f01460544391804d162e318c0ad81a302be054a0d1c04d18c61c340d18b3909c639942fe82771b11056e38687650e2247042718c67125e39920a9c70d01c222d495a88311295034e0a88033002211bc051872301be056c069804d18c62c5c0a981a30e2206dc95a80e082a7034c0268033162e056c63180df002211bc051872303721d4c0dd896307aa0f040268c6301be00cc23780a30e461c34781870f2bea3b34446836128421fdc1bf837d04ca054c14294c70cfe274c06c8af91c7d06ee06b803307a64b044989453009a318c06f846f01461c8c0dd83b91e061abcafa8567062506ee06f81b9982e1c420dbc01d0021068e026870d0ac61c3c44787ed1751034e0ad80d3002228fc78785d1298e231c871832c82b70544008815b0ba2119c2c386510ba214ac1cd85fe82b7013406f875303460ee40db852102b506de0268033162e004423783690145068e0268033162e037c008846f01461c8c734415180661d4c1d983d1034606dc6d990550e8e1b3c0a893a0836f068c1d9870d0ea621240ab804d036e002c10b94e502b506de13d81a3809202764fd870d071500460198753002202741dc81a307a20a043a98f410cf1068e04e81a30ea60ee4741804d00221c34335815a8357143c94a41a7a7fe0fba0d1c0110e1a19ac04e83b900661d4c026808303210686199833e8323002c1328aeb034102e602680330ea62ca46bc8849195a256c0c88d64813b0044006866f0faa0134a10843d024a0ff4a53935f0dc101b620a8d3a802302e404e8db30066068c367806d07660f4482a91c50baa0042036c033009a068c367864901be02e460b809d0ea6069c0d581b700da56ac61241b781be56ac636406d8f7221c4396880b056e174403641ab8e1a56ac26741a785c600cc02695151cce0e820d1c8a5013902e604e88a5077200cc3a9804d0172020e04183a08173013401986cf0c92037c05c8981131656aa05cc393013b36cc2808033009a2c5c0d183c107a20f5457580b9077206ac06f81a71e061b64357898b115a036457c9397013a3eca0d5c6c10405069e3a98745009a00cc5758db301be3c0c4c588ad2bea1c241b08713111a1fdc1be82850cc256ec9cb8694817300cc02681a307a22bac58b8501034a02e416841a38066013458b870d0ea61d1c36781a30ea601340198b170e8e1b3c32481a501be1d2428d8db31e06262c1dc875325a2092434a41a399d6068a0d2c0df1cd1068e06f8715111e1fb4019804d0c921c345d48f030ac61abc7488c168343043c7814195a47a37ec612414987761d4c29240b381662be201fc7530d82507c72a8af30e8d00ce2ec8efd0ea600fc0d080c1029200fc0ca90370342034411580c1121e0eec3608af901320ac401941a1a06e243c63a41958ea63bf401f874907aa05240058265073201349b28193a90e043e6fd806184ba30fa01fcefd007e043c02683990326063c3c28061121e068a030c05901be002c132942118ca2b4c6248f7500c1064e77e803f021e01341cc87530e92423c1e081950326243c1e0804d1dfa2bcc1159545024a4d6c656419581be002c9b2819504ca50847ba8c64821f1d4c45c890f0dee043c2d28749211e2bcc1a9939710ea3e3201fcefd009a0e643a982e30342068c0c7803f17d21b140e080590e920f040cacaf70e5a202c06f95ab2466309201fcefd0342155c08783bb05c6037c01f8ad1087a31d4092822b0136075201fc1a11dfa01342ab85a3095a043c1718af701be0e643a981a50382016463a822b0136340401f8711032a0d2a0d2c1a10aae168c26f803e83471d4c2d2908f0b4e157428a8749097246ec57941a18aae3bf497b4195a002318a0c2c41f0e8905b60b68da10cea0a24618820d15b1060ea1e939123a905f62e8881f114905ee1db819482eb09cc0574171966a2a6c2b88b3c8177076c19083df0f6e02ea0b4c72b17c2056e6b283c91651056613d800a82af1d4c1d9905527420f4477e802d1e8205462f18011834a4b5c008414d958a2b8c59782f1155d001e0038892828f001caa04131800e1e5a096c00702b5047e00381d6823b001c3b04119800e1d6a05dc007017504467268183153102d621b82710d6e047437786f10c724204210407b91ce01ea059d3ff059d02c6023867e815f1ae4acf40959af202bc50380950726016204ac0b1012a35ca058c0a3016219dc02e40b1815e354c051843501620ec443e8c032aca167c58c835f00b902c621a86e70e4e0bfa057ca07014611bc02388770cce02bc62c8b9f0d02163c4138d311b0231fc35f86cf045a0b3416582ba815f011c669895b1ae621dc33380a315022e7c13884c7002a300a051c0a31b0a02bc006402986f21cac3f88861005102be05785fb1afe52643338d79173e182405840af9af235cc0578047016502be0578d810d62152c02c88770cce569c5cf40b390ee199c05a40af815e02ca031c72700c502d65cf827119a64ad400a8d3106ae09ec3b18de9037902ce6bf86090e9e1c643338b9f016309c462c83611f8e0a24a5e87eb0e4e0552057c67b14dd028e049804d1af1025650383928127) (q (ReplayFast.packedGroup 6 0x18434c831927ca19fca7383871cea0e5c10e8af521763c5c84f8323049a453c746804103160fec14e4061876e021c04c809f028a066c0cb853a809b01141de804d022a01840428075006e318c17288b680eb00dc3608061010a243c03a804d022a0004389888f0fda020c04d809d0dae02841328319013212ca050c11500b2064a04ec6c118ba1d3435387e70df60c5c2ed93ac81371b0462e86a105820b143a688db07b607d40f79588810700dc360890f0002169c2d181990df656343528e55032a020c5d440858bb20182041c265024a14a203ac0612b4600da030c045009a045401b805915d601d43338061113e21e498c91c7107e1c246318ea318aa00ec1684061809a04540008cdf009a0454030888f228e319a030c0750cce01140268115006e1b0402c800100c2205444891471ab23a8c62a863f05a1018608a8aeb00b2020c0304075808a013408a8aeb000200dc360805900ea1c5444788991036018466f80838106315412e863f187d020e40187ed077a13f40878265244232b2030c7ed022a35746668c4900c213f4690407580b23c0a030ccdb1ac901360268061077a0e4c035d3f511e50186030806b07320212035c399014619cc6bc406180d608cc01b8f630e4616bc6ed871102160382022c0010089013601b8d3900c201d40058265009901d61cc89c680c300043868037015a0184a72942104ca042c00540618072319a026cdfb0b8e521a01fc5af122500de00080368023004426d40338c8a1c9c1ba40118ea60f4499080110462089c1e8953107661d4c82a87471e8203c2008c849002200cc00a81568067011c0008a9907a200440ff875326424154a2c85c10066052c53f8fe9094a11bc0518059007e2c8c6ae94791a2d00fe2f8885310723c94a188b1280671d4c1e8953107de011c4a34011808e004401f8231000200cc54c403f8ea61b3c3a383ed07d20f4479f816b0c2e36cc2ef89b0806700443a986cf0e8e0fa41e883c11e7e0fbc1cd8001006608ac9c3816303fe00fc1b381b2807f058c0ff956918de36545988cb5025612bc67340338d9e3cfc08d4011808e004405894e500021d4c70a8517003709ec24f401187da4b041fa83ed014e087c118878b1ca900063a988730002034402680610022006c019864901be0eec3a9809b0a4200fc092809c807f00443a9800100c2006c01682e301060fbc019803f0e1a01d4579894680eb000403080110ea6026c00d8083044e00cc016803f0e1a040c28283ed01aa15e4222844b00ea1df423c409b8002018400d8033009a19240504083806600440308001003600b4026864907763bbc04181cf23ea048404d80a180b2069204dc24b1e39020e019801107760184000801b005a3bbc092809b0142050401980610002006c04140a180221f8ca59409d9e063f6c9e2409b8066004403080010036049409e808380b2305c3c1403f877608ac8dd809b1dd9006e0008011077600cc386875300361f3435f916123723bd405f811b0716030c11591bb013602840ea8113260e18941e89055079a078c072817b0b0a1a84367890301da48bc276401b81a2000604180d307a20f4c3608001002200cc06a803f04ae0274a0f822701b2006c98480991a0100fe0ef822b007d027600880830d82000406983d101aa1c34a0f80aa81070004030804d002200cc3a980830166027406383d301aa02e411593cb15e64ffc20c40b981aa0f4c17680d9013202e2063c0df0a3a1d242e0801500b205448d98714813b0274059c011000202cc1e88083018d02ce3a982271cc202cc17040c780221d4c063803323ea00040308ac709dd020e000851d009a018400887530d86507c16b80cd2b9e016405280df00661c54447889710ae020c2fa85ef03fe170405c8748810701646b7863f1ab90006030804d002200cc3a9808301a6037c0a481ff044e08ac96087490b82000400a805902a6283c0a88221139d054e29f85f082a335bc69a8a851b0e203c6ae4149810600443a982ed05c2041657c81038e92146c3a340d380221d4c06982ed05c22be436a874681a7004438682270716004411586c107761d4c1ff8351034e1a5c08180d8810700441e8808304564f2c06987d30235034e04180110456089c1dd80d315e6005447940d380220184041822701be0f449e5804d00661c54447801500b2034c25d8875115a3dc2041c3d10782013400883bb0ea60bb4041810301be1df4631870f111e06bc6564103818a0f3c72a86f50e8a144c16e40d3984a32746498a5d0e12430a063caf5003502e61dd81e929b1020e0088af915e60264081801107761d4c202870d0c960522030c011018e0044068808300c22292041c75307aa498c08240618ea608bc1dd81a111f608143c3401180c20564019801102a2034c05c86bf0be60184171804d162e020c23780a30e46046c95a80c300e214bc0268c630e1a09ec05894e5052e1c44387849d116a223c21281691f3605c2030c08301a6054400886c10be6018438f811b00e208c41a9852f09d1018600582650066004406980b90d8217cc0268b1708de028c391870d18c6539411a942100c1020e06981510066004423780a30e461d4c0a9815f0d9e1b5436b808305c6056c296819082b70134631800b074203841328234810700cc0088151009a054c069815f0dae) (ReplayFast.packedGroup 6 0x229c06a93d30bf250bcacb80e38a16017201bc8a701c6060401b839281c721dc1fb917f001e0e4a06fc17f1079037606a88f70725035606a93ff0725036674d84950019035606a80d90ba220a206cc0d50abe011c1ad40d585920e4a004d23d24820994004406d87320102001c00300d9034e001923481a3000c1e740cf80060c92066c003019d032e00185588193000c3e640c7800638ea05fc00307cd02f6001950e8173000c7a140b380061dda058c003253d02b600193fc8157000ca6e40a780063e4a051c003026d028600185f6813f000c958409d800647c204dc0031e890256001841a8127000c8ce408b80061cea032c0030e01017e8128fc90b26407a01cc54d1b2900de00780bd2419000601b800100724d7c0a0805f14d638d461c4001800200dc00a8c10800300040324041812a01040498d84810302041ce4073886a0032027c0032b9901060008d84805f187c01180130d7a0e7c1df402baa06185ca9140038e0635d4017802b00061bd439b87030e6a0104246867f00ba19943d88df304b209ac1388313182101063818e3129ca00bc0158e011c62000c37a86610f6237cc154805c805f000c39a87371c2201cc13d804104fe1bdc01582b10f4a160c0018e110e6a1cdc039827b008209fc1298e6302fe49fc017804e80e7026c0458073117604940278e11000600ac39b87030e6a37cc7188493091a12447158e231c3a1e8c18d831301de1e2495187a50672378c0b18dd303b2041c0e68e2f12c2027432c82928137022c01587370e061cd4333809f1be6026c5bb87a2813f013c045800309121c0c6f98e1d0c5e367204dcdf91c621bd43818e230cc602ca039c04f0116384400186f7013e1234901800300561cdc38187050e6a4a8c039831b0135027e00187370e0a027c039873500561cdc050831b01161c0c04d40a1813e4a8c001409f809e022c708800300561cdc39787030e6a1bdc0bc817f1b8a371c10882a9175e18bca8f8dca809f000c01587370e6a027c09a804e813f546c001404f9be6022c38187a2805f000c0388e1102f200ac39b872f0e06584c8c4859480170a2c9828dbc80071c0c0c38003009e36bc1508df8800700ac39b87030e6a000c33f94e5053236c4702800b005e37d418982a7168d00be01587370e6a0944055400b85b209ec0158e051bea0b6c6ff40038016000c13d802f1b5201be02e803f988a2a82017c00b0006013c13d805d054e37ca005c04f0016196c6d8805d054e02c46fa40038016000c01587370e061cd40178db10d06027c24a402f809e00bc02e82a7016237ba017c04f001618f4001802b0e6e1cd405186591c5a49440068497007e0c6c6fa84e1005e02840378e288147000c37a87030cbe1a0c24a802b0e6e1cd404fc03f16ed01be93b9266809f00ac700400b80561cdc39a80ad0056002c6d587031bce0aac0c3403f809e4a1a005c03f055a002a01fc02b0e6e1cd402e82a9015a36a2001c0a7000601bc333849908ce027a005c703030d000e053806f0006121401f80b90016031c713400b805638046f987370e6a138426c80a3063636fc00580be818f029c6d7802b1c02000c6f9802f090a388c03781fb0c7a027a05fc7030fa1028e39b87050826028c74c8a6115b6075205cc6670dea0cf432f950a814f029c037409faa1601ba01fc06f0cce1bd4381803e80df027c00187031c6237cc245806f0cfd02861539460813f1c0c3418e3080df11bc31e802b1c6236bc7008e23091e00bc15380e71c3a01bc2038771104a483c22f85071c6619646fc82471fc5000e05080030e065394001809f08ce199c24c40b38c863682001c09f0006122c7184003813e36bc0018498816300ac39b8735015b094412c80ab8ed609ea001c7031c220e2c3818e110cfe18f404f86f72506058c13d817705b200ac39b872f0e061cd41c383dd080613246fc80031c01027ea8e800d014e027c6d840a78e0621ba051c7050826136422a40a1809e00ac39b87050e6a09ec10e827f08aa139c158409f9c3a1204718409d9ba6378c7158df91c32388c6e6837b01d60ca427d8146807f198ca72402b80563bd404e803f06a20d4c3978b9a813b00ac381827b01161e8c6f583eb07f209ec38187a31bba498c0158ef5007e0d0c39b872f25aa4b0499082a50d9e03cc0ab8db51dde32f40a681b11bad00ae015809f0c8e1cd439b839724c21c0c01f86f50dee0cc4aa692dd251e4774a83809d0e8649d2015c09f0c8e1cd439b839705b249843818387007e1cbc70387490e8e4c8430e941912061b3c6ef954d251e383c0ed905923ba36ec02a909f013a00ac194846701c63834ab68494813f1c0c1c3870504f637ac01b87a2813b1c0c08482d90e0a0034341886f1c2a38b46e08db1071e11fc71281631c3e37f420780dc807f1c0c33f870329ca027470a83eb0e5e4b4404e808b013e38541f5803f0e5e041204fc7030f9d027638194e51ce9022e3828036807f1bd437c87370e061c1439a808b011a032406588e5280a4bac3558da71bfe38a436e8ecd1c6e1a2c5138a3313de26745018a210e0e0d8c01f409b8f463712040c1250101021600a8036807f150c01f40838d8217b201bc03700723d7a03ac14b071e08f43728efe809b0dac5314037809a01141db80370d0a06b4000870d05b21b0422382c7053e)))) (q (q (ReplayFast.packedGroup 6 0xb64025814902d21cac09b82c1002a046c34a814102be05f401d810a805704d439094910255006600c800300d600b41db8081044e00ac0cf8041009a5364ac481228057000c035802d0116185c040822723ae0edc0468259010e0184566802b0e6218a4009801f004e027422a8071291a1ab4650859d03ce031423294c52aaa1e6a038c35d00e21972015c2590c2e00ac35586d30da239c404d408780d6021a046c00300d600b4045808123ae016402580870c2e011403089770cce1c8c0ba4061831221bc030408b80d6000c0c9808123ae0164037827b008a012ca72867f1bee0f8200dc38b0035021e9ea802481030e2c001827b00de41f2035c003076e020403580eb021206e40284081818e0062035c0030d7e27f2033c03303250186341853500de09ec846404b80060482020c1c7039a075a012c019076e1d4c045401980060422008c12b03224922001c0610d0a00441e883d700321b0c0528041033e0e9c1d289cf0006191c96e80248083004400c80a70e820edc1e881af014a0f5c030804511a2074c0b7801500b2012c0208d9b027204fca4e80cb0539012e305872111ca1522020c3b7014a074c46886c301da012c8d881170b0500962c584f08033005401280610032067c07240258ba2005401283b700d61e02012c01107a2018434283b7002a00640cf804102d603a40e3808d053a12e4ac39589243a298479c8d9a8033011402c87210d6221e441f8187060e0502008c01920aa1d4c05c801106a20d4ca9786948033011403086b100ce0ad415f82c3004a0bf417b82fb003202042e08015010e063c0cf875d036e056a043c3b700ce009417e80b12a5e0ad415f82fb05860bdc00c8081002a016402280610c161ac407e80871f7d03f60e581d08103019c15a82bf0586009417e82f705f600643a480810e9900661db80b12a5e011403086850032016407e85270e9903f605380fd11a242d40cd892b020a040a07ec0fd0d25009603382c3057e54bc030868502221b0c0528b1b02a606340ac85e1004a1a520c6c0a50d860b0ca9783b711a2392c1d48003157d00964b78f4f09e200942c541598c262c6c1db81af014a0afca978159032e30ac3a64159876e0eb40e9836d0e9a2b7c10c853d256a4eba0a9c6c305860afca9783b7033e0eb4468958706da3d3c34981dc8223019c15f82b52a5e018402283b702221ac43908015114a1d343a380590d2a06c43988099063609949248f0509460562088c067056a011403086c70c161ac400a92d500b23d5a040c04500c21ac43058067056a1b1c1db87510e7a04441d686ff01020102088c751008a0184358860b033e02060a98f5680cf0114030860b0d620edc1d783ab031e067c03389cf01021cc40d240818e921d1c2e086c70b320762033c3b7075e067c0c7804500c2182c03387310d861d243a385c10d8e07a2033c82105220edc1d586fd0dfe0ebc0d3806100ce0e1c947882b0f96492c05590b5031a0442033c68506661d341c395070326539433f88af2a9212a2030c2d9076e06b409a86c1053e0204163806129ca01ec33f93ff0d32014c9308387213e42ec78b8323049a453c74680670f9646ac03883d7037d07760748041038e0a720ecc0150eba056a0b5c19f03b102268438148810f128c0ab405180a2126ca728193008a07ac0bd808680a301140be805d032607ac02840878c122f4c09040178112021c0b5801712cd04660ee81190ef107ae1468bdf008e062a0f4c59902ad079e2848ca082a716b42d88152801b116c00641e3884e00320f0c51f0019077e23a800c83bb10a400640418b4a01020ecc5a70081075e2d48040839f12c402041cd896a01020e5c5dd008107262e48040833f067c02041c78aba0102067c5570081025604a80ce838b1c2c8e741c3806e0c9a0d3c3b7034d001e02b800683831d6441941bfaa5e07e20ddd5a3008106e6367882c836f16c469741b3836605442df8156836706cc02085b302a106ce0db8615036506de0a085bd02a106ce0a685b902a105161b18361028906c62ec8040835f1b0c05841a98a4600320d3c36d035106961da868c83471fb44018008808b01146ce4039808a00e20b6c04502d9006e022801a8223011408841a1808a2a62094c04502510666022845682cf01140b34195808a17120c9c0451b41064602293f8831701147ea4189808a105a0c3c045159106060228b1c82fb01145b0417b808a2a220bbc0451edd05c6022918682d7011448a4169808a28da0afc04519d1056e0228d2682b301146214157808a352a0a9c0451a7905460228b30829b01146ca4149808a32d20a2c045185105060228d6c827b04bc8434137808a354209ac0451b4504ae0228c6e8243011460d40e998ba0102042c551008101160428044817703a405d40678fae45cc03341158d82185c16092a50da60d02089c53501b1043e2e0810bab420102082c13f17ad040e0cd819f081903261dd80c881e7168c02040f18d6e18ea076c1ef1336174a000c001031100f6395803d20821eac3d691c110320de417383e481d71b1405840e5916e0102040c0612af500ee0408265247a1fac3f991c7107e00ea06ec1ed0081035660894c9179d00de3aa80e523de035401b80dd00ba186c02383570a15039696a80e50eaa22943a1860081cb05f401b80dd10ee) (ReplayFast.packedGroup 6 0x6d405d4009a226445403e910a800b037c01d4003812e1a0400180090146001412a825b01c5001600180090d86030c002809b012d00160018009000a1ce400f80230026186407680c1004e28244fa8065002e14c4008401781821ff4008d3d5069d00160028009812e009c0098451000203a408940058006007c01180130c32009c36180051412019406a80150006025c398805301d203b406280c1002653f400b90b701b1001606080c300e9000e04b8009004e000c2bd87730139000e07580d9020203d400180050561000e06c80f500121bfc04b80ed018a0304061801f0026022c000803b0a6a026c05e8017094e13cc05b80030d42004200bc27b0002199c01380230026053c06e857d019e0d3c052858b002e0ff4066805e813709ec00f80230026186406980cb117e098a004c097003e004c06280c10186009c0458001015a026c0748a09159602ac00a81b129fa162c00480d8819b01740ae80cc81db03fc07b809701d20364075c01529f903a606280c3004e007c0098773019602745048094806f1a0404b402f9822029c6a04001806e0002008c011005d018e031800081cb0044a0840838002004404140dd8022556206ac1c30001034e00080110ce10336008842c8197004415d80008193004432340c78b3e000205cc68f000102ce0088c048163004418140ab80225632054c0112b090296a68800081470044a4040a18152000204ed42f0001025e43b8000812700449ca409189aa0002047c0111105023638b800081171d3c000408980223332043c011198502160088aee8103004411f407b8022337a03ac01107b501c60088ce480df0044671406d8cf60002035c011185d019e008835680c300441c24053a2fa0002028c01117b101360088cd680970044639404980322c32023c0191621011600a8bfa8077229c000403989d6028a015c00106c2083492b87ef0fe60f0442b834d221d006600c80590b66009200ccd650032357400080250e465264333817500ba0004a4c86670eaa13dc5fd801b1ad50096000801101b9006e00280cc80330044666820d002200046668c4f00ba1d3c43b818306c209c43338bfb17ee1fbc6b583c107860a0464b40179a1a3ad40ef89848023011c0004009a8ae14d2001c553010a1ce4399825f0b1614540c24001802a00440018001010e00e4024801a800305240a0800102a21c94012940880030524392800100b2000c012872d0fea202c0048001008a052402c8025032224a2000c003008a00443ac81eb028200040a4801720c208bc0e489b5120e01ca00bc0110282000400b81c90075005e0d98011028200040a480250a86005c2e0925f027a068200bc15103d62e0a008c01705b200440d980250316421ca14814902e2000c0d7819502520d0c04786990055005e008818b036600948438016802300640a48725004a000c0a0815f025600b40228097002100b602c85af00d900960be804b008a1ac409a872b0d5e05040bd803900e601340af805102a200940a4836303464b14409812523b607fc112802c80a315c47d482010291013602580450d6204d40a0817b00e605a4395875300a603240a2818b258900b601688c307c9012e02281410256017435881350d5e06ec2f9854300cd00ee067911101c900e601d81a100b2050401c8019025e000c025814924821fcc41f94930375012e00c8137011100e602680390006013c00d403983420504097805900060524392924100961fcc3fa875310ae1cb40b38137007205442b5810e809704bc92087eb245a012c09792410fe620fca49404b8362012c072404d8ea601d2025c4a10e91000e02585e5000606640be872506c625cc16f8044809705a41c9814c8043005402c40038006005e00d8148800700840a48015026a05f40018721002d00860268723029200540be86c1004a012c0d9872d103605440af80210281013603686c1029200941da829f058e01eca72867f00960e1c84f816d207e220c1f8404b8d82024a01ec18f01c9007602e826b01a9005e0d9812b03165242000c01b000a1d640668135008a07ac24d80150002497c2e081c9030e218c41b801d02ad000600d8003002a052c02881eb0eb2126c002838b002e08dc111800108ce049c219835925d6165a000c44d00023dda00bc01b0006001400b81c08037006400d401da38e21ea00dc015031604840a8812b06c2006c0af803b029a05dc01e801c807705a41c9401b825600540a0818b09a2006a00ec015028204cc0d989cb28521c8c39080cf036203940798135031e073c998809102ad006e0d89054802b00ec00d886f007601142a7801526a20484034812a80374d7c2a7801b0d9204ec0a18467003a199c47289a7016500762a7801b1d86007401d806f021201140d984671b66026c56591550269006e01d801d256a06040c980450cfe5394304803b008a01bc13d801b0c6a37dc8eb886103661ee201dd35f009613d401d80470a9e3f3c1c280790e3a02ac340865b002a0d5c0ce404b8286153c01d8047114e005443b80d302e605fc1ab86810b0a196c071404196862ccc5fb8b44807700ec2a780410e361c640b985190b0901063de801d04f6011c1ab854f0082571c38e80a109220672020c01d007609ec02383570a9e1c5c0b9817f25060284299403b808e13d413387bc805b)) (q (ReplayFast.packedGroup 5 0x18243368271000e00cc2a28547051209c4336870b06c2182421c856521b23a4c87387eb00aa1f0c3fc8869055e0714918838102620bac36680e70f2a079412785070fc9004e00a804716362fea008c06d012d003e00a8046801b021c35b807a801300240264007a1ca495a001c0150076001c04b806d105e0044001844d01b2196c74a90a7001a017415090d4801b00ec04b806d105e000c226800d000e44ac00880d90cb6429c195912309fe18f41a1806722e20394064899b217a0b6408a824d22b6447c8e4868b1cd9001e04b806d0026000e000803b000e000c00a8011012e01b4417808f016202a4036800f01b2195c048400fa55253f400740038076025c0468001009e00ec04b827b0162023c036882f01720204001800fa42a038a003c03b0022025c0468007017a08a403040078076018401d8097011a001c01c801500da120ca7e80a70e961094033882f0cce0864112836f013e003c06986db0196024406b89c10712305c00e8ef10a160102003c03b012e02340088015014e01b4003882f01b2196c03380e2802742a46a084311ac9004604b806d22f6004432b809c802300ec04b806d22f61eca006c06d0cae06ac06c400b8dce018a004c1a9010d001e4df827a800b00542264003800603ec076800920a6000c07d8015000e00140048f8b002200c4009807902c6030c06080ed001a0e4406d8245001606d488a80771f8a3bac86282530126422480b810d061d004600180fb001203bc79040098182000c0068009000e009c009801f1412025c0628773012a0272006c02302c205e401d4005800a000a004c0090006004c07780f901b60914006800500f200440b1807d1f823c7c7c38057006a13340838dbd023224da008cfbd1e36446486a84fb1f0600c40da816500fd00360018027002a010a004c015000603b4013905100fa010c8254007812e005400180ef01f203b406d80c10186009c00980750076001406587732b2e01e40b181790012001c00680111e563b047e080171f61004602b8053212e3dac77b80112155014e0ed832906f6014c78f8f87110207840a3405389f604b2006d051206a3d447d0902b09f60c840f2810706f6047a003c003002601e40b180ef01f603b406d82451f16014c7cf90291dd2413c4278107065200c408e800d000d014e00180ef01f63c84005c00301f63e2c009807902c600c40da81db000603e407d8245001613042278fc504f2041c003879503c61ed41ef90d28017002c7e24009800600ec009809700f205e401380c301961dcc00280c100ea005407780fb01da002422784c11e323dec822800b1f75005e02d801189f6) (q (ReplayFast.packedGroup 4 0x8427b8271015e003404180448027022c017400f802a00b2006c0151ad50026004800318ce0054594804928661fcc3d6813309a200946c4803d1f2d002604b8667006e0174007807306e62b5c03488271586020c596400380f6000c02e8009012e005404582710112199c036807306e6021405f804b2bfa2c2c03880d101650026003806e8007001c001809700da01ba001c015011601ec044800700e6002404b800d00de021c333805d000616ec138835f016a2c2c0788085024a012c432806b076e1fd430285cf24b2075429c809900a1002600a844d00f6022403980090a6a448a003c00700f6000400b80071652001c02e801318ce005406380970cce0164144801b115a3664390860d02aa227a00dc08b0035006600a8d64802f005404580970cce06b400c813300ba004c0038c670e160a24a1983e30fe20f041e1886d01221b1c6388d99050232b2009c05d000e025c3338013002e0a243bd807a802f001c63340139822001e00a80070112003c02e8017018e09ec0338c4f04da004a00bc00700ba0054138866d000201646b182b8800f005400b813300ba19b40038609005a09c40318ad72b4e05d466e80c71789005e02e8271000e182405a801706f2018c62087f30fea20fc39695f51e4a06ea00bc2710051001e050816300ba) (ReplayFast.packedGroup 3 0x50022001c0018d970002008404b866700ba09c40068d8d18d606f401592491a8a2cac0638c2c800b00dc04b805d0cce002c004800f002a001400b80132b4d005e04b805d0cce569c367809101061abc070950301aa0cdc0654005802a002c00780370012000c00280170106179c13d806720e9004e00988ac802f319c6cc92491156004e0638c16800b0004005805d001209ac01f80c7000a14d46c48013086206a48914015806e0174001800d002a020c2f380671c0500563908d98801b1b9c1388062801700dc00c80970cce0174138800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32103 : (runProg 6 (evenMask 217) (s32103,get4 s32103 0) p32103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h44 h56 h64 h84 h90 h91 h107 h108 h110 h114 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32103 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R Z7355 u28 28),(R u1 Z5 1)⟩,⟨Z761,(R Z4628 u114 114),Z761,Z761⟩,⟨Z1655,Z5288,Z1655,Z1655⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z6518 u44 44) u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3825,Z7532,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z4880 u56 56) u120 120),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1834,Z5530,Z1834,Z1834⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R Z6835 u44 44) u108 108),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z370 71),Z4084,(R Z7761 u28 28),(R u71 Z370 71)⟩,⟨Z1108,(R Z5006 u114 114),Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z5680,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6981,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z589,(R (R Z4348 u91 91) u114 114),Z589,Z589⟩,⟨(R Z1365 u28 28),(R Z5134 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R Z5832 u56 56) u120 120),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3378,Z7147,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z7406,(R u65 Z30 65)⟩,⟨Z791,(R Z4680 u114 114),Z791,Z791⟩,⟨(R u65 Z1704 65),(R Z5421 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2556 u114 114),Z6634,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨Z291,Z3874,(R Z7595 u28 28),Z291⟩,⟨Z976,(R Z4910 u84 84),Z976,Z976⟩,⟨Z1873,(R (R Z5563 u56 56) u120 120),Z1873,Z1873⟩,⟨Z2761,(R (R Z6874 u44 44) u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z431 65),(R Z4147 u84 84),Z7806,(R u65 Z431 65)⟩,⟨(R u7 Z1137 7),(R (R Z5039 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2032,(R Z5711 u114 114),Z2032,Z2032⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7027 u44 44) u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z644,(R (R Z4411 u56 56) u120 120),Z644,Z644⟩,⟨Z1481,(R (R Z5172 u84 84) u114 114),Z1481,Z1481⟩,⟨Z2336,(R (R Z5866 u56 56) u120 120),Z2336,Z2336⟩,⟨Z3441,(R (R Z7198 u44 44) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,Z7454,(R u65 Z64 65)⟩,⟨Z809,(R (R Z4748 u56 56) u120 120),Z809,Z809⟩,⟨Z1740,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1740,Z1740⟩,⟨Z2620,Z6732,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z320 71),(R Z3992 u91 91),Z7667,(R u71 Z320 71)⟩,⟨Z1053,Z4933,Z1053,Z1053⟩,⟨Z1924,Z5601,Z1924,Z1924⟩,⟨(R u126 Z2807 126),(R (R Z6913 u44 44) u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z479,(R Z4182 u84 84),Z479,Z479⟩,⟨Z1177,(R Z5066 u84 84),Z1177,Z1177⟩,⟨Z2083,(R (R (R Z5740 u56 56) u114 114) u120 120),Z2083,Z2083⟩,⟨(R u127 Z3247 127),Z7069,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z680,(R (R Z4504 u56 56) u120 120),Z680,Z680⟩,⟨Z1553,(R (R Z5216 u91 91) u114 114),Z1553,Z1553⟩,⟨Z2401,Z6094,Z2401,Z2401⟩,⟨Z3505,(R (R Z7274 u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,Z7499,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z856 65),Z4824,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1793 107),(R Z5492 u91 91),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2661 u123 123),(R (R Z6775 u44 44) u108 108),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4050 u84 84),(R Z7736 u28 28),(R u7 Z337 7)⟩,⟨Z1082,(R (R Z4976 u56 56) u120 120),Z1082,Z1082⟩,⟨Z1957,(R Z5641 u114 114),Z1957,Z1957⟩,⟨(R u57 Z2939 57),(R Z6936 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4246,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5103 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2136,(R Z5774 u114 114),Z2136,Z2136⟩,⟨Z3322,(R Z7097 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z719 7),Z4560,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5255 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6322,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3534,(R (R Z7316 u44 44) u108 108),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,(R (R Z7366 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z771,Z4642,Z771,Z771⟩,⟨(R u1 Z1666 1),Z5294,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R Z6538 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3837,(R (R Z7557 u44 44) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z926,Z4887,Z926,Z926⟩,⟨Z1848,Z5538,Z1848,Z1848⟩,⟨Z2729,(R Z6843 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R u1 Z392 1),Z4096,Z7769,(R u1 Z392 1)⟩,⟨Z1115,Z5013,Z1115,Z1115⟩,⟨(R u71 Z2007 71),Z5685,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),Z6990,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z596 u108 108),(R (R (R Z4360 u56 56) u91 91) u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5141 u84 84),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R (R u107 Z2241 107) u123 123),(R (R (R Z5840 u56 56) u114 114) u120 120),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3386,Z7158,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,Z7418,(R u65 Z34 65)⟩,⟨Z797,(R (R Z4699 u56 56) u120 120),Z797,Z797⟩,⟨Z1714,(R Z5429 u91 91),Z1714,Z1714⟩,⟨Z2570,Z6666,Z2570,Z2570⟩⟩,⟨⟨Z295,Z3878,Z7613,Z295⟩,⟨Z983,(R (R Z4915 u84 84) u114 114),Z983,Z983⟩,⟨Z1899,Z5570,Z1899,Z1899⟩,⟨(R Z2769 u125 125),Z6887,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4160 u84 84),(R (R Z7813 u44 44) u108 108),(R u26 Z450 26)⟩,⟨(R u7 Z1146 7),(R (R (R Z5044 u56 56) u114 114) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2058,Z5725,Z2058,Z2058⟩,⟨(R u62 Z3182 62),(R Z7043 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z650,Z4422,Z650,Z650⟩,⟨Z1490,(R (R Z5178 u84 84) u114 114),Z1490,Z1490⟩,⟨(R (R Z2346 u110 110) u125 125),Z5974,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3452,Z7220,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,Z7463,(R u65 Z68 65)⟩,⟨(R u1 Z817 1),(R (R Z4762 u84 84) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,(R (R Z5467 u91 91) u114 114),Z1753,Z1753⟩,⟨Z2634,Z6736,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z325 71),Z4002,(R Z7692 u28 28),(R u71 Z325 71)⟩,⟨Z1060,(R Z4953 u91 91),Z1060,Z1060⟩,⟨Z1931,Z5610,Z1931,Z1931⟩,⟨(R Z2848 u56 56),Z6921,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z488,Z4199,Z488,Z488⟩,⟨Z1193,(R Z5071 u84 84),Z1193,Z1193⟩,⟨(R u57 Z2100 57),Z5748,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z7073,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z689,Z4523,Z689,Z689⟩,⟨Z1559,Z5225,Z1559,Z1559⟩,⟨(R u107 Z2428 107),(R Z6131 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3515,Z7293,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z161,Z3786,(R (R Z7508 u44 44) u108 108),Z161⟩,⟨(R u26 Z873 26),Z4841,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u107 Z1802 107),(R (R Z5497 u91 91) u114 114),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2668,Z6795,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z342 7),Z4055,(R Z7742 u28 28),(R u7 Z342 7)⟩,⟨Z1089,Z4984,Z1089,Z1089⟩,⟨Z1966,(R (R Z5650 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u57 Z2943 57),Z6941,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z551,(R Z4320 u91 91),Z551,Z551⟩,⟨(R u57 Z1248 57),(R Z5108 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2157 u44 44) u58 58),(R (R Z5780 u56 56) u120 120),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨Z3333,Z7102,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z725 7),(R Z4567 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1635,(R Z5262 u114 114),Z1635,Z1635⟩,⟨Z2458,Z6359,Z2458,Z2458⟩,⟨Z3550,(R (R Z7328 u44 44) u108 108),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z7378,(R u65 Z21 65)⟩,⟨Z778,Z4659,Z778,Z778⟩,⟨(R u65 Z1689 65),(R (R (R Z5300 u56 56) u114 114) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2522 57),(R (R (R Z6554 u28 28) u44 44) u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z267,Z3860,(R (R Z7562 u44 44) u108 108),Z267⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4892 u114 114),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1860,Z5544,Z1860,Z1860⟩,⟨Z2743,Z6856,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4111 u56 56) u120 120),Z7777,(R u65 Z415 65)⟩,⟨Z1123,(R (R Z5018 u56 56) u120 120),Z1123,Z1123⟩,⟨(R u71 Z2016 71),(R Z5693 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6995 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z609,Z4383,Z609,Z609⟩,⟨Z1447,(R Z5149 u84 84),Z1447,Z1447⟩,⟨Z2304,(R (R Z5847 u56 56) u120 120),Z2304,Z2304⟩,⟨Z3422,Z7173,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,(R Z7434 u28 28),(R u1 Z40 1)⟩,⟨Z801,Z4714,Z801,Z801⟩,⟨Z1723,(R Z5441 u91 91),Z1723,Z1723⟩,⟨Z2579,(R (R Z6694 u44 44) u108 108),Z2579,Z2579⟩⟩,⟨⟨(R u7 Z302 7),(R Z3903 u84 84),(R (R Z7628 u44 44) u108 108),(R u7 Z302 7)⟩,⟨(R Z994 u28 28),(R Z4922 u91 91),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1905,(R (R Z5578 u56 56) u120 120),Z1905,Z1905⟩,⟨(R u62 Z2777 62),Z6892,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u26 Z457 26),(R (R Z4166 u84 84) u114 114),(R (R Z7819 u44 44) u108 108),(R u26 Z457 26)⟩,⟨(R u71 Z1163 71),(R (R Z5054 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2071,(R (R Z5729 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u126 Z3201 126),Z7056,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z654,Z4464,Z654,Z654⟩,⟨(R Z1498 u125 125),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2356 62),Z6022,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3469,(R (R Z7244 u44 44) u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z87,Z3756,(R (R Z7470 u44 44) u108 108),Z87⟩,⟨(R u65 Z840 65),Z4776,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1761 u114 114),(R Z5471 u91 91),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2640,Z6740,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z329 71),Z4018,Z7705,(R u71 Z329 71)⟩,⟨Z1072,(R Z4959 u91 91),Z1072,Z1072⟩,⟨Z1943,Z5625,Z1943,Z1943⟩,⟨Z2863,Z6925,Z2863,Z2863⟩⟩,⟨⟨(R Z492 u90 90),Z4215,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1210,(R (R Z5092 u84 84) u91 91),Z1210,Z1210⟩,⟨(R u121 Z2115 121),Z5764,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7078 u44 44) u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R Z702 u110 110),(R Z4529 u114 114),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u127 Z1583 127),Z5237,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6206,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3522,Z7298,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z185,Z3801,Z7513,Z185⟩,⟨(R u26 Z879 26),Z4847,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1819,Z5511,Z1819,Z1819⟩,⟨Z2675,Z6804,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z362 71),Z4067,(R Z7749 u28 28),(R u71 Z362 71)⟩,⟨(R Z1098 u30 30),Z4989,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1974 u110 110),(R (R Z5660 u56 56) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2947 57),(R (R Z6955 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z574,(R Z4331 u91 91),Z574,Z574⟩,⟨(R u26 Z1296 26),(R Z5113 u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R Z2162 u44 44) u58 58),Z5819,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨Z3351,(R (R Z7114 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4579 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1642,Z5269,Z1642,Z1642⟩,⟨(R (R Z2477 u44 44) u64 64),Z6379,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3568,Z7337,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,Z7399,(R u65 Z26 65)⟩,⟨Z785,(R (R Z4664 u56 56) u120 120),Z785,Z785⟩,⟨(R u65 Z1698 65),Z5308,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R (R Z6586 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z287,Z3864,Z7586,Z287⟩,⟨(R Z969 u91 91),(R (R Z4901 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1868 u108 108),Z5549,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2751,Z6864,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4130 u84 84) u91 91),(R (R Z7799 u44 44) u108 108),(R u65 Z424 65)⟩,⟨Z1127,(R (R Z5033 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u71 Z2022 71),(R (R Z5702 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3118 u108 108) u123 123),(R (R Z7005 u44 44) u108 108),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨Z629,(R Z4399 u114 114),Z629,Z629⟩,⟨(R Z1469 u30 30),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2319,(R (R (R Z5857 u56 56) u114 114) u120 120),Z2319,Z2319⟩,⟨Z3428,(R (R Z7184 u44 44) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R Z7446 u28 28),(R u1 Z44 1)⟩,⟨Z805,(R Z4736 u91 91),Z805,Z805⟩,⟨Z1732,(R Z5452 u91 91),Z1732,Z1732⟩,⟨(R Z2585 u58 58),Z6713,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z3974,(R (R (R Z7648 u28 28) u44 44) u108 108),(R u7 Z316 7)⟩,⟨Z1044,Z4927,Z1044,Z1044⟩,⟨Z1920,(R (R Z5595 u56 56) u120 120),Z1920,Z1920⟩,⟨(R u62 Z2790 62),Z6896,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z467,(R Z4176 u84 84),(R (R Z7837 u44 44) u108 108),Z467⟩,⟨(R u71 Z1171 71),(R Z5061 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u120 120),Z5734,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3208 126),Z7061,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z676 u30 30),Z4500,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u126 Z1541 126),(R Z5211 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2364 62),Z6055,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3477,(R Z7254 u28 28),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R Z7491 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z849 65),(R (R Z4807 u91 91) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1765,Z1765⟩,⟨Z2646,(R Z6754 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z333 71),Z4030,Z7713,(R u71 Z333 71)⟩,⟨Z1076,(R Z4964 u91 91),Z1076,Z1076⟩,⟨Z1951,Z5636,Z1951,Z1951⟩,⟨(R u127 Z2868 127),Z6931,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z515 u43 43),Z4227,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5098 u84 84) u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5769,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3306 126),Z7086,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4543 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1595 127),(R (R Z5244 u56 56) u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6266,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3528,(R (R Z7303 u44 44) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3816,(R Z7524 u28 28),(R Z191 u84 84)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4862 u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1825,Z5525,Z1825,Z1825⟩,⟨Z2686,(R (R Z6814 u44 44) u108 108),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z366 71),Z4079,(R Z7754 u28 28),(R u71 Z366 71)⟩,⟨Z1104,Z5000,Z1104,Z1104⟩,⟨(R u7 Z1981 7),(R Z5666 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),(R Z6972 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z580,(R Z4343 u91 91),Z580,Z580⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5122 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2188 u108 108) u110 110),(R (R (R Z5825 u56 56) u114 114) u120 120),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3372,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z748 71),Z4623,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,Z5273,Z1649,Z1649⟩,⟨Z2489,(R (R Z6434 u44 44) u108 108),Z2489,Z2489⟩,⟨Z3574,Z7341,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R (R (R Z7358 u28 28) u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z762,Z4636,Z762,Z762⟩,⟨Z1656,(R (R Z5289 u56 56) u120 120),Z1656,Z1656⟩,⟨(R Z2504 u110 110),(R (R Z6519 u44 44) u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,(R (R Z7535 u44 44) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4881,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1837,Z5534,Z1837,Z1837⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6837,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z386,Z4090,(R (R (R Z7764 u28 28) u44 44) u108 108),Z386⟩,⟨Z1112,Z5007,Z1112,Z1112⟩,⟨(R u7 Z1992 7),(R Z5681 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6982 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z593,(R Z4356 u91 91),Z593,Z593⟩,⟨Z1439,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1439,Z1439⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z5833,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3382,(R (R Z7148 u44 44) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R (R Z7407 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z794,(R (R (R Z4683 u56 56) u114 114) u120 120),Z794,Z794⟩,⟨Z1706,(R Z5424 u91 91),Z1706,Z1706⟩,⟨Z2564,(R (R Z6638 u44 44) u108 108),Z2564,Z2564⟩⟩,⟨⟨Z292,Z3875,(R Z7596 u28 28),Z292⟩,⟨Z977,(R Z4911 u84 84),Z977,Z977⟩,⟨Z1879,Z5564,Z1879,Z1879⟩,⟨Z2764,Z6876,Z2764,Z2764⟩⟩,⟨⟨Z436,(R Z4150 u84 84),(R (R Z7808 u44 44) u108 108),Z436⟩,⟨(R u7 Z1141 7),Z5040,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2041,Z5713,Z2041,Z2041⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7031 u44 44) u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z646,(R (R Z4412 u56 56) u120 120),Z646,Z646⟩,⟨Z1484,(R Z5174 u84 84),Z1484,Z1484⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5869 u56 56) u120 120),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3445,Z7203,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,Z7456,(R u65 Z65 65)⟩,⟨Z810,Z4749,Z810,Z810⟩,⟨Z1743,(R Z5462 u91 91),Z1743,Z1743⟩,⟨Z2623,Z6733,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z321 71),Z3994,Z7668,(R u71 Z321 71)⟩,⟨Z1054,(R (R Z4934 u56 56) u120 120),Z1054,Z1054⟩,⟨Z1925,(R (R Z5605 u56 56) u120 120),Z1925,Z1925⟩,⟨(R u126 Z2818 126),Z6918,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z481,(R Z4184 u84 84),Z481,Z481⟩,⟨Z1182,(R (R Z5067 u84 84) u114 114),Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R Z5741 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3257 127),Z7070,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z681,Z4508,Z681,Z681⟩,⟨Z1554,(R Z5218 u91 91),Z1554,Z1554⟩,⟨Z2403,Z6106,Z2403,Z2403⟩,⟨Z3509,Z7275,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3782,Z7503,(R u71 (R u65 Z127 65) 71)⟩,⟨Z859,Z4828,Z859,Z859⟩,⟨(R u107 Z1796 107),(R (R Z5494 u91 91) u114 114),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2663 u123 123),(R Z6783 u28 28),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4051 u84 84),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u7 Z338 7)⟩,⟨Z1083,Z4977,Z1083,Z1083⟩,⟨Z1960,(R (R Z5644 u56 56) u120 120),Z1960,Z1960⟩,⟨(R u57 Z2940 57),Z6937,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z546,Z4248,Z546,Z546⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5104 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2141,(R Z5775 u114 114),Z2141,Z2141⟩,⟨Z3323,Z7098,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z720 7),Z4563,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5258,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R (R Z6334 u44 44) u108 108),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3545,Z7320,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,Z7370,(R u1 Z18 1)⟩,⟨Z773,Z4644,Z773,Z773⟩,⟨(R u1 Z1668 1),(R (R Z5295 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2512 57),(R Z6542 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3854,Z7558,(R u71 (R u65 Z232 65) 71)⟩,⟨Z928,(R Z4889 u114 114),Z928,Z928⟩,⟨Z1850,(R (R Z5539 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2735,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z396 1),(R Z4100 u114 114),(R (R Z7772 u44 44) u108 108),(R u1 Z396 1)⟩,⟨Z1118,Z5014,Z1118,Z1118⟩,⟨(R u71 Z2010 71),(R Z5687 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),(R Z6992 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4364 u91 91),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5142 u84 84) u114 114),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2295,(R Z5841 u114 114),Z2295,Z2295⟩,⟨Z3388,(R (R Z7163 u44 44) u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R (R Z7419 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z798,(R (R Z4700 u56 56) u120 120),Z798,Z798⟩,⟨Z1717,(R Z5432 u91 91),Z1717,Z1717⟩,⟨Z2572,(R (R Z6674 u44 44) u108 108),Z2572,Z2572⟩⟩,⟨⟨Z296,Z3879,(R (R Z7614 u44 44) u108 108),Z296⟩,⟨Z986,(R Z4917 u84 84),Z986,Z986⟩,⟨Z1900,(R Z5573 u114 114),Z1900,Z1900⟩,⟨(R Z2770 u125 125),Z6888,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4162 u84 84),(R (R Z7814 u44 44) u108 108),(R u26 Z452 26)⟩,⟨(R u7 Z1148 7),(R (R Z5048 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2061,(R Z5726 u114 114),Z2061,Z2061⟩,⟨(R u62 Z3191 62),(R (R Z7049 u44 44) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z651,Z4431,Z651,Z651⟩,⟨(R Z1495 u125 125),(R (R Z5179 u84 84) u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2347 u125 125),Z5986,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3454,(R (R Z7223 u44 44) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R (R Z7464 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u1 Z821 1),(R Z4764 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1756,(R Z5468 u91 91),Z1756,Z1756⟩,⟨Z2635,Z6737,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z326 71),Z4006,(R (R (R Z7693 u28 28) u44 44) u108 108),(R u71 Z326 71)⟩,⟨Z1062,(R Z4954 u91 91),Z1062,Z1062⟩,⟨Z1936,(R Z5611 u114 114),Z1936,Z1936⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6922 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R Z489 u90 90),Z4200,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1203,(R (R Z5088 u84 84) u91 91),Z1203,Z1203⟩,⟨(R u57 Z2102 57),(R (R Z5750 u56 56) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7074,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z692,Z4524,Z692,Z692⟩,⟨Z1574,Z5228,Z1574,Z1574⟩,⟨Z2429,Z6138,Z2429,Z2429⟩,⟨Z3517,Z7294,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z162,Z3787,Z7509,Z162⟩,⟨(R u26 Z875 26),(R Z4843 u114 114),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u107 Z1805 107),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2669,(R Z6796 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z343 7),Z4056,(R Z7743 u28 28),(R u7 Z343 7)⟩,⟨Z1092,(R Z4985 u114 114),Z1092,Z1092⟩,⟨Z1969,Z5653,Z1969,Z1969⟩,⟨(R u57 Z2944 57),(R (R Z6942 u44 44) u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z557,(R Z4327 u91 91),Z557,Z557⟩,⟨(R u121 Z1279 121),(R (R Z5109 u84 84) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2159 u44 44) u58 58),(R (R Z5783 u56 56) u120 120),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3337,(R (R Z7103 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z733 71),Z4570,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1637,Z5263,Z1637,Z1637⟩,⟨Z2463,(R Z6362 u28 28),Z2463,Z2463⟩,⟨Z3563,Z7332,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R (R Z7379 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z779,Z4660,Z779,Z779⟩,⟨(R u65 Z1692 65),(R Z5301 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2524 57),(R (R (R Z6555 u28 28) u44 44) u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z268,Z3861,(R Z7578 u28 28),Z268⟩,⟨(R Z966 u84 84),(R (R Z4895 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1863,(R Z5545 u114 114),Z1863,Z1863⟩,⟨Z2744,Z6858,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4112 u56 56) u120 120),(R (R Z7778 u44 44) u108 108),(R u65 Z418 65)⟩,⟨Z1124,Z5019,Z1124,Z1124⟩,⟨(R u71 Z2018 71),(R (R (R Z5695 u56 56) u114 114) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6996 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z620,Z4391,Z620,Z620⟩,⟨Z1459,(R Z5150 u84 84),Z1459,Z1459⟩,⟨Z2310,Z5848,Z2310,Z2310⟩,⟨Z3424,Z7176,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,Z7437,(R u1 Z41 1)⟩,⟨Z802,Z4716,Z802,Z802⟩,⟨Z1724,(R Z5446 u91 91),Z1724,Z1724⟩,⟨(R Z2581 u58 58),(R (R Z6698 u44 44) u108 108),(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u7 Z309 7),(R Z3915 u91 91),Z7636,(R u7 Z309 7)⟩,⟨(R Z996 u28 28),Z4923,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1911,(R (R Z5581 u56 56) u120 120),Z1911,Z1911⟩,⟨(R u62 Z2780 62),Z6893,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4167 u84 84) u114 114),(R (R Z7823 u44 44) u108 108),(R u26 Z459 26)⟩,⟨(R u71 Z1165 71),(R (R Z5058 u84 84) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2074,Z5730,Z2074,Z2074⟩,⟨(R u126 Z3203 126),(R Z7058 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z657,Z4484,Z657,Z657⟩,⟨(R u126 Z1530 126),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2358 62),Z6038,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3470,(R Z7250 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z88,Z3759,(R (R Z7479 u44 44) u108 108),Z88⟩,⟨(R u65 Z843 65),(R Z4778 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u114 114),(R Z5481 u91 91),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2642,Z6741,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z330 71),Z4020,Z7707,(R u71 Z330 71)⟩,⟨Z1073,(R (R Z4960 u91 91) u114 114),Z1073,Z1073⟩,⟨Z1945,(R (R Z5629 u56 56) u120 120),Z1945,Z1945⟩,⟨Z2864,Z6926,Z2864,Z2864⟩⟩,⟨⟨Z493,Z4222,Z493,Z493⟩,⟨Z1222,(R (R Z5095 u84 84) u91 91),Z1222,Z1222⟩,⟨(R u121 Z2117 121),(R (R Z5765 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7082,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R Z703 u110 110),(R Z4531 u114 114),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u127 Z1588 127),Z5239,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2435 127),(R (R Z6218 u44 44) u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3524,Z7299,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3803,Z7515,(R Z188 u84 84)⟩,⟨(R u26 Z882 26),(R (R Z4856 u56 56) u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1821,(R (R Z5518 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2680,Z6807,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z363 71),Z4068,(R (R (R Z7750 u28 28) u44 44) u108 108),(R u71 Z363 71)⟩,⟨(R Z1101 u30 30),Z4995,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1975 u110 110),Z5661,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6957,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z575,(R Z4332 u91 91),Z575,Z575⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5116 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z5820 u56 56) u120 120),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3352,(R (R Z7124 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4580 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1643,Z5270,Z1643,Z1643⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z6386 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3569,Z7338,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,(R Z7401 u28 28),(R u65 Z27 65)⟩,⟨Z787,(R Z4674 u114 114),Z787,Z787⟩,⟨(R u65 Z1700 65),(R (R Z5310 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z6602,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z288,Z3866,(R Z7590 u28 28),Z288⟩,⟨Z971,(R Z4904 u84 84),Z971,Z971⟩,⟨(R Z1869 u108 108),Z5559,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2755,(R (R Z6865 u44 44) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4131 u84 84) u91 91),Z7800,(R u65 Z427 65)⟩,⟨Z1128,Z5034,Z1128,Z1128⟩,⟨(R u71 Z2023 71),(R (R Z5705 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3120 u108 108) u123 123),(R (R Z7012 u44 44) u108 108),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z631,Z4406,Z631,Z631⟩,⟨(R Z1470 u30 30),(R Z5165 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2320,(R Z5858 u114 114),Z2320,Z2320⟩,⟨Z3430,(R Z7192 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R Z7448 u28 28),(R u1 Z45 1)⟩,⟨Z806,Z4738,Z806,Z806⟩,⟨Z1734,(R Z5454 u91 91),Z1734,Z1734⟩,⟨(R Z2586 u58 58),Z6715,(R Z2586 u58 58),(R Z2586 u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z3976,(R Z7650 u28 28),(R u7 Z317 7)⟩,⟨Z1046,Z4929,Z1046,Z1046⟩,⟨Z1921,Z5596,Z1921,Z1921⟩,⟨(R u62 Z2792 62),(R (R Z6897 u44 44) u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z470,(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R Z7843 u44 44) u108 108),Z470⟩,⟨(R u71 Z1172 71),(R Z5062 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2080 u120 120),(R (R Z5735 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7063,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4501 u56 56) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u126 Z1542 126),(R Z5212 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2365 62),(R Z6062 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3491,(R (R Z7261 u44 44) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3775,Z7492,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z851 65),(R (R (R Z4810 u56 56) u91 91) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1766,(R (R Z5488 u91 91) u114 114),Z1766,Z1766⟩,⟨Z2649,(R (R Z6760 u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨Z334,(R (R Z4038 u56 56) u120 120),(R (R Z7714 u44 44) u108 108),Z334⟩,⟨Z1077,Z4966,Z1077,Z1077⟩,⟨Z1953,(R Z5638 u114 114),Z1953,Z1953⟩,⟨(R u127 Z2869 127),Z6932,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z518 u43 43),Z4228,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5770,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3317,Z7087,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4544 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1600 u91 91),Z5248,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u107 Z2440 107),Z6286,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3530,Z7308,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z3820,(R Z7526 u28 28),(R Z192 u84 84)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4863,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1828,(R Z5526 u114 114),Z1828,Z1828⟩,⟨Z2700,Z6816,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z367 71),Z4080,(R (R (R Z7755 u28 28) u44 44) u108 108),(R u71 Z367 71)⟩,⟨Z1105,Z5002,Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z5667,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),Z6976,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z583,(R Z4344 u91 91),Z583,Z583⟩,⟨Z1358,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1358,Z1358⟩,⟨(R u107 Z2226 107),(R Z5826 u114 114),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3373,(R (R Z7141 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z749 71),Z4624,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1650,(R (R Z5274 u56 56) u120 120),Z1650,Z1650⟩,⟨Z2500,(R (R Z6435 u44 44) u108 108),Z2500,Z2500⟩,⟨Z3575,Z7346,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3593,(R Z7359 u28 28),(R u1 Z10 1)⟩,⟨Z768,(R (R Z4639 u56 56) u120 120),Z768,Z768⟩,⟨Z1658,(R Z5292 u114 114),Z1658,Z1658⟩,⟨(R (R Z2506 u108 108) u110 110),Z6526,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,Z7547,(R u7 (R u1 Z207 1) 7)⟩,⟨Z917,(R Z4883 u114 114),Z917,Z917⟩,⟨Z1845,(R Z5536 u114 114),Z1845,Z1845⟩,⟨Z2719,(R Z6840 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z387,Z4091,(R Z7766 u28 28),Z387⟩,⟨Z1113,(R (R Z5009 u56 56) u120 120),Z1113,Z1113⟩,⟨(R u7 Z1993 7),Z5683,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6985,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z594 u108 108),(R (R (R Z4358 u56 56) u91 91) u120 120),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5138 u84 84),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R Z5835 u56 56) u120 120),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3384,Z7153,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,Z7408,(R u65 Z32 65)⟩,⟨Z795,(R (R (R Z4684 u56 56) u114 114) u120 120),Z795,Z795⟩,⟨Z1712,(R (R Z5425 u91 91) u114 114),Z1712,Z1712⟩,⟨Z2566,Z6646,Z2566,Z2566⟩⟩,⟨⟨Z293,Z3876,Z7605,Z293⟩,⟨Z980,(R Z4913 u84 84),Z980,Z980⟩,⟨Z1893,(R Z5566 u114 114),Z1893,Z1893⟩,⟨(R Z2766 u125 125),(R (R Z6879 u44 44) u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z440,(R Z4151 u84 84),Z7810,Z440⟩,⟨(R u7 Z1143 7),(R Z5042 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2045,(R (R Z5714 u56 56) u120 120),Z2045,Z2045⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7037,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z647,Z4414,Z647,Z647⟩,⟨Z1485,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1485,Z1485⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5915 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3446,Z7208,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R (R Z7457 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z811,(R Z4751 u84 84),Z811,Z811⟩,⟨Z1749,(R Z5465 u91 91),Z1749,Z1749⟩,⟨Z2630,Z6734,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z322 71),Z3996,(R (R Z7678 u44 44) u108 108),(R u71 Z322 71)⟩,⟨Z1056,Z4935,Z1056,Z1056⟩,⟨Z1928,Z5606,Z1928,Z1928⟩,⟨(R (R Z2821 u114 114) u120 120),Z6919,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨Z484,(R Z4195 u91 91),Z484,Z484⟩,⟨Z1184,(R Z5069 u84 84),Z1184,Z1184⟩,⟨(R u57 Z2091 57),(R (R Z5744 u56 56) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7071,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z683,Z4515,Z683,Z683⟩,⟨Z1555,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1555,Z1555⟩,⟨(R Z2425 u63 63),Z6114,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3510,(R (R Z7283 u44 44) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z141,Z3783,Z7505,Z141⟩,⟨Z864,(R (R Z4835 u56 56) u120 120),Z864,Z864⟩,⟨Z1797,(R (R Z5495 u91 91) u114 114),Z1797,Z1797⟩,⟨(R Z2665 u123 123),(R (R Z6789 u44 44) u108 108),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4052 u84 84),(R Z7739 u28 28),(R u7 Z339 7)⟩,⟨Z1086,Z4980,Z1086,Z1086⟩,⟨Z1962,(R (R Z5647 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u57 Z2941 57),Z6938,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z547,(R Z4315 u91 91),Z547,Z547⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5105 u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2145,(R (R (R Z5776 u56 56) u114 114) u120 120),Z2145,Z2145⟩,⟨Z3325,Z7099,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z722 7),Z4564,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5260,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z6354,Z2454,Z2454⟩,⟨Z3546,(R Z7322 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3611,Z7375,(R u65 Z19 65)⟩,⟨Z774,(R Z4651 u114 114),Z774,Z774⟩,⟨(R u1 Z1669 1),Z5296,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2518 57),(R Z6546 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3858,Z7559,(R u71 (R u65 Z233 65) 71)⟩,⟨Z938,(R Z4890 u114 114),Z938,Z938⟩,⟨Z1854,Z5540,Z1854,Z1854⟩,⟨Z2740,(R Z6846 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u1 Z398 1),Z4104,Z7774,(R u1 Z398 1)⟩,⟨Z1119,(R Z5015 u114 114),Z1119,Z1119⟩,⟨(R u71 Z2012 71),(R (R Z5690 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,(R Z6993 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z598 u108 108),Z4371,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5144 u84 84),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2300,(R (R Z5844 u56 56) u120 120),Z2300,Z2300⟩,⟨Z3413,Z7165,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R Z7424 u28 28),(R u1 Z37 1)⟩,⟨Z799,(R (R Z4711 u56 56) u120 120),Z799,Z799⟩,⟨Z1718,(R (R Z5437 u91 91) u114 114),Z1718,Z1718⟩,⟨Z2573,Z6682,Z2573,Z2573⟩⟩,⟨⟨Z297,Z3881,(R (R Z7623 u44 44) u108 108),Z297⟩,⟨Z989,(R (R (R Z4918 u56 56) u84 84) u120 120),Z989,Z989⟩,⟨Z1902,(R (R (R Z5574 u56 56) u114 114) u120 120),Z1902,Z1902⟩,⟨(R Z2771 u125 125),Z6889,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z453,(R Z4163 u84 84),Z7815,Z453⟩,⟨(R u71 Z1158 71),(R (R Z5051 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2067,Z5727,Z2067,Z2067⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7054,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z652,Z4440,Z652,Z652⟩,⟨(R Z1496 u125 125),(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2351 62),(R Z5990 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3456,Z7225,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,Z7468,(R u65 Z70 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u114 114),(R Z5469 u91 91),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2637,(R Z6738 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z327 71),Z4010,(R Z7695 u28 28),(R u71 Z327 71)⟩,⟨Z1067,(R Z4955 u91 91),Z1067,Z1067⟩,⟨Z1937,(R (R Z5614 u56 56) u120 120),Z1937,Z1937⟩,⟨(R Z2851 u63 63),Z6923,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z490 u90 90),Z4208,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1205 u56 56),(R (R Z5089 u84 84) u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2105 u43 43),Z5761,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7075,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R Z700 u110 110),Z4527,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1581,Z5231,Z1581,Z1581⟩,⟨(R u127 Z2430 127),(R (R Z6154 u44 44) u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3519,Z7295,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z163,Z3789,Z7510,Z163⟩,⟨Z877,Z4845,Z877,Z877⟩,⟨Z1814,(R (R (R Z5503 u56 56) u91 91) u120 120),Z1814,Z1814⟩,⟨Z2670,Z6797,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z344 7),(R Z4063 u91 91),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u7 Z344 7)⟩,⟨Z1095,Z4986,Z1095,Z1095⟩,⟨(R Z1971 u110 110),Z5655,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2945 57),Z6947,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4328 u91 91),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u121 Z1280 121),(R Z5111 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5786 u56 56) u120 120),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3339,Z7107,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z736 71),Z4574,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1638,Z5264,Z1638,Z1638⟩,⟨Z2469,(R Z6363 u28 28),Z2469,Z2469⟩,⟨Z3564,(R Z7333 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R (R Z7384 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z780,(R (R Z4662 u56 56) u120 120),Z780,Z780⟩,⟨(R u65 Z1694 65),(R (R Z5304 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2525 57),(R Z6562 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z269,Z3862,Z7581,Z269⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4898 u56 56) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1866 u108 108),Z5547,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2748,(R (R Z6859 u44 44) u108 108),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z421 65),Z4116,(R (R Z7787 u44 44) u108 108),(R u65 Z421 65)⟩,⟨Z1125,Z5029,Z1125,Z1125⟩,⟨(R u71 Z2019 71),(R Z5696 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R Z6997 u28 28) u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z625,Z4392,Z625,Z625⟩,⟨Z1461,(R (R Z5151 u84 84) u114 114),Z1461,Z1461⟩,⟨Z2316,(R (R Z5850 u56 56) u120 120),Z2316,Z2316⟩,⟨Z3425,(R Z7178 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,(R (R Z7440 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z803,(R (R Z4723 u56 56) u120 120),Z803,Z803⟩,⟨Z1726,(R Z5447 u91 91),Z1726,Z1726⟩,⟨(R Z2582 u58 58),Z6702,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u7 Z310 7),Z3931,(R (R Z7639 u44 44) u108 108),(R u7 Z310 7)⟩,⟨Z1023,Z4924,Z1023,Z1023⟩,⟨Z1914,(R (R Z5584 u56 56) u120 120),Z1914,Z1914⟩,⟨(R u62 Z2781 62),Z6894,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4168 u84 84) u114 114),Z7825,(R u26 Z460 26)⟩,⟨(R u71 Z1167 71),(R Z5059 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2077 u120 120),(R Z5732 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3204 126),Z7059,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z663,Z4488,Z663,Z663⟩,⟨(R u126 Z1535 126),(R Z5188 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2360 62),Z6046,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3471,(R Z7252 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3760,Z7489,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z845 65),(R (R Z4781 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1763 u114 114),(R (R Z5482 u91 91) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2643,Z6743,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z331 71),Z4022,(R (R Z7708 u44 44) u108 108),(R u71 Z331 71)⟩,⟨Z1074,(R Z4961 u91 91),Z1074,Z1074⟩,⟨Z1948,Z5630,Z1948,Z1948⟩,⟨(R u127 Z2865 127),Z6927,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z499,Z4223,Z499,Z499⟩,⟨(R Z1229 u84 84),(R (R (R Z5096 u84 84) u91 91) u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2119 121),Z5766,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3302 126),Z7083,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z704 u110 110),(R Z4532 u114 114),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u127 Z1589 127),Z5240,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2437 127),Z6234,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3525,Z7300,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z189,Z3806,(R (R Z7518 u44 44) u108 108),Z189⟩,⟨(R u26 Z884 26),Z4857,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1822,Z5522,Z1822,Z1822⟩,⟨Z2681,(R Z6808 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z364 71),Z4071,(R Z7752 u28 28),(R u71 Z364 71)⟩,⟨(R Z1102 u30 30),(R Z4996 u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1976 u110 110),Z5664,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2951 121),Z6964,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z577,(R Z4339 u91 91),Z577,Z577⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5117 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2185 u108 108) u110 110),Z5821,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3353,(R Z7128 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z745 71),Z4582,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1644,(R Z5271 u114 114),Z1644,Z1644⟩,⟨(R (R Z2480 u44 44) u64 64),Z6394,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3570,(R (R Z7339 u44 44) u108 108),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,Z7404,(R u65 Z28 65)⟩,⟨Z788,(R Z4677 u114 114),Z788,Z788⟩,⟨(R u65 Z1701 65),(R Z5418 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),(R (R Z6614 u44 44) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z289,Z3868,(R Z7592 u28 28),Z289⟩,⟨Z973,(R (R Z4906 u84 84) u91 91),Z973,Z973⟩,⟨(R Z1870 u108 108),(R Z5560 u114 114),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2757,Z6867,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4132 u84 84) u91 91),Z7801,(R u65 Z428 65)⟩,⟨(R u7 Z1132 7),(R Z5036 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z5709,Z2030,Z2030⟩,⟨(R (R Z3121 u108 108) u123 123),Z7017,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨Z632,Z4408,Z632,Z632⟩,⟨(R Z1472 u30 30),(R Z5168 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2332,(R (R (R Z5860 u56 56) u114 114) u120 120),Z2332,Z2332⟩,⟨Z3433,Z7195,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R (R (R Z7449 u28 28) u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z807,(R Z4745 u114 114),Z807,Z807⟩,⟨Z1735,(R Z5457 u91 91),Z1735,Z1735⟩,⟨Z2613,Z6716,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z318 71),(R Z3978 u84 84),(R (R Z7663 u44 44) u108 108),(R u71 Z318 71)⟩,⟨Z1049,Z4930,Z1049,Z1049⟩,⟨Z1922,Z5598,Z1922,Z1922⟩,⟨(R Z2795 u56 56),Z6901,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨Z473,(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R Z7844 u44 44) u108 108),Z473⟩,⟨(R u71 Z1174 71),(R Z5063 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u120 120),Z5736,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 Z3245 127),(R (R Z7064 u44 44) u108 108),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4502 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u126 Z1546 126),(R Z5214 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2367 62),Z6079,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3498,(R (R Z7268 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,Z7494,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z853 65),(R Z4820 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u43 43),(R Z5490 u91 91),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2658,Z6764,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4040 u56 56) u120 120),(R (R Z7723 u44 44) u108 108),(R u7 Z335 7)⟩,⟨Z1079,Z4971,Z1079,Z1079⟩,⟨Z1954,(R Z5639 u114 114),Z1954,Z1954⟩,⟨(R Z2874 u120 120),Z6933,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4243 u56 56) u120 120),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5100 u84 84) u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),(R (R Z5771 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R (R Z7091 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z714 7),Z4558,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,Z5250,Z1606,Z1606⟩,⟨(R u127 Z2441 127),Z6294,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3531,Z7309,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z194,Z3823,(R (R (R Z7527 u28 28) u44 44) u108 108),Z194⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z4865 u56 56) u120 120),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1830,Z5527,Z1830,Z1830⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R Z6825 u44 44) u108 108),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4082,(R Z7757 u28 28),(R u71 Z368 71)⟩,⟨Z1106,Z5004,Z1106,Z1106⟩,⟨(R u7 Z1986 7),(R (R Z5669 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),(R (R Z6978 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z584,(R (R Z4346 u91 91) u114 114),Z584,Z584⟩,⟨(R Z1363 u28 28),(R Z5125 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2228 107),Z5828,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3375,Z7145,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z751 71),(R Z4626 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1652,Z5285,Z1652,Z1652⟩,⟨(R (R Z2501 u108 108) u110 110),Z6442,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3577,(R (R Z7349 u44 44) u108 108),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3594,(R Z7360 u28 28),(R u1 Z13 1)⟩,⟨Z770,(R (R Z4640 u56 56) u120 120),Z770,Z770⟩,⟨(R u1 Z1663 1),Z5293,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,(R Z6534 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3835,(R (R Z7548 u44 44) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z919,(R (R Z4886 u56 56) u120 120),Z919,Z919⟩,⟨Z1847,Z5537,Z1847,Z1847⟩,⟨Z2725,(R Z6841 u28 28),Z2725,Z2725⟩⟩,⟨⟨(R u1 Z389 1),Z4092,(R Z7768 u28 28),(R u1 Z389 1)⟩,⟨Z1114,Z5010,Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R (R Z5684 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R (R Z6988 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z595 u108 108),(R (R (R Z4359 u56 56) u91 91) u120 120),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5140 u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z5839 u114 114),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3385,(R (R Z7154 u44 44) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,Z7416,(R u65 Z33 65)⟩,⟨Z796,Z4696,Z796,Z796⟩,⟨Z1713,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1713,Z1713⟩,⟨Z2567,(R (R Z6658 u44 44) u108 108),Z2567,Z2567⟩⟩,⟨⟨Z294,Z3877,(R (R Z7608 u44 44) u108 108),Z294⟩,⟨Z982,(R Z4914 u84 84),Z982,Z982⟩,⟨Z1894,(R (R Z5569 u56 56) u120 120),Z1894,Z1894⟩,⟨(R Z2767 u125 125),Z6884,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4152 u84 84),(R (R Z7812 u44 44) u108 108),(R u26 Z446 26)⟩,⟨(R u7 Z1145 7),(R Z5043 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2057,Z5715,Z2057,Z2057⟩,⟨(R u62 Z3181 62),Z7038,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z649,Z4416,Z649,Z649⟩,⟨Z1487,(R Z5176 u84 84),Z1487,Z1487⟩,⟨(R (R Z2345 u110 110) u125 125),Z5947,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3451,(R (R Z7211 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,Z7461,(R u65 Z67 65)⟩,⟨(R u1 Z814 1),(R Z4758 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1751,(R Z5466 u91 91),Z1751,Z1751⟩,⟨Z2632,Z6735,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z324 71),Z4000,(R Z7689 u28 28),(R u71 Z324 71)⟩,⟨Z1058,(R Z4952 u91 91),Z1058,Z1058⟩,⟨Z1930,Z5609,Z1930,Z1930⟩,⟨Z2825,Z6920,Z2825,Z2825⟩⟩,⟨⟨(R Z487 u90 90),(R Z4196 u91 91),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1187,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1187,Z1187⟩,⟨(R u57 Z2093 57),(R (R Z5747 u56 56) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z7072 u28 28),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z686,Z4516,Z686,Z686⟩,⟨Z1558,(R Z5220 u91 91),Z1558,Z1558⟩,⟨(R (R Z2426 u43 43) u63 63),Z6126,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3512,(R (R Z7287 u44 44) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z158,Z3784,Z7506,Z158⟩,⟨(R u26 Z869 26),Z4836,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u107 Z1799 107),(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2666,Z6793,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z340 7),Z4054,(R Z7741 u28 28),(R u7 Z340 7)⟩,⟨Z1088,Z4983,Z1088,Z1088⟩,⟨Z1963,Z5648,Z1963,Z1963⟩,⟨(R u57 Z2942 57),Z6939,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z548,(R Z4316 u91 91),Z548,Z548⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5107 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2154,(R Z5777 u114 114),Z2154,Z2154⟩,⟨Z3326,Z7100,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z723 7),(R Z4566 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1633,Z5261,Z1633,Z1633⟩,⟨Z2456,Z6358,Z2456,Z2456⟩,⟨Z3547,Z7325,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z7377,(R u65 Z20 65)⟩,⟨Z777,(R Z4652 u114 114),Z777,Z777⟩,⟨(R u1 Z1672 1),(R Z5299 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),(R Z6550 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z247,Z3859,(R (R Z7561 u44 44) u108 108),Z247⟩,⟨Z940,(R (R (R Z4891 u56 56) u114 114) u120 120),Z940,Z940⟩,⟨Z1856,Z5543,Z1856,Z1856⟩,⟨Z2741,(R (R Z6852 u44 44) u108 108),Z2741,Z2741⟩⟩,⟨⟨(R u1 Z402 1),Z4108,Z7776,(R u1 Z402 1)⟩,⟨Z1121,Z5016,Z1121,Z1121⟩,⟨(R u71 Z2013 71),Z5691,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6994 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z599,Z4379,Z599,Z599⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5145 u56 56) u84 84) u120 120),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2302,Z5845,Z2302,Z2302⟩,⟨Z3415,(R (R Z7167 u44 44) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,Z7427,(R u1 Z38 1)⟩,⟨Z800,(R (R Z4712 u56 56) u120 120),Z800,Z800⟩,⟨Z1720,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1720,Z1720⟩,⟨Z2576,(R (R Z6690 u44 44) u108 108),Z2576,Z2576⟩⟩,⟨⟨Z298,Z3895,(R (R Z7627 u44 44) u108 108),Z298⟩,⟨(R Z992 u28 28),(R Z4919 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1903,(R Z5575 u114 114),Z1903,Z1903⟩,⟨Z2772,(R Z6891 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u26 Z456 26),(R Z4164 u84 84),Z7817,(R u26 Z456 26)⟩,⟨(R u71 Z1161 71),Z5052,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2069,Z5728,Z2069,Z2069⟩,⟨(R u126 Z3200 126),Z7055,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z653,(R (R Z4459 u56 56) u120 120),Z653,Z653⟩,⟨(R Z1497 u125 125),(R (R Z5181 u84 84) u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2354 62),(R (R Z6014 u44 44) u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3458,Z7241,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3750,Z7469,(R u65 Z71 65)⟩,⟨Z833,Z4772,Z833,Z833⟩,⟨Z1760,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1760,Z1760⟩,⟨Z2638,Z6739,Z2638,Z2638⟩⟩,⟨⟨(R u71 Z328 71),Z4012,Z7698,(R u71 Z328 71)⟩,⟨Z1070,(R Z4956 u91 91),Z1070,Z1070⟩,⟨Z1940,Z5615,Z1940,Z1940⟩,⟨(R u127 Z2862 127),Z6924,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z491 u90 90),Z4211,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1206 u56 56),(R (R Z5091 u84 84) u91 91),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5762 u114 114),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7077,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R Z701 u110 110),Z4528,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1582,(R (R Z5232 u56 56) u120 120),Z1582,Z1582⟩,⟨(R u107 Z2432 107),Z6162,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3521,(R Z7297 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z164,Z3792,(R Z7512 u28 28),Z164⟩,⟨(R u26 Z878 26),(R (R Z4846 u56 56) u120 120),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1818,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1818,Z1818⟩,⟨Z2674,(R (R Z6802 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z361 71),(R Z4064 u91 91),(R Z7746 u28 28),(R u71 Z361 71)⟩,⟨(R Z1097 u30 30),(R (R Z4988 u56 56) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1972 u110 110),Z5656,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2946 57),Z6950,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z573,(R Z4330 u91 91),Z573,Z573⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2161 u58 58),(R Z5817 u114 114),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3341,(R Z7108 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z739 71),Z4576,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1640,(R (R Z5265 u56 56) u120 120),Z1640,Z1640⟩,⟨(R (R Z2475 u44 44) u64 64),Z6374,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3566,Z7334,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R (R Z7388 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z782,(R (R Z4663 u56 56) u120 120),Z782,Z782⟩,⟨(R u65 Z1695 65),(R (R Z5307 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),(R Z6563 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z270,Z3863,(R (R Z7584 u44 44) u108 108),Z270⟩,⟨(R (R Z968 u84 84) u91 91),Z4899,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1867,(R (R Z5548 u56 56) u120 120),Z1867,Z1867⟩,⟨Z2749,Z6861,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z422 65),(R Z4122 u84 84),Z7798,(R u65 Z422 65)⟩,⟨Z1126,(R Z5030 u114 114),Z1126,Z1126⟩,⟨(R u71 Z2021 71),(R (R Z5699 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3115,(R Z6999 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z628,Z4396,Z628,Z628⟩,⟨Z1464,(R Z5153 u84 84),Z1464,Z1464⟩,⟨Z2318,(R (R (R Z5854 u56 56) u114 114) u120 120),Z2318,Z2318⟩,⟨Z3427,Z7181,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R Z7444 u28 28),(R u1 Z43 1)⟩,⟨Z804,(R (R Z4724 u56 56) u120 120),Z804,Z804⟩,⟨Z1729,(R (R (R Z5451 u56 56) u91 91) u120 120),Z1729,Z1729⟩,⟨(R Z2584 u58 58),Z6710,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z313 7),Z3947,Z7641,(R u7 Z313 7)⟩,⟨Z1032,Z4926,Z1032,Z1032⟩,⟨Z1919,Z5591,Z1919,Z1919⟩,⟨(R u62 Z2789 62),Z6895,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z462,(R Z4170 u84 84),(R (R Z7828 u44 44) u108 108),Z462⟩,⟨(R u71 Z1169 71),(R Z5060 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2078,Z5733,Z2078,Z2078⟩,⟨(R u126 Z3206 126),Z7060,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4492 u114 114),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u126 Z1536 126),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2362 62),Z6047,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3472,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3762,Z7490,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z847 65),(R Z4801 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1764 u114 114),(R Z5484 u91 91),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2645,(R (R Z6744 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z332 71),(R Z4026 u114 114),Z7712,(R u71 Z332 71)⟩,⟨Z1075,(R (R (R Z4963 u56 56) u91 91) u120 120),Z1075,Z1075⟩,⟨Z1949,(R (R Z5635 u56 56) u120 120),Z1949,Z1949⟩,⟨(R u127 Z2866 127),(R (R Z6928 u44 44) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z514,Z4224,Z514,Z514⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5097 u84 84) u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5768 u114 114),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3303 126),Z7084,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4540,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1594 127),(R Z5241 u114 114),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u107 Z2438 107),Z6238,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3527,Z7302,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3809,Z7520,(R Z190 u84 84)⟩,⟨Z887,Z4860,Z887,Z887⟩,⟨Z1824,Z5524,Z1824,Z1824⟩,⟨Z2682,Z6811,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z365 71),Z4072,(R Z7753 u28 28),(R u71 Z365 71)⟩,⟨Z1103,(R (R Z4999 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1977,Z5665,Z1977,Z1977⟩,⟨(R u121 Z2952 121),(R (R Z6967 u44 44) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z578,(R Z4340 u91 91),Z578,Z578⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5121 u84 84) u114 114),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2187 u110 110),(R Z5824 u114 114),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3357,(R Z7129 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z746 71),Z4584,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1646,Z5272,Z1646,Z1646⟩,⟨Z2488,Z6395,Z2488,Z2488⟩,⟨Z3572,Z7340,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3633,Z7405,(R u65 Z29 65)⟩,⟨Z790,(R Z4679 u114 114),Z790,Z790⟩,⟨(R u65 Z1703 65),(R Z5420 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),Z6622,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z290,Z3873,(R (R (R Z7593 u28 28) u44 44) u108 108),Z290⟩,⟨Z974,(R Z4908 u84 84),Z974,Z974⟩,⟨Z1871,Z5562,Z1871,Z1871⟩,⟨Z2758,(R (R Z6870 u44 44) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z430 65),(R Z4138 u84 84),(R (R Z7804 u44 44) u108 108),(R u65 Z430 65)⟩,⟨(R u7 Z1135 7),Z5037,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2031,Z5710,Z2031,Z2031⟩,⟨(R Z3123 u108 108),(R (R Z7018 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z635,(R (R Z4409 u56 56) u120 120),Z635,Z635⟩,⟨Z1475,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1475,Z1475⟩,⟨Z2334,(R (R Z5863 u56 56) u120 120),Z2334,Z2334⟩,⟨Z3437,Z7197,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R Z7451 u28 28),(R u65 Z63 65)⟩,⟨Z808,Z4746,Z808,Z808⟩,⟨Z1739,(R (R Z5458 u91 91) u114 114),Z1739,Z1739⟩,⟨Z2619,(R (R Z6727 u44 44) u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z319 71),(R Z3990 u91 91),Z7665,(R u71 Z319 71)⟩,⟨Z1051,(R Z4931 u114 114),Z1051,Z1051⟩,⟨Z1923,Z5600,Z1923,Z1923⟩,⟨(R u126 Z2806 126),Z6905,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z477,(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R Z7845 u44 44) u108 108),Z477⟩,⟨(R u71 Z1175 71),(R Z5065 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2082 u120 120),(R Z5739 u114 114),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 Z3246 127),Z7068,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z679,(R (R Z4503 u56 56) u120 120),Z679,Z679⟩,⟨(R Z1547 u90 90),(R Z5215 u91 91),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u62 Z2368 62),(R (R Z6086 u44 44) u108 108),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3501,Z7273,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,(R (R Z7497 u44 44) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z854 65),(R (R Z4823 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1788,Z1788⟩,⟨(R Z2660 u123 123),Z6767,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u7 Z336 7),Z4042,(R (R Z7727 u44 44) u108 108),(R u7 Z336 7)⟩,⟨Z1080,Z4972,Z1080,Z1080⟩,⟨Z1956,(R (R (R Z5640 u56 56) u114 114) u120 120),Z1956,Z1956⟩,⟨(R u57 Z2938 57),Z6934,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4244 u56 56) u120 120),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1235,(R Z5102 u84 84),Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z5772,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,Z7096,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z716 7),Z4559,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,Z5251,Z1614,Z1614⟩,⟨(R u127 Z2443 127),(R Z6310 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3533,Z7313,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,(R Z7529 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4866,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1831,(R (R Z5529 u56 56) u120 120),Z1831,Z1831⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6829 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4083,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u71 Z369 71)⟩,⟨Z1107,Z5005,Z1107,Z1107⟩,⟨(R u7 Z1987 7),Z5670,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z6980,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z586,(R (R Z4347 u91 91) u114 114),Z586,Z586⟩,⟨(R Z1364 u28 28),(R (R Z5132 u84 84) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2233 107),(R (R Z5829 u56 56) u120 120),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3376,Z7146,Z3376,Z3376⟩⟩,⟨⟨Z758,(R Z4627 u114 114),Z758,Z758⟩,⟨Z1654,Z5287,Z1654,Z1654⟩,⟨(R (R Z2502 u108 108) u110 110),Z6486,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3579,(R Z7353 u28 28),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32103 ok32103)
