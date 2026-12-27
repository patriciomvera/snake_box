import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s33326 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424627) (lf 8560181070686570725444) (lf 90117)) (node (lf 127005875364007) (lf 105563585773596) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323533) (lf 8412679167994082541622) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835915977) (lf 8560145008904202862600) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000833945388945089052676) (lf 14362001415) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318457409680) (lf 981870488190664732) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698586323) (lf 1035933474525855808) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 114358605185036) (lf 2023635) (lf 2023635))) (node (node (lf 10182728842672787832836) (lf 116555749425163) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 5033730115) (lf 13691125836) (lf 5033730115) (lf 5033730115)) (node (lf 105180088500219139439820828) (lf 1026932872743518284) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3293449) (lf 7674638250666331865110) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 94565113888792) (lf 4228112411) (lf 4228112411)) (node (lf 8486466157489704943750) (lf 9150485875051465343020) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181475939) (lf 1035951067114553440) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 7674728328156437577760) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3506557) (lf 127556905664586) (lf 1335435)) (node (lf 26941055131661) (lf 7895981168451274506268) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1026920778115612726) (lf 7449731147) (lf 7449731147)) (node (lf 7315742797) (lf 130851011411976) (lf 7315742797) (lf 7315742797))) (node (node (lf 81605370723245044590002182) (lf 1106032) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282290327) (lf 116559775957036) (lf 12282290327) (lf 12282290327)) (node (lf 14765695186) (lf 954873079279550536) (lf 14765695186) (lf 14765695186)) (node (lf 7986667575) (lf 747685501624123412) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870385950048390) (lf 119855828041818) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 46734412161093) (lf 136353804124246) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338135) (lf 981901274113589332) (lf 6510338135) (lf 6510338135)) (node (lf 3277077) (lf 8191237156723686408214) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 105560632983576) (lf 1318945) (lf 1318945)) (node (lf 114912455614601) (lf 9150539918246993887276) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241507) (lf 792721503199559712) (lf 15638241507) (lf 15638241507)) (node (lf 3244369) (lf 8781695102167609573408) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221601413) (lf 196619) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 8412580074508629049372) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 918839884214009920) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 8559964867118130970636) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 100064887128118) (lf 1187857) (lf 1187857)) (node (lf 1423172670715166748) (lf 125356540198966) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 999917328870719638) (lf 9150593976835685220424) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 958525) (lf 936856480001851412) (lf 958525) (lf 958525))) (node (node (lf 120407194837147) (lf 918820090991050776) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111478853765) (lf 15435907174) (lf 117111478853765) (lf 117111478853765)) (node (lf 122610245099679) (lf 8412697199984778100822) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178785) (lf 8781650060673777647638) (lf 3178785) (lf 3178785))) (node (node (lf 106113677893777) (lf 112157300195352) (lf 106113677893777) (lf 106113677893777)) (node (lf 99740291179273090748661770) (lf 1026915280154820652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608643239) (lf 693629111150739464) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178845) (lf 8191264189316566958122) (lf 3178845) (lf 3178845)))) (node (node (node (lf 900799099506311300) (lf 85769020735499) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040583343) (lf 8486421093999130017820) (lf 16040583343) (lf 16040583343)) (node (lf 123709085524113) (lf 963875880890449984) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129454063665) (lf 7453250294686092181516) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456905) (lf 1008916274136809483) (lf 11879456905) (lf 11879456905)) (node (lf 35738221944865) (lf 112163608428616) (lf 35738221944865) (lf 35738221944865)) (node (lf 999920078253867210) (lf 954875278705459276) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17248821441) (lf 5903651740395191353366) (lf 17248821441) (lf 17248821441))) (node (node (lf 33537050976269) (lf 14362001432) (lf 33537050976269) (lf 33537050976269)) (node (lf 98530627489893313900199942) (lf 7822284272944942678060) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585320401323032608) (lf 1008926170412744794) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3178801) (lf 114359544709146) (lf 3178801) (lf 3178801))) (node (node (lf 1368227) (lf 119854284357656) (lf 1368227) (lf 1368227)) (node (lf 44535388872717) (lf 8412616117599299239990) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076843046387410583718) (lf 8191029983444245594120) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424615) (lf 122057602613296) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286739) (lf 3424633) (lf 8560226106682844512324) (lf 286739)) (node (lf 1400875) (lf 117658213859356) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 9150548930943806783542) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117020816129425608) (lf 107761266884616) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112710479126669) (lf 14630469643) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691405347) (lf 1008892085552283676) (lf 3691405347) (lf 3691405347)) (node (lf 14430134467) (lf 1116998268758130752) (lf 14430134467) (lf 14430134467)) (node (lf 958565) (lf 127552744914956) (lf 958565) (lf 958565))) (node (node (lf 1237015) (lf 1008923970718318603) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 123159530176596) (lf 14161584323) (lf 14161584323)) (node (lf 14832853149) (lf 112157703094348) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 8781442895090918227990) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 954863182198259736) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 8265060173910305767468) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369789635) (lf 1035953265735155812) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 7674737335355692335136) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597603) (lf 3408255) (lf 127557308317776) (lf 1597603)) (node (lf 11068532865973856059404) (lf 774704905331245084) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14027448523) (lf 7527172407557188288576) (lf 14027448523) (lf 14027448523)) (node (lf 7584194605) (lf 882782497342128140) (lf 7584194605) (lf 7584194605))) (node (node (lf 1433745) (lf 16644104312) (lf 1433745) (lf 1433745)) (node (lf 1581239) (lf 125355869110316) (lf 1581239) (lf 1581239)) (node (lf 1761367) (lf 8265105225299742343240) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 909815090625380372) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 123152819290123) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042021381) (lf 14630600794) (lf 55531042021381) (lf 55531042021381)) (node (lf 6376087639) (lf 1008922871877861460) (lf 6376087639) (lf 6376087639)) (node (lf 3277079) (lf 8191246163922941165590) (lf 3277079) (lf 3277079))) (node (node (lf 53328528777241) (lf 963880277192015896) (lf 53328528777241) (lf 53328528777241)) (node (lf 128106595131529) (lf 963864885371519020) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709733) (lf 13959602256) (lf 15906709733) (lf 15906709733)) (node (lf 3473749) (lf 108862791794726) (lf 3473749) (lf 3473749)))) (node (node (node (lf 188423) (lf 112159246352408) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 9150449837458353291292) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192777) (lf 8043735284817523802176) (lf 62128917192777) (lf 62128917192777)) (node (lf 110620845065368920025317422) (lf 7305604284502109274124) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435957261) (lf 981890277923356679) (lf 5435957261) (lf 5435957261)) (node (lf 4228309039) (lf 136351656640566) (lf 4228309039) (lf 4228309039)) (node (lf 9076798001593970114710) (lf 9150611991234194735176) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711431637323710524) (lf 13288128532) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10671579283) (lf 1008892084880637976) (lf 10671579283) (lf 10671579283)) (node (lf 125907840311429) (lf 16643981418) (lf 125907840311429) (lf 125907840311429)) (node (lf 1008928926708908190) (lf 9150566962934502342742) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359011) (lf 7305631313796454940698) (lf 3359011) (lf 3359011))) (node (node (lf 864779649745649808) (lf 1026937269984591896) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8043708269824413548682) (lf 1035922479812231212) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805324288167) (lf 792708304429285384) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408225) (lf 7305766433879904206896) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1138699) (lf 11543830572) (lf 1138699) (lf 1138699)) (node (lf 35737416605713) (lf 8043735265026314502172) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008921229322190992) (lf 8486484164185122619456) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13577312604388730732592) (lf 8191147079233580695564) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14027202705) (lf 963882479503720524) (lf 14027202705) (lf 14027202705)) (node (lf 1441187619047604256) (lf 123158724870216) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 999919527894007962) (lf 8412679180088710447180) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227907) (lf 6493974572352735019030) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397517) (lf 15435874328) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821735768159698950) (lf 8412580083304722071596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025113761) (lf 1026940568922259546) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359031) (lf 6494001599448057430048) (lf 3359031) (lf 3359031))) (node (node (lf 15235113123) (lf 123152416636952) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 8486421108292781178934) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454243941) (lf 87970057289736) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457387) (lf 7305793463174249873470) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 111063962566726) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 126454307012636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898083468) (lf 981884781439172662) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13355938164705535475786) (lf 8560181037701221892104) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 112711552835717) (lf 15301927012) (lf 112711552835717) (lf 112711552835717)) (node (lf 30239992635415) (lf 1026906484464451612) (lf 30239992635415) (lf 30239992635415)) (node (lf 8043744303020015894674) (lf 8486421118188385828936) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147495) (lf 792716001010696212) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517438318590189256710) (lf 117655261069323) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15235342531) (lf 14227996756) (lf 15235342531) (lf 15235342531)) (node (lf 14832804045) (lf 8265105231896812109908) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 104463671476246) (lf 3211535) (lf 3211535))) (node (node (lf 14966595743) (lf 900825483422728216) (lf 14966595743) (lf 14966595743)) (node (lf 57729796874309) (lf 9150503889449974857772) (lf 57729796874309) (lf 57729796874309)) (node (lf 1035953273856082082) (lf 1117018059967381604) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162443) (lf 114359947362336) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 130857453863016) (lf 4630585349)) (node (lf 11611234445) (lf 7822239228152575868956) (lf 11611234445) (lf 11611234445)) (node (lf 13893198023) (lf 8265042170506912530496) (lf 13893198023) (lf 13893198023)) (node (lf 15906676941) (lf 9395404812) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695883) (lf 981879282806915079) (lf 1695883) (lf 1695883)) (node (lf 12819194011) (lf 136350985551916) (lf 12819194011) (lf 12819194011)) (node (lf 12618104419007622332438) (lf 963880278936961096) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2039929) (lf 1071944679626637332) (lf 2039929) (lf 2039929))) (node (node (lf 1261021641035644936) (lf 7517061131) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 125907571876035) (lf 126458870415456) (lf 125907571876035) (lf 125907571876035)) (node (lf 6376054815) (lf 1026937270790029396) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 8191264178321450680342) (lf 3522841) (lf 3522841))) (node (node (lf 87045020344130017658339344) (lf 1035937872303685656) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8560226109437932765320) (lf 8412697176895033917484) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892455) (lf 630578715964833800) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 122056931524646) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1237127) (lf 125353386082328) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 8043681221830785957916) (lf 11879702699) (lf 11879702699)) (node (lf 101553901283135817486237712) (lf 954868681233039424) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040706222) (lf 7010483400919983849484) (lf 16040706222) (lf 16040706222))) (node (node (lf 3288604689) (lf 1026926274868150283) (lf 3288604689) (lf 3288604689)) (node (lf 12953575599) (lf 117660629778496) (lf 12953575599) (lf 12953575599)) (node (lf 52232909840411) (lf 109958679838792) (lf 52232909840411) (lf 52232909840411)) (node (lf 17181802716) (lf 13556596756) (lf 17181802716) (lf 17181802716))) (node (node (lf 1286173) (lf 85769423388696) (lf 1286173) (lf 1286173)) (node (lf 8412634141899923931268) (lf 7896026213243641315372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332690051153) (lf 1026938369899003990) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162411) (lf 7305703371390492999706) (lf 3162411) (lf 3162411))) (node (node (lf 1008911880453079184) (lf 981902372551442456) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 981897982089117834) (lf 7822284278442500816950) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 127008828350631) (lf 936823494652624904) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539297) (lf 107763951239216) (lf 3539297) (lf 3539297)))) (node (node (node (lf 614411) (lf 12886007872) (lf 614411) (lf 614411)) (node (lf 11215908654132681342992) (lf 954848890426392604) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839167571) (lf 8412724209487914467392) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 104463000387596) (lf 974947) (lf 974947))) (node (node (lf 3422724115) (lf 112159515033676) (lf 3422724115) (lf 3422724115)) (node (lf 17248559295) (lf 13422690376) (lf 17248559295) (lf 17248559295)) (node (lf 6241869901) (lf 8412697194487219961932) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 87970996813846) (lf 3449251) (lf 3449251))) (node (node (lf 990879889489084556) (lf 864785690750451736) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127007486189767) (lf 9150449846254446313516) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153045214564942032) (lf 1035947768579670106) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309887) (lf 96767761055776) (lf 3309887) (lf 3309887))) (node (node (lf 1417349) (lf 125351842578456) (lf 1417349) (lf 1417349)) (node (lf 121509793849541) (lf 8265096208204882935862) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129454243913) (lf 8781397851398063046664) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375473) (lf 108864402407486) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 122059079008326) (lf 1204359)) (node (lf 11745452195) (lf 6715389547731715719196) (lf 11745452195) (lf 11745452195)) (node (lf 6376005711) (lf 1008906379203444790) (lf 6376005711) (lf 6376005711)) (node (lf 13355938164155175485482) (lf 114358336749576) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7527046280383705464964) (lf 15435874315) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503480342) (lf 100067101294636) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726246480931749908) (lf 8043735289215570313288) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974935) (lf 747682203089190932) (lf 974935) (lf 974935))) (node (node (lf 118209782145171) (lf 1026940568519524359) (lf 118209782145171) (lf 118209782145171)) (node (lf 1613893) (lf 125358687682646) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 9150548947436481200212) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 7305793441184017317910) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 1008911876090232856) (lf 12819095703) (lf 12819095703)) (node (lf 12101532530700077023300) (lf 8412670155297269645356) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13134604255219359170628) (lf 1117019159479058534) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3391821) (lf 127554087092256) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9463472261) (lf 9060614155) (lf 9463472261) (lf 9463472261)) (node (lf 15906250925) (lf 7527136358968959959068) (lf 15906250925) (lf 15906250925)) (node (lf 16040714439) (lf 7822338327135587500096) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 7453160222693544607756) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 94565113888779) (lf 1433759) (lf 1433759)) (node (lf 1392794) (lf 116560447045686) (lf 1392794) (lf 1392794)) (node (lf 135804653068487) (lf 981894677446475848) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249018103) (lf 1044931877552914452) (lf 17249018103) (lf 17249018103))) (node (node (lf 85232590831888008332066826) (lf 774704900767711256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747322053) (lf 126459138850916) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025195679) (lf 116555749605460) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326235) (lf 8781587010278994346006) (lf 3326235) (lf 3326235))) (node (node (lf 87046201075363972785569808) (lf 954875276826345496) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1663051) (lf 9150566939844758159404) (lf 1663051) (lf 1663051)) (node (lf 61029808136231) (lf 7453115184498247565320) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 96768432144426) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760533807327459983364) (lf 10469212167) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819226795) (lf 7822338307344378200092) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573321) (lf 8265105220901695832128) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913457) (lf 87970325725196) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805715085) (lf 918844280247222283) (lf 10805715085) (lf 10805715085)) (node (lf 864796144030826654) (lf 126456722931776) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12765561280206010400794) (lf 8265096220299510841420) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 210014640521278) (lf 15570108436) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 15944730714125) (lf 12885426200) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 819749697295401004) (lf 1630279) (lf 1630279)) (node (lf 1585320401457348688) (lf 1117010363385987158) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391789) (lf 107762474844186) (lf 3391789) (lf 3391789))) (node (node (lf 3422871587) (lf 1117010363385823256) (lf 3422871587) (lf 3422871587)) (node (lf 44535388921869) (lf 864791191529979958) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805189808295) (lf 6272568599774962565128) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457381) (lf 111062486171696) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1663115) (lf 13691314252) (lf 1663115) (lf 1663115)) (node (lf 106114751783085) (lf 9150548916650155622428) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151123) (lf 9150593972437638709312) (lf 5839151123) (lf 5839151123)) (node (lf 811059) (lf 8781541968785162420236) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 116555346771975) (lf 14161240211) (lf 14161240211)) (node (lf 141300197630113) (lf 123158993305676) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510321693) (lf 1008918473831350348) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 7305658333195195957270) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 963864884028997656) (lf 2214846487) (lf 2214846487)) (node (lf 7896134315035445444742) (lf 8043681230626878980140) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1153045214564843680) (lf 1026943867457142880) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3440961) (lf 7674701306558673305632) (lf 3440961) (lf 3440961))) (node (node (lf 10846928735012479320070) (lf 136347495776280) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121510062301381) (lf 954863184077553718) (lf 121510062301381) (lf 121510062301381)) (node (lf 66527500738633) (lf 8781415865796572561416) (lf 66527500738633) (lf 66527500738633)) (node (lf 3482023) (lf 130854635290686) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 8781541999571487998020) (lf 155653)) (node (lf 819750800901554310) (lf 109961632350236) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793800333) (lf 8486466144289054965814) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835899593) (lf 7305793433487435923464) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81000834017446539126980612) (lf 14362402902) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 864788446912544912) (lf 9150566931048665137180) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916739) (lf 1035933474928508992) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 8560226075896518934540) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 1117009263874179079) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 5033746499) (lf 136353133035596) (lf 5033746499) (lf 5033746499)) (node (lf 15101305051) (lf 9150611993433217990732) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 96767089967126) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 94565516541976) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 7822338316140471222316) (lf 1646665) (lf 1646665)) (node (lf 7181492323) (lf 123152819372128) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 107762877497376) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 3539325) (lf 130855440597066) (lf 1597579)) (node (lf 33538393350157) (lf 8043555121041219354652) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375989319) (lf 9150611981338590085174) (lf 6375989319) (lf 6375989319)) (node (lf 7315742765) (lf 8781650052977196253192) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187979) (lf 917515) (lf 1187979) (lf 1187979)) (node (lf 16577388695) (lf 117659287601196) (lf 16577388695) (lf 16577388695)) (node (lf 14295908548) (lf 954873079682203720) (lf 14295908548) (lf 14295908548)) (node (lf 16712130791) (lf 792721498568917012) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870386419851398) (lf 119854284357643) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 55530505183301) (lf 123159932829786) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690001951) (lf 981901274516242516) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162391) (lf 8560172038198548529174) (lf 3162391) (lf 3162391))) (node (node (lf 53328528793629) (lf 1116998268757737496) (lf 53328528793629) (lf 53328528793629)) (node (lf 128106595147913) (lf 8043744281021662281772) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676963) (lf 10738376736) (lf 15906676963) (lf 15906676963)) (node (lf 3375445) (lf 93469628776486) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1613957) (lf 1138712) (lf 1613957) (lf 1613957)) (node (lf 3288719403) (lf 8486367050803601473564) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 918839884616663104) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449960551) (lf 6125012663782550487052) (lf 7449960551) (lf 7449960551))) (node (node (lf 1140957193) (lf 100064618741814) (lf 1140957193) (lf 1140957193)) (node (lf 1564735) (lf 126456051843126) (lf 1564735) (lf 1564735)) (node (lf 1108007568553951382) (lf 8486529204579442917448) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 893021) (lf 13153894420) (lf 893021) (lf 893021))) (node (node (lf 10537361555) (lf 954848888546885656) (lf 10537361555) (lf 10537361555)) (node (lf 125907571875973) (lf 15435956326) (lf 125907571875973) (lf 125907571875973)) (node (lf 1008928926708973774) (lf 8486484176279750525014) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211553) (lf 8781695096670051434518) (lf 3211553) (lf 3211553))) (node (node (lf 123705863938193) (lf 112157702848536) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410416455883) (lf 1026915280557473836) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805726957799) (lf 720650709317615624) (lf 135805726957799) (lf 135805726957799)) (node (lf 3277151) (lf 8781559999676346351658) (lf 3277151) (lf 3277151)))) (node (node (node (lf 109960357789828) (lf 85769423388679) (lf 109960357789828) (lf 109960357789828)) (node (lf 1450033) (lf 918820093004709916) (lf 1450033) (lf 1450033)) (node (lf 1008921229322191048) (lf 9150548936441364922432) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13577312605488510992464) (lf 93467883945996) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940553) (lf 109960223342664) (lf 14026940553) (lf 14026940553)) (node (lf 1441187619047702576) (lf 116561655005256) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 999920078253867162) (lf 9150539935839179931724) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 141303889002688) (lf 7010456384819777716246) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 85837127663781805736280084) (lf 14630469656) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217785703672605851654) (lf 7896071249239915102252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025212113) (lf 1008926170815397978) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244337) (lf 122056126218266) (lf 3244337) (lf 3244337))) (node (node (lf 1400995) (lf 1117012562409111576) (lf 1400995) (lf 1400995)) (node (lf 100344827939109294114947140) (lf 9150485880549023481910) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870068535266164902) (lf 8781325793804024987656) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359083) (lf 127555160834096) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 8781587035567761784900) (lf 548899)) (node (lf 58827026571307) (lf 119857237147676) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707800064226900869260) (lf 8265123229802647207990) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136355080093896) (lf 8560172030501967134728) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112711552868493) (lf 14630871130) (lf 112711552868493) (lf 112711552868493)) (node (lf 1378131176212152338) (lf 1008892085954936860) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 14430134419) (lf 7822338331533634011208) (lf 14430134419) (lf 14430134419)) (node (lf 958549) (lf 130851279847436) (lf 958549) (lf 958549))) (node (node (lf 47830836387863) (lf 1026938371845161046) (lf 47830836387863) (lf 47830836387863)) (node (lf 15235326147) (lf 125358553464916) (lf 15235326147) (lf 15235326147)) (node (lf 15101305045) (lf 1117004865827848268) (lf 15101305045) (lf 15101305045)) (node (lf 3260685) (lf 7305766419586253045782) (lf 3260685) (lf 3260685))) (node (node (lf 10805829787) (lf 981884780365135896) (lf 10805829787) (lf 10805829787)) (node (lf 57729796874311) (lf 8412634126500250615852) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369789603) (lf 1035953266137808996) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 108862389141536) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 130855843250256) (lf 7158066364012550996100)) (node (lf 11068532865974057410572) (lf 9150359765465805717532) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14027448519) (lf 7822320312737077985344) (lf 14027448519) (lf 14027448519)) (node (lf 7315693645) (lf 891789696731086860) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695889) (lf 16643981323) (lf 1695889) (lf 1695889)) (node (lf 2039991) (lf 126455380754476) (lf 2039991) (lf 2039991)) (node (lf 52232641372183) (lf 8412679177889687191624) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 936836688792256532) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768329) (lf 125351439925259) (lf 18143619768329) (lf 18143619768329)) (node (lf 97926090784102505085681668) (lf 14630649946) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376087631) (lf 1008922872280514644) (lf 6376087631) (lf 6376087631)) (node (lf 3293463) (lf 8560181045397803286550) (lf 3293463) (lf 3293463))) (node (node (lf 53330676293661) (lf 981894675969933336) (lf 53330676293661) (lf 53330676293661)) (node (lf 128107132035209) (lf 963864885774172204) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 1071971068376105040) (lf 15638241477) (lf 15638241477)) (node (lf 3490133) (lf 111061815083046) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 116557292929048) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 7527172387765978988572) (lf 3154468903) (lf 3154468903)) (node (lf 53331750363153) (lf 8265096213702441074752) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040902862) (lf 7453178237092054122508) (lf 16040902862) (lf 16040902862))) (node (node (lf 2214731785) (lf 981890280943468608) (lf 2214731785) (lf 2214731785)) (node (lf 4228309023) (lf 109964048269376) (lf 4228309023) (lf 4228309023)) (node (lf 1794139) (lf 1035937872572366920) (lf 1794139) (lf 1794139)) (node (lf 2105581) (lf 999907975236206612) (lf 2105581) (lf 2105581))) (node (node (lf 14698143899) (lf 1026906483658555416) (lf 14698143899) (lf 14698143899)) (node (lf 125908377182341) (lf 16643981424) (lf 125908377182341) (lf 125908377182341)) (node (lf 1008928926440472734) (lf 1008923971389489238) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162407) (lf 87971265249306) (lf 3162407) (lf 3162407))) (node (node (lf 1008894837821505680) (lf 116555346771992) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 927853687049044106) (lf 94565517049900) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 128108608413863) (lf 882780298318872584) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440993) (lf 104465416306736) (lf 3440993) (lf 3440993)))) (node (node (node (lf 106507) (lf 12214919222) (lf 106507) (lf 106507)) (node (lf 62126769446957) (lf 8265096193911231774748) (lf 62126769446957) (lf 62126769446957)) (node (lf 1008921229322158224) (lf 981890278997311552) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974965) (lf 8781442889593360089100) (lf 974965) (lf 974965))) (node (node (lf 1204243) (lf 981896874993221643) (lf 1204243) (lf 1204243)) (node (lf 1441187618913386528) (lf 125357748158536) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1810525) (lf 963882477557563468) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 7010483406417541988374) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682651) (lf 868376) (lf 121506840682651) (lf 121506840682651)) (node (lf 113812943986883) (lf 8486367059599694495788) (lf 113812943986883) (lf 113812943986883)) (node (lf 141302345490593) (lf 1026940569324912730) (lf 141302345490593) (lf 141302345490593)) (node (lf 3424567) (lf 91270202834976) (lf 3424567) (lf 3424567))) (node (node (lf 1417379) (lf 123152819290136) (lf 1417379) (lf 1417379)) (node (lf 121510062301387) (lf 918834386655871030) (lf 121510062301387) (lf 121510062301387)) (node (lf 66527500755045) (lf 8560009900915381501960) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506539) (lf 107764890763326) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 8781560015069509140550) (lf 1204357)) (node (lf 10994736874783114616842) (lf 10469851164) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1695823) (lf 981884781841825846) (lf 1695823) (lf 1695823)) (node (lf 13355938164705535475754) (lf 8781541966586139164680) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 112711552966797) (lf 15301640203) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307581975) (lf 85769424027676) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 918844282260521032) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 936831191234035732) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279848181766) (lf 1117010363385823239) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 14161633475) (lf 136353669906516) (lf 14161633475) (lf 14161633475)) (node (lf 14832803997) (lf 8486466160781729382484) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 8191210135125922136086) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 954868679756480536) (lf 10671579287) (lf 10671579287)) (node (lf 44535120437257) (lf 7896161321232462676012) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 1117018059967430756) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 8560226086891635212320) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 9059893259) (lf 1409392645) (lf 1409392645)) (node (lf 15906218155) (lf 819740901202378780) (lf 15906218155) (lf 15906218155)) (node (lf 14966972619) (lf 8412616123096857378880) (lf 14966972619) (lf 14966972619)) (node (lf 15906676909) (lf 5903633720499123699724) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302663) (lf 981879282806915083) (lf 1302663) (lf 1302663)) (node (lf 1556650) (lf 105565330604086) (lf 1556650) (lf 1556650)) (node (lf 122609976631495) (lf 9150548940839411433544) (lf 122609976631495) (lf 122609976631495)) (node (lf 1693419988264583272) (lf 11140382740) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1261025489527668744) (lf 136348502524016) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 117111747289283) (lf 15033253984) (lf 117111747289283) (lf 117111747289283)) (node (lf 105784551419033653416149022) (lf 9150611997831264501844) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 8560199059796312801302) (lf 3195163) (lf 3195163))) (node (node (lf 87046200935750735069642768) (lf 109958276907032) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1044945627757707400) (lf 8486484153190006341676) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 61029942616135) (lf 5682227753418909384712) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424599) (lf 127554489745446) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1368199) (lf 126452897726488) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 8265042150715703230492) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298454544) (lf 954868681635692608) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 131407076245678) (lf 7305631306099873546252) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5436088337) (lf 105560230330379) (lf 5436088337) (lf 5436088337)) (node (lf 12953575583) (lf 119859653066816) (lf 12953575583) (lf 12953575583)) (node (lf 12765570287955625001034) (lf 1117002666804592712) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 7449862207) (lf 13959299092) (lf 7449862207) (lf 7449862207))) (node (node (lf 18143888236565) (lf 1116978477548142616) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670170696942895236) (lf 8043600165833586163756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332690051105) (lf 1026938370301657174) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195179) (lf 96767358402586) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453062800) (lf 1008923970718318616) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1679437) (lf 7896071254737473241142) (lf 1679437) (lf 1679437)) (node (lf 135805726941383) (lf 9126969352) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375461) (lf 7674737344151785357360) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1155211) (lf 12885426187) (lf 1155211) (lf 1155211)) (node (lf 11216124826914795126800) (lf 8265105201110486532124) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107603027) (lf 8486511185782886891584) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 7453376395475658784780) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 112159246647372) (lf 1812127763) (lf 1812127763)) (node (lf 12953460897) (lf 136352864600136) (lf 12953460897) (lf 12953460897)) (node (lf 6241869853) (lf 981896876067078220) (lf 6241869853) (lf 6241869853)) (node (lf 3482023) (lf 8191075027137100775446) (lf 3482023) (lf 3482023))) (node (node (lf 120956816408716) (lf 900814488306286616) (lf 120956816408716) (lf 120956816408716)) (node (lf 127008023060679) (lf 7527172396562072010796) (lf 127008023060679) (lf 127008023060679)) (node (lf 1013431976714698912) (lf 119854284488794) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3350935) (lf 8191147090228696973344) (lf 3350935) (lf 3350935))) (node (node (lf 1876141) (lf 1117018059967332376) (lf 1876141) (lf 1876141)) (node (lf 130305886871749) (lf 8412670160794827784246) (lf 130305886871749) (lf 130305886871749)) (node (lf 66527500755017) (lf 7305676339897124077576) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408241) (lf 114361960628286) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 127556637229126) (lf 1335431)) (node (lf 783720904639398026) (lf 7084324429206577840156) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 1008906379606097974) (lf 7449747535) (lf 7449747535)) (node (lf 1941613) (lf 8560226073697495678984) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980976582794) (lf 1106026) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819292327) (lf 105564659515436) (lf 12819292327) (lf 12819292327)) (node (lf 12544308438262509764628) (lf 8265096218100487585864) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 974903) (lf 855768595756695572) (lf 974903) (lf 974903))) (node (node (lf 118209782210711) (lf 1026940570868416602) (lf 118209782210711) (lf 118209782210711)) (node (lf 55530236715075) (lf 126458199326806) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332690034775) (lf 8265123246295321624660) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178773) (lf 7453367393773962166294) (lf 3178773) (lf 3178773))) (node (node (lf 14966579351) (lf 1026926274868150296) (lf 14966579351) (lf 14966579351)) (node (lf 114912455614661) (lf 8486457131592242069548) (lf 114912455614661) (lf 114912455614661)) (node (lf 13134604257418382426180) (lf 136347495825514) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3457357) (lf 130852622024736) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122437) (lf 85770966892568) (lf 1122437) (lf 1122437)) (node (lf 130304007577741) (lf 7896071240443822080028) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 8043699256020504772672) (lf 16040845519) (lf 16040845519)) (node (lf 62129856929895) (lf 7674521151578461880332) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695903) (lf 94565516541963) (lf 1695903) (lf 1695903)) (node (lf 4362575917) (lf 117659958689846) (lf 4362575917) (lf 4362575917)) (node (lf 122609976533143) (lf 9150566955237920948296) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130793) (lf 12751192084) (lf 16712130793) (lf 16712130793))) (node (node (lf 10404368998033136959498) (lf 819740897712504856) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125907840344261) (lf 15301689444) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025162959) (lf 1117009263874359380) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391773) (lf 122055857782806) (lf 3391773) (lf 3391773))) (node (node (lf 106113677910173) (lf 963882476215304216) (lf 106113677910173) (lf 106113677910173)) (node (lf 58829979623499) (lf 1008900881645305900) (lf 58829979623499) (lf 58829979623499)) (node (lf 65427854647335) (lf 7674476113383164837896) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440987) (lf 7453376411968333201450) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205138888510980100) (lf 10470088732) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 8043699236229295472668) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556937) (lf 8412679173491640680512) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856716849) (lf 8560009903114404757516) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456909) (lf 963880280480464968) (lf 11879456909) (lf 11879456909)) (node (lf 1581121) (lf 12885770304) (lf 1581121) (lf 1581121)) (node (lf 12765570287405265141786) (lf 8412670172889455689804) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 210014103650366) (lf 15972810772) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 33537051025429) (lf 13422362648) (lf 33537051025429) (lf 33537051025429)) (node (lf 47834058006599) (lf 819749697698054188) (lf 47834058006599) (lf 47834058006599)) (node (lf 1585320401457348640) (lf 1117010363386036310) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3440941) (lf 7453376403172240179226) (lf 3440941) (lf 3440941))) (node (node (lf 6644097059) (lf 1008926169741606936) (lf 6644097059) (lf 6644097059)) (node (lf 51132458688581) (lf 9150449851752004452406) (lf 51132458688581) (lf 51132458688581)) (node (lf 9076870068535266394310) (lf 6493929528659879837704) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506533) (lf 8781560002974881234992) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1155085) (lf 14227767303) (lf 1155085) (lf 1155085)) (node (lf 106114751766673) (lf 8265123215508996046876) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107586627) (lf 1026926275271098432) (lf 6107586627) (lf 6107586627)) (node (lf 679987) (lf 111060070252556) (lf 679987) (lf 679987))) (node (node (lf 115459056910483) (lf 116555346771979) (lf 115459056910483) (lf 115459056910483)) (node (lf 1153027620231053472) (lf 125358016593996) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6241820749) (lf 1008918474234003532) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 91269531746326) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 981879282806915096) (lf 4228128799) (lf 4228128799)) (node (lf 8486430125394151096454) (lf 8265042159511796252716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1153045214430625952) (lf 1026943867859796064) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3473729) (lf 104464342564896) (lf 3473729) (lf 3473729))) (node (node (lf 10847144907794593103878) (lf 136347495825432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323589) (lf 9150539923744552026166) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528037642313) (lf 96766150443016) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539313) (lf 7674737355146901635140) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 8781560013969997512772) (lf 286725)) (node (lf 1035923583015338118) (lf 112160655638556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 963870382929657910) (lf 130305886822541) (lf 130305886822541)) (node (lf 136355080093924) (lf 7453367386077380771848) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81000834017453136398098442) (lf 14630469639) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 105564995960976) (lf 8412724189696705167388) (lf 105564995960976) (lf 105564995960976)) (node (lf 14295916691) (lf 105560633327680) (lf 14295916691) (lf 14295916691)) (node (lf 16510632146) (lf 8781587004781436207116) (lf 16510632146) (lf 16510632146))) (node (node (lf 10182981044251920580612) (lf 981902375571374166) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13356277955) (lf 117661971955796) (lf 13356277955) (lf 13356277955)) (node (lf 14832853205) (lf 1035940071595622476) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 8191147084731138834454) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 1116987273641295896) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 7896125292435443646508) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181459491) (lf 1117015860944126048) (lf 7181459491) (lf 7181459491)) (node (lf 3162439) (lf 8560172043696106668064) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 3359103) (lf 8781650089261079969866) (lf 1335443)) (node (lf 11068532865974057410602) (lf 8264916049926136627228) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7449731143) (lf 1116992771199942710) (lf 7449731143) (lf 7449731143)) (node (lf 7584194661) (lf 747674506507747340) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187975) (lf 1138800) (lf 1187975) (lf 1187975)) (node (lf 105015642742935) (lf 119858310889516) (lf 105015642742935) (lf 105015642742935)) (node (lf 120960574963908) (lf 9150539933640156676168) (lf 120960574963908) (lf 120960574963908)) (node (lf 16712130775) (lf 855771894291628052) (lf 16712130775) (lf 16712130775))) (node (node (lf 7896026205551422750854) (lf 123154362876000) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 55531042054213) (lf 125358956118106) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338127) (lf 9150566961834990714964) (lf 6510338127) (lf 6510338127)) (node (lf 3211543) (lf 7674737329858134196246) (lf 3211543) (lf 3211543))) (node (node (lf 53328528793625) (lf 918844280247222296) (lf 53328528793625) (lf 53328528793625)) (node (lf 128107132035269) (lf 8265105209906579554348) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369789637) (lf 999887086058979360) (lf 15369789637) (lf 15369789637)) (node (lf 3391829) (lf 104464745218086) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1105927) (lf 94567060045848) (lf 1105927) (lf 1105927)) (node (lf 3288719399) (lf 864776897476165660) (lf 3288719399) (lf 3288719399)) (node (lf 62127843418185) (lf 9150503900445091135552) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449960527) (lf 6272586616372495335436) (lf 7449960527) (lf 7449960527))) (node (node (lf 2214731789) (lf 100063074762763) (lf 2214731789) (lf 2214731789)) (node (lf 4362592311) (lf 12214681654) (lf 4362592311) (lf 4362592311)) (node (lf 1108003719927611542) (lf 1026930673317609544) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 892989) (lf 909835981346619412) (lf 892989) (lf 892989))) (node (node (lf 120407060603027) (lf 963856087935844376) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377247941) (lf 136354877866086) (lf 125908377247941) (lf 125908377247941)) (node (lf 8265145767599913156766) (lf 981902373625217110) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244321) (lf 6125039693076896153626) (lf 3244321) (lf 3244321))) (node (node (lf 123708011454621) (lf 1117004865827602456) (lf 123708011454621) (lf 123708011454621)) (node (lf 120410282221763) (lf 9150611975841031946284) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407277777063) (lf 747672307484491784) (lf 131407277777063) (lf 131407277777063)) (node (lf 3318163) (lf 127554758180906) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109960827576454) (lf 85769423388683) (lf 109960827576454) (lf 109960827576454)) (node (lf 35737416622125) (lf 918820093407363100) (lf 35737416622125) (lf 35737416622125)) (node (lf 8265082710607389065360) (lf 8265123235300205346880) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510992432) (lf 7674638245168773726220) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879587985) (lf 109958276907019) (lf 11879587985) (lf 11879587985)) (node (lf 1441187619047702560) (lf 117661166649416) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 999920078253801626) (lf 8043744298613848326220) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3187075) (lf 7305604289999667413014) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280076) (lf 15033171992) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821732469624815622) (lf 8043645201829859950636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025212065) (lf 9150593986731289870426) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309873) (lf 127553684439066) (lf 3309873) (lf 3309873))) (node (node (lf 1859747) (lf 1026943867054456856) (lf 1859747) (lf 1859747)) (node (lf 100344827939109294114947084) (lf 8265060179407863906358) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870067985174806694) (lf 5903651732698609958920) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391851) (lf 130853695766576) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 122058944790596) (lf 77978150488493595035746308)) (node (lf 58826892337187) (lf 123155772080156) (lf 58826892337187) (lf 58826892337187)) (node (lf 8707854109071898132620) (lf 8412697182392592056374) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136355080077512) (lf 7674737322161552801800) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 95118293049477) (lf 15033491552) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 9150593952646429409308) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 8043699260418551283784) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 8781650055176219508748) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 117654858416139) (lf 47832447000599) (lf 47832447000599)) (node (lf 13624729795) (lf 126458065109076) (lf 13624729795) (lf 13624729795)) (node (lf 15101305037) (lf 1117004865827897420) (lf 15101305037) (lf 15101305037)) (node (lf 3293453) (lf 7453340372176197894166) (lf 3293453) (lf 3293453))) (node (node (lf 10805829783) (lf 100062672109592) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453641) (lf 918828889097732140) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007363) (lf 9150621013826612281444) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 8781541979780278698016) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 3473791) (lf 127558247841886) (lf 872488965)) (node (lf 11879686315) (lf 7084369465202851627036) (lf 11879686315) (lf 11879686315)) (node (lf 14966989007) (lf 7896107289032050409536) (lf 14966989007) (lf 14966989007)) (node (lf 7315693613) (lf 909804095509004300) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302667) (lf 954857688062918700) (lf 1302667) (lf 1302667)) (node (lf 2040001) (lf 11543593004) (lf 2040001) (lf 2040001)) (node (lf 12618104422856248672326) (lf 8486466154184659615816) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577650871) (lf 10737680404) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619751945) (lf 125351842578443) (lf 18143619751945) (lf 18143619751945)) (node (lf 112713432342723) (lf 136354072559706) (lf 112713432342723) (lf 112713432342723)) (node (lf 6376087583) (lf 9150593983432754987092) (lf 6376087583) (lf 6376087583)) (node (lf 3326231) (lf 7674755344256643710998) (lf 3326231) (lf 3326231))) (node (node (lf 53328528744465) (lf 1008916274136809496) (lf 53328528744465) (lf 53328528744465)) (node (lf 1044949476249747652) (lf 9150548925446248644652) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906676933) (lf 14899126366) (lf 15906676933) (lf 15906676933)) (node (lf 3539285) (lf 8781559997477323096102) (lf 3539285) (lf 3539285)))) (node (node (node (lf 581639) (lf 117656804573208) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 7822320292945868685340) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192721) (lf 8412670166292385923136) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040902830) (lf 84671790792716) (lf 16040902830) (lf 16040902830))) (node (node (lf 3288473609) (lf 981890277923356683) (lf 3288473609) (lf 3288473609)) (node (lf 11732417495893667069982) (lf 112163071557696) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 52233044189259) (lf 1035937872975020104) (lf 52233044189259) (lf 52233044189259)) (node (lf 2105565) (lf 1071965570347876372) (lf 2105565) (lf 2105565))) (node (node (lf 14698111123) (lf 1035913683047514136) (lf 14698111123) (lf 14698111123)) (node (lf 8412670172896167502018) (lf 7527091331768779194412) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1004422578034032798) (lf 1008923971792142422) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3227943) (lf 7305658335394219212826) (lf 3227943) (lf 3227943))) (node (node (lf 1008911880453079196) (lf 116555749425176) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 981897982156300426) (lf 1116987273641803820) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131407143526599) (lf 891787497707831304) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490145) (lf 8191210149419573297200) (lf 3490145) (lf 3490145)))) (node (node (node (lf 221195) (lf 12214255627) (lf 221195) (lf 221195)) (node (lf 62125695672337) (lf 8486457122796149047324) (lf 62125695672337) (lf 62125695672337)) (node (lf 1008921229187940496) (lf 981890279399964736) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958547) (lf 7453340366678639755276) (lf 958547) (lf 958547))) (node (node (lf 1543675923) (lf 1008918473160097803) (lf 1543675923) (lf 1543675923)) (node (lf 12953575601) (lf 126457259802696) (lf 12953575601) (lf 12953575601)) (node (lf 6510321755) (lf 9150548943038434689100) (lf 6510321755) (lf 6510321755)) (node (lf 3318163) (lf 7305631311597431685142) (lf 3318163) (lf 3318163))) (node (node (lf 87971467575436) (lf 917528) (lf 87971467575436) (lf 87971467575436)) (node (lf 118210990497987) (lf 864785693569187884) (lf 118210990497987) (lf 118210990497987)) (node (lf 123709890896033) (lf 9150612001129799385178) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309885) (lf 7305703374689027883040) (lf 3309885) (lf 3309885))) (node (node (lf 15369347235) (lf 1117015860944044056) (lf 15369347235) (lf 15369347235)) (node (lf 130306155323595) (lf 9150503894947532996662) (lf 130306155323595) (lf 130306155323595)) (node (lf 57731273498697) (lf 6272640657369000624136) (lf 57731273498697) (lf 57731273498697)) (node (lf 3285391) (lf 7453376422963449479230) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 114362497499206) (lf 1335429)) (node (lf 11745468587) (lf 10469900316) (lf 11745468587) (lf 11745468587)) (node (lf 5436465227) (lf 9150566945342316298294) (lf 5436465227) (lf 5436465227)) (node (lf 13355938164705535279146) (lf 7674755336560062316552) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 6346382602072256233604) (lf 15301959780) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437260579116744491030) (lf 1116978477548781596) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12544308438262509879364) (lf 9150503904843137646664) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121147447) (lf 10066509844) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279781031942) (lf 1117010364392734806) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235375299) (lf 119861129461846) (lf 15235375299) (lf 15235375299)) (node (lf 14832738461) (lf 963886875604074580) (lf 14832738461) (lf 14832738461)) (node (lf 3260687) (lf 8560145016600784257046) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 963875879145439256) (lf 12819095707) (lf 12819095707)) (node (lf 57729259970569) (lf 8043735273822407524396) (lf 57729259970569) (lf 57729259970569)) (node (lf 107598678076773038304280644) (lf 126451354255462) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342667) (lf 8781587015776552484896) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 117656804573195) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 819740901605031964) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 900825485704495168) (lf 16040714443) (lf 16040714443)) (node (lf 15906480301) (lf 6493929530858903093260) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433735) (lf 1026915282100977708) (lf 1433735) (lf 1433735)) (node (lf 1556634) (lf 109963377180726) (lf 1556634) (lf 1556634)) (node (lf 122609976631447) (lf 8265123239698251857992) (lf 122609976631447) (lf 122609976631447)) (node (lf 1693419988264583272) (lf 11408850964) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1269787) (lf 136348770959472) (lf 1269787) (lf 1269787)) (node (lf 125907840311491) (lf 15033303136) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025195735) (lf 1035944469642133588) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277083) (lf 114359276273686) (lf 3277083) (lf 3277083))) (node (node (lf 87046201075363972919820304) (lf 109958679560216) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1044949476249747592) (lf 981879283881033772) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 61029942616103) (lf 5903588682303826657288) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490135) (lf 130853024677926) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1630343) (lf 9060614168) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 900805694897848348) (lf 12819243183) (lf 12819243183)) (node (lf 114912858317001) (lf 9150539929242110165056) (lf 114912858317001) (lf 114912858317001)) (node (lf 131407076245678) (lf 7453205258689818394636) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5436219409) (lf 105560632983563) (lf 5436219409) (lf 5436219409)) (node (lf 12819292335) (lf 123158187999296) (lf 12819292335) (lf 12819292335)) (node (lf 12765570287955625000986) (lf 1117002666804641864) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 210014640652382) (lf 1044949469739221012) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143888236557) (lf 11543085080) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172895966150788) (lf 8264961094718503436332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332689952801) (lf 9150611998930776129622) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309867) (lf 104463939911706) (lf 3309867) (lf 3309867))) (node (node (lf 1335331) (lf 117654858416152) (lf 1335331) (lf 1335331)) (node (lf 44535388921925) (lf 8265006136212335362102) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941351) (lf 1071931485487005704) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391845) (lf 108863462883376) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1269899) (lf 13422878792) (lf 1269899) (lf 1269899)) (node (lf 91882494649641645491191824) (lf 963856089278496796) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5704933443) (lf 1008911876761583680) (lf 5704933443) (lf 5704933443)) (node (lf 974899) (lf 7674737324360576057356) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 112157702848523) (lf 10403111059) (lf 10403111059)) (node (lf 17248559281) (lf 116561923440716) (lf 17248559281) (lf 17248559281)) (node (lf 6510321749) (lf 981896876469731404) (lf 6510321749) (lf 6510321749)) (node (lf 3514795) (lf 8560009908611962896406) (lf 3514795) (lf 3514795))) (node (node (lf 120957017759884) (lf 918828887084204056) (lf 120957017759884) (lf 120957017759884)) (node (lf 127008023044291) (lf 7822320301741961707564) (lf 127008023044291) (lf 127008023044291)) (node (lf 1153045214564941984) (lf 1117012562409242714) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375425) (lf 8560081971703559094304) (lf 3375425) (lf 3375425))) (node (node (lf 1876101) (lf 126451354222616) (lf 1876101) (lf 1876101)) (node (lf 112713566560397) (lf 8486457137089800208438) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642341) (lf 7674611221371986198536) (lf 66528037642341) (lf 66528037642341)) (node (lf 3441009) (lf 122058542137406) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1597575) (lf 3441021) (lf 130855172161606) (lf 1597575)) (node (lf 1417261) (lf 7527046286976412385308) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 8486529194683838267446) (lf 5302214727) (lf 5302214727)) (node (lf 7584194667) (lf 122054918258696) (lf 7584194667) (lf 7584194667))) (node (node (lf 7527046286980775231620) (lf 868363) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819292311) (lf 109962706092076) (lf 12819292311) (lf 12819292311)) (node (lf 121510330785989) (lf 8412670170690432434248) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986798679) (lf 891797393312530452) (lf 7986798679) (lf 7986798679))) (node (node (lf 819742003734659206) (lf 1026940568519524363) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 46734412128323) (lf 14362165334) (lf 46734412128323) (lf 46734412128323)) (node (lf 6510338139) (lf 8412697198885266473044) (lf 6510338139) (lf 6510338139)) (node (lf 3195157) (lf 7674728322658879438870) (lf 3195157) (lf 3195157))) (node (node (lf 14966841503) (lf 1035933474257109016) (lf 14966841503) (lf 14966841503)) (node (lf 110514274869385) (lf 954857686116761644) (lf 110514274869385) (lf 110514274869385)) (node (lf 13134604257418583777348) (lf 9127763976) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3178833) (lf 8560289137286418513952) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221568645) (lf 196615) (lf 13221568645) (lf 13221568645)) (node (lf 15906218125) (lf 8043645193033766928412) (lf 15906218125) (lf 15906218125)) (node (lf 1712209) (lf 8265060184905422045248) (lf 1712209) (lf 1712209)) (node (lf 7584211051) (lf 82472767504396) (lf 7584211051) (lf 7584211051))) (node (node (lf 1695919) (lf 1008906381149601846) (lf 1695919) (lf 1695919)) (node (lf 4362575901) (lf 119858981978166) (lf 4362575901) (lf 4362575901)) (node (lf 135804116066455) (lf 1008916274808094792) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249018089) (lf 1044939574134423572) (lf 17249018089) (lf 17249018089))) (node (node (lf 87421711769747) (lf 864776894657298456) (lf 87421711769747) (lf 87421711769747)) (node (lf 112713432342661) (lf 15301738596) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025162911) (lf 1117009263874408532) (lf 123710025162911) (lf 123710025162911)) (node (lf 3490077) (lf 127553416003606) (lf 3490077) (lf 3490077))) (node (node (lf 123705863954589) (lf 1008918473160097816) (lf 123705863954589) (lf 123705863954589)) (node (lf 58829979639883) (lf 1008900882047959084) (lf 58829979639883) (lf 58829979639883)) (node (lf 108203214782563847118798886) (lf 76974940848136) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473755) (lf 7674737340853250474026) (lf 3473755) (lf 3473755)))) (node (node (node (lf 79174032212100) (lf 10469212171) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226791) (lf 8265060165114212745244) (lf 12819226791) (lf 12819226791)) (node (lf 114912724066449) (lf 8486466149786613104704) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129722695761) (lf 91268860657676) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14026940557) (lf 981894678989979720) (lf 14026940557) (lf 14026940557)) (node (lf 35738356260913) (lf 12885819456) (lf 35738356260913) (lf 35738356260913)) (node (lf 122610245066907) (lf 8486457149184428113996) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249018081) (lf 1071978764487606292) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888187405) (lf 13690830872) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630151028807) (lf 9150404810258172526636) (lf 56630151028807) (lf 56630151028807)) (node (lf 12986944728738600452128) (lf 8412724223781565628506) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457325) (lf 7674737332057157451802) (lf 3457325) (lf 3457325))) (node (node (lf 3422904355) (lf 1026940568519524376) (lf 3422904355) (lf 3422904355)) (node (lf 42336231399437) (lf 7527172402059630149686) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266394278) (lf 7674521149379438624776) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539301) (lf 114361021104176) (lf 3539301) (lf 3539301)))) (node (node (node (lf 42334217805837) (lf 14228185172) (lf 42334217805837) (lf 42334217805837)) (node (lf 864788446912544912) (lf 8412697168098940895260) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107586579) (lf 1026926275673751616) (lf 6107586579) (lf 6107586579)) (node (lf 13651122103079349665842) (lf 8191264172823892541452) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 46730922074131) (lf 116557561544788) (lf 46730922074131) (lf 46730922074131)) (node (lf 1597507) (lf 126457528238156) (lf 1597507) (lf 1597507)) (node (lf 6241820701) (lf 9150593979034708475980) (lf 6241820701) (lf 6241820701)) (node (lf 3227913) (lf 93468555034646) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 1008900880973791256) (lf 6375612447) (lf 6375612447)) (node (lf 8486466154191170060422) (lf 900814490588217388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859683) (lf 9150612004428334268512) (lf 1859683) (lf 1859683)) (node (lf 3506497) (lf 8560145022098342395936) (lf 3506497) (lf 3506497))) (node (node (lf 10847144912193109417990) (lf 94568469331996) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724033677) (lf 8043744286519220420662) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835916005) (lf 8560081958509419560968) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359091) (lf 108864805060676) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 548869) (lf 3408249) (lf 114362363281476) (lf 548869)) (node (lf 1035927981061849222) (lf 116558702215196) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898132676) (lf 963870383332311094) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108541542600) (lf 7674728314962298044424) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95118293082253) (lf 14630838362) (lf 95118293082253) (lf 95118293082253)) (node (lf 105564995944592) (lf 8486511165991677591580) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698602707) (lf 1116998268758081600) (lf 14698602707) (lf 14698602707)) (node (lf 991349) (lf 122055186694156) (lf 991349) (lf 991349))) (node (node (lf 10182981046451145187332) (lf 1008923973335646294) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 13624713411) (lf 119860995244116) (lf 13624713411) (lf 13624713411)) (node (lf 14832853197) (lf 1035940071998275660) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 8560081966206000955414) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 900819985864507416) (lf 6375596055) (lf 6375596055)) (node (lf 57729259987013) (lf 8043699245025388494892) (lf 57729259987013) (lf 57729259987013)) (node (lf 15504023779) (lf 1117015860944175200) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 8781532972581023940640) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 3383707) (lf 122059750096976) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 8486276978811053899804) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449862223) (lf 1116992771199991862) (lf 7449862223) (lf 7449862223)) (node (lf 7584194637) (lf 855760899175251980) (lf 7584194637) (lf 7584194637))) (node (node (lf 1302673) (lf 16643981319) (lf 1302673) (lf 1302673)) (node (lf 1107989974220062870) (lf 123156845821996) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14765695172) (lf 8043744296414825070664) (lf 14765695172) (lf 14765695172)) (node (lf 16712130743) (lf 891800691847462932) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619768341) (lf 123152416636939) (lf 18143619768341) (lf 18143619768341)) (node (lf 55531042086981) (lf 126458467762266) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338079) (lf 8412724220483030745172) (lf 6510338079) (lf 6510338079)) (node (lf 3227927) (lf 108861718052886) (lf 3227927) (lf 3227927))) (node (node (lf 35736342732825) (lf 954873077803057176) (lf 35736342732825) (lf 35736342732825)) (node (lf 114912455598217) (lf 8412679162496524402732) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307766132933) (lf 999910175803162698) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424597) (lf 7674737338654227218470) (lf 3424597) (lf 3424597)))) (node (node (node (lf 73735) (lf 105562176487448) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 864776897878818844) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192781) (lf 7896161332227578953792) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927759) (lf 7010456379322219577356) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473613) (lf 963875882433953856) (lf 3288473613) (lf 3288473613)) (node (lf 4362592287) (lf 12214730806) (lf 4362592287) (lf 4362592287)) (node (lf 1108007568553853078) (lf 1026930673720262728) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 761917) (lf 936857579513495572) (lf 761917) (lf 761917))) (node (node (lf 14698127515) (lf 981870486713761816) (lf 14698127515) (lf 14698127515)) (node (lf 117111747289221) (lf 917610) (lf 117111747289221) (lf 117111747289221)) (node (lf 1008928926708973726) (lf 981902374027870294) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3277089) (lf 7010483408616565243930) (lf 3277089) (lf 3277089))) (node (node (lf 123708011454609) (lf 981901273039798296) (lf 123708011454609) (lf 123708011454609)) (node (lf 120410416439491) (lf 1035922479409578028) (lf 120410416439491) (lf 120410416439491)) (node (lf 135805324288199) (lf 765686706262409224) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375457) (lf 130853293113386) (lf 3375457) (lf 3375457)))) (node (node (node (lf 109960827576452) (lf 11543085063) (lf 109960827576452) (lf 109960827576452)) (node (lf 62125695688749) (lf 9150503880653881835548) (lf 62125695688749) (lf 62125695688749)) (node (lf 941365585509941392) (lf 8412697187890150195264) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13577312605488510795824) (lf 96766418878476) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14027071633) (lf 1117002666804314119) (lf 14027071633) (lf 14027071633)) (node (lf 11806208975238779502624) (lf 119860189937736) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 990912328639266970) (lf 8265105227498765598796) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195139) (lf 84672461881366) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663780156267462668) (lf 15301640216) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98531217821735768226848774) (lf 8265006130714777223212) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 141302345490641) (lf 8486529214475047567450) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277107) (lf 130852219371546) (lf 3277107) (lf 3277107))) (node (node (lf 11476983971) (lf 1035951066443415576) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939107644646129676) (lf 8412634131997808754742) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 7674566185375712411656) (lf 1908841) (lf 1908841)) (node (lf 3441003) (lf 8781650074967428808752) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 127556503011396) (lf 1106053)) (node (lf 10994466657705893576714) (lf 125354795368476) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854107422429315212) (lf 8486484158687564480566) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 61030076604459) (lf 108860778528776) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112710479093893) (lf 15301640199) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638307680295) (lf 1026906484061798428) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698569875) (lf 8265060189303468556360) (lf 14698569875) (lf 14698569875)) (node (lf 991351) (lf 8781695091172493295628) (lf 991351) (lf 991351))) (node (node (lf 84022336846697872777953286) (lf 117656804786262) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14161600707) (lf 14227947604) (lf 14161600707) (lf 14161600707)) (node (lf 15101304989) (lf 8043744303011894837332) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 7674701301061115166742) (lf 3162383) (lf 3162383))) (node (node (lf 12819112095) (lf 1116992771199516696) (lf 12819112095) (lf 12819112095)) (node (lf 57729259986953) (lf 918828889500385324) (lf 57729259986953) (lf 57729259986953)) (node (lf 15504007331) (lf 125351842627684) (lf 15504007331) (lf 15504007331)) (node (lf 3490121) (lf 111061412429856) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 130856782774366) (lf 1409359877)) (node (lf 97318390292621) (lf 7379517370382741323804) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 8043681241621995257920) (lf 16040730831) (lf 16040730831)) (node (lf 7315497005) (lf 936825693675880460) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433739) (lf 963864887317676076) (lf 1433739) (lf 1433739)) (node (lf 16644571318) (lf 11543642156) (lf 16644571318) (lf 16644571318)) (node (lf 12618104422856248672278) (lf 963880278534307912) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1117028512710705334) (lf 1044923081459761172) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1261025489527685140) (lf 1117019159478976519) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 117111478853827) (lf 125359358771296) (lf 117111478853827) (lf 117111478853827)) (node (lf 6376054863) (lf 1026937270387376212) (lf 6376054863) (lf 6376054863)) (node (lf 3490073) (lf 111060741341206) (lf 3490073) (lf 3490073))) (node (node (lf 53330676293657) (lf 1026930672914726936) (lf 53330676293657) (lf 53330676293657)) (node (lf 936859236700815496) (lf 8265123224305089069100) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1062977070778040516) (lf 15570215016) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3359063) (lf 114360350015526) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122439) (lf 123154362794008) (lf 1122439) (lf 1122439)) (node (lf 7449600047) (lf 7896107269240841109532) (lf 7449600047) (lf 7449600047)) (node (lf 101553310987325458780586000) (lf 8486457142587358347328) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 131407076245678) (lf 6125039685380314759180) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5435957257) (lf 1008911876090232843) (lf 5435957257) (lf 5435957257)) (node (lf 12953575607) (lf 116561118134336) (lf 12953575607) (lf 12953575607)) (node (lf 51133398212635) (lf 9150620998433449492552) (lf 51133398212635) (lf 51133398212635)) (node (lf 1941725) (lf 936859778536783892) (lf 1941725) (lf 1941725))) (node (node (lf 8043492070650799079562) (lf 85769020735512) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7822338331541218279556) (lf 7822239236948668891180) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843297) (lf 9150593984532266614870) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 93468823470106) (lf 3309863) (lf 3309863))) (node (node (lf 8265006124671624773776) (lf 1117009263874179096) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 981896882577490058) (lf 1116987273641852972) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407143526567) (lf 909801896485748744) (lf 131407143526567) (lf 131407143526567)) (node (lf 3514795) (lf 7305793455477668479024) (lf 3514795) (lf 3514795)))) (node (node (node (lf 352267) (lf 12885426183) (lf 352267) (lf 352267)) (node (lf 62126769446929) (lf 954848890023739420) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728595) (lf 9150566950839874437184) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 7674701295563557027852) (lf 958515) (lf 958515))) (node (node (lf 1812111379) (lf 112157300195339) (lf 1812111379) (lf 1812111379)) (node (lf 12953575585) (lf 13422641224) (lf 12953575585) (lf 12953575585)) (node (lf 6241869909) (lf 8265123241897275113548) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 7674566193072293806102) (lf 3350935) (lf 3350935))) (node (node (lf 120957017759898) (lf 16643981336) (lf 120957017759898) (lf 120957017759898)) (node (lf 127007083520195) (lf 864785693971841068) (lf 127007083520195) (lf 127007083520195)) (node (lf 141302345375905) (lf 1035947768177016922) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244351) (lf 7674638256163890004000) (lf 3244351) (lf 3244351))) (node (node (lf 1876131) (lf 125351439925272) (lf 1876131) (lf 1876131)) (node (lf 114912724082829) (lf 8043735279319965663286) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642343) (lf 91268592222216) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342703) (lf 7674737351848366751806) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 8560226107782356140102) (lf 1597573)) (node (lf 11611234467) (lf 136349911810076) (lf 11611234467) (lf 11611234467)) (node (lf 5436465223) (lf 8412724203990356328502) (lf 5436465223) (lf 5436465223)) (node (lf 13355929156955920744490) (lf 111059801817096) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 7526974222789667537028) (lf 15436144742) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11437512784544503578646) (lf 1116978477548830748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544308438262509879316) (lf 7896161336625625464904) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 974951) (lf 1071939182068416532) (lf 974951) (lf 974951))) (node (node (lf 118208171532435) (lf 1008926169741606923) (lf 118208171532435) (lf 118208171532435)) (node (lf 8338874188302428700867) (lf 123159664394326) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8265136760400524181660) (lf 963886876006727764) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293455) (lf 8781505945485701529622) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 981890277923356696) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874249) (lf 8265096202707324796972) (lf 57729796874249) (lf 57729796874249)) (node (lf 13134604257418583777378) (lf 1117019159479009382) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3375437) (lf 122056528871456) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630683653) (lf 123154362793995) (lf 4630683653) (lf 4630683653)) (node (lf 11879686285) (lf 9150404801462079504412) (lf 11879686285) (lf 11879686285)) (node (lf 14966972615) (lf 900825486107148352) (lf 14966972615) (lf 14966972615)) (node (lf 130307430383788) (lf 7231799293808627335180) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1695879) (lf 1026915279751708683) (lf 1695879) (lf 1695879)) (node (lf 12752076954) (lf 112162400469046) (lf 12752076954) (lf 12752076954)) (node (lf 118211661586583) (lf 981894677043822664) (lf 118211661586583) (lf 118211661586583)) (node (lf 206716307161204) (lf 11811553300) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10404098780955983101962) (lf 10469212184) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 125908377182403) (lf 136354475212896) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025195727) (lf 1035944470044786772) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293467) (lf 8560226081394077073430) (lf 3293467) (lf 3293467))) (node (node (lf 87046201075363972919787536) (lf 1117002666804314136) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1044949476249731208) (lf 981879284283686956) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 57731273252903) (lf 7231754255613330292744) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359067) (lf 7305703380186586021930) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9739988966106397196292) (lf 7516389387) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745452199) (lf 9150485866255372320796) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 8043744292016778559552) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913489) (lf 7674566187574735667212) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731940489) (lf 918844284206678088) (lf 9731940489) (lf 9731940489)) (node (lf 12819292319) (lf 125357211287616) (lf 12819292319) (lf 12819292319)) (node (lf 12765570287955624935450) (lf 8043735291414593568844) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 210014640652350) (lf 14898937876) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 33537319477275) (lf 12214255640) (lf 33537319477275) (lf 33537319477275)) (node (lf 8412670172896167501956) (lf 8412535047308448284716) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 53332555735073) (lf 117655261233238) (lf 53332555735073) (lf 53332555735073)) (node (lf 3375405) (lf 7305793443383040573466) (lf 3375405) (lf 3375405))) (node (node (lf 2886000675) (lf 117655261069336) (lf 2886000675) (lf 2886000675)) (node (lf 51132727140427) (lf 864791191127326774) (lf 51132727140427) (lf 51132727140427)) (node (lf 131407143297191) (lf 6124994647185017716744) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424613) (lf 8191246178216592326704) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1400971) (lf 13690830855) (lf 1400971) (lf 1400971)) (node (lf 11216124835161333678096) (lf 963856089681149980) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107619411) (lf 1008911877164236864) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 108861046964236) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 963886877550231636) (lf 14161207443) (lf 14161207443)) (node (lf 17248559265) (lf 119860458373196) (lf 17248559265) (lf 17248559265)) (node (lf 6510321741) (lf 9150566957436944203852) (lf 6510321741) (lf 6510321741)) (node (lf 3383707) (lf 8781370837496880168982) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 954857684640038936) (lf 2214846491) (lf 2214846491)) (node (lf 127008023109831) (lf 7896107278036934131756) (lf 127008023109831) (lf 127008023109831)) (node (lf 9445746397716005126304) (lf 1117012562409291866) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3408193) (lf 8781442900588476366880) (lf 3408193) (lf 3408193))) (node (node (lf 125355869618308) (lf 7517061144) (lf 125355869618308) (lf 125355869618308)) (node (lf 130305886871693) (lf 954863183674900534) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129454227529) (lf 93467615510536) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457393) (lf 127556100358206) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 122059347443786) (lf 1204363)) (node (lf 33538393350187) (lf 7822194192156302082076) (lf 33538393350187) (lf 33538393350187)) (node (lf 6375989323) (lf 1026920777712959542) (lf 6375989323) (lf 6375989323)) (node (lf 7315742821) (lf 127552476479496) (lf 7315742821) (lf 7315742821))) (node (node (lf 253969) (lf 917511) (lf 253969) (lf 253969)) (node (lf 16577454263) (lf 112161729380396) (lf 16577454263) (lf 16577454263)) (node (lf 120960574963908) (lf 8486457146985404858440) (lf 120960574963908) (lf 120960574963908)) (node (lf 7986798647) (lf 10334978068) (lf 7986798647) (lf 7986798647))) (node (node (lf 963857191810515078) (lf 119853881704459) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 55531042021443) (lf 14362214486) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690001999) (lf 8486484175180238897236) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227925) (lf 107762206408726) (lf 3227925) (lf 3227925))) (node (node (lf 8191210140627843104918) (lf 105560230330392) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107132035271) (lf 954857686519414828) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307766132963) (lf 999876090942701580) (lf 130307766132963) (lf 130307766132963)) (node (lf 3211601) (lf 8781650066171335786528) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1155205) (lf 1105944) (lf 1155205) (lf 1155205)) (node (lf 1062946280693907596) (lf 8265006121918684200988) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750412361) (lf 8412634137495366893632) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211047) (lf 8191029985643268849676) (lf 7584211047) (lf 7584211047))) (node (node (lf 7600842271574581133446) (lf 1008906378532012043) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4094009373) (lf 123157516910646) (lf 4094009373) (lf 4094009373)) (node (lf 1108007568553951430) (lf 1008916275210747976) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140754200477928) (lf 909834881834975252) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10671595675) (lf 900805692213133336) (lf 10671595675) (lf 10671595675)) (node (lf 125908377215173) (lf 136354743648356) (lf 125908377215173) (lf 125908377215173)) (node (lf 122610245099727) (lf 8265123247394833252438) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522845) (lf 130851950936086) (lf 3522845) (lf 3522845))) (node (node (lf 123708011454623) (lf 1026932871938015256) (lf 123708011454623) (lf 123708011454623)) (node (lf 99739700883462732043010058) (lf 9150593961442522431532) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608643271) (lf 8781280757807751200776) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490139) (lf 108863060230186) (lf 3490139) (lf 3490139)))) (node (node (node (lf 900799099506311300) (lf 10470121500) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452263) (lf 8412634117704157593628) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556881) (lf 963875880487796800) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722695729) (lf 8191102043237306908684) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10805715081) (lf 1008916276754251848) (lf 10805715081) (lf 10805715081)) (node (lf 35738356162593) (lf 136352327729216) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245001371) (lf 954875278302806092) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249018049) (lf 1071984262045827092) (lf 17249018049) (lf 17249018049))) (node (node (lf 33537319477269) (lf 14227767320) (lf 33537319477269) (lf 33537319477269)) (node (lf 56630687899719) (lf 7527136367765052981292) (lf 56630687899719) (lf 56630687899719)) (node (lf 1585320401457250336) (lf 8486511200076538052698) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522861) (lf 111061009776666) (lf 3522861) (lf 3522861))) (node (node (lf 10699552943005631823907) (lf 119853881704472) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 59928820162629) (lf 8043681236124437119030) (lf 59928820162629) (lf 59928820162629)) (node (lf 8781695141208057757862) (lf 82472499068936) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359079) (lf 8781587024572645507120) (lf 3359079) (lf 3359079)))) (node (node (node (lf 80999653353768227677749252) (lf 14227767307) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105564995961004) (lf 981870487788011548) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430150867) (lf 9150611986836148224064) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 8781559983183671934988) (lf 2023651) (lf 2023651))) (node (node (lf 46731190542357) (lf 116557293158484) (lf 46731190542357) (lf 46731190542357)) (node (lf 4765294659) (lf 13691076684) (lf 4765294659) (lf 4765294659)) (node (lf 6241755165) (lf 1026932872340865100) (lf 6241755165) (lf 6241755165)) (node (lf 3260681) (lf 7010555464011580047382) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 1026915279751708696) (lf 2080595991) (lf 2080595991)) (node (lf 8486466157489772093574) (lf 900814490990870572) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6913040483) (lf 1035951066711900256) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 7305793446681575456800) (lf 3522881) (lf 3522881))) (node (node (lf 127005875298467) (lf 100066027552796) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301325) (lf 8265105215404137693238) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108608659657) (lf 104462731952136) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391859) (lf 8191246189211708604484) (lf 3391859) (lf 3391859)))))))
set_option maxRecDepth 524288 in
private def p33326 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c22388c7110105019e01e80668e431fb43905191886a45fa8c7c7850df146363fd918b8f021dfc17547338e661e1a3c9c8150f25462603b8251017d0f3603c83cc8e4f0284393811087a301e41e851879686190c5a340f3830201b40795185815602f41405183887645fa3f2c7e51036460641486d4a2ff097c328517d852607e2079c0f3052644da8bdc0ab050945e6016808288a31e742285177886a19428bac25b0ca11c6638c80a0a27b200c374512581720a02387c70f01411ffe40d87ff0cf91e3605d80b90ca11d3e37e87628e0304ac065824503f3011c38087c50e9e07e4004800522491c0602387010e5644f23aac7c50ea91e0e40187828e971dcc3c647118e960282263c7110141114e0508453098e1c3a38ec02f008e032c0a980590e3a04028b9d16705d545c68a681b0a2df0a6c17d512d83c244b28b6c047018601fc02c916b8dfa1c228b4c4ed08ee146c26a510f80a6443a107c06f041d45863439160a28b0394142470d8eaa1f14386423780e6036c11b9144a2cf20243bc425384a6080a35ac6b522cb1b24403881b10311ade343847309de1ada37ac6f50f55443e129910ea2c711b42ad51618d1e1ad28afc8290f73206c3dc48099016202238bc717014145763da87cf105d1e9640d87a4a2b7071417d51598d32148436c51578bd641b28aac42f0ca11c7638e88150df5017601d805ca2a710ec2a446ef81ae1bba8a8c2610ca10176027805d0156194288cc051033244623a8c8130ea1453e401874ca29b1d1437ec8030df91d860258760a297035c02e5149825606c289bc04901421c9c08a4c81990218fc89b4761805e015a383c8150e0d09ce3b08272a0e31b64412c6c920e220928a3d0510fa5447e2cb867d223e1f4a8a2c03f01291d4e40a8752a283012c8a05131814202043a5c70f10261c12377c07300720252376c78d01421bbc38c46e58e961d3c37286ed0df21e2c89847138e260282898d13100b5450e05083630e261e264018788a283075c0fd513f860612ac1b4513d80ae000c087427584ea028289dc429017d44e639380a08e531ca40505137990a190c64151358c7a2b72899c96b0ecb18f44b647278e4e200c38947298e2a1ca408742758e2e09d43768764a263001c1b1472390261c8a897c057222b028488a86f8a25b0974029829b04051cd63f68734a257190c555512990261d2a399c8150e651e164098784a24f028439988150e214496087805722471c8c40986f8a243205438e511f904e1ff2849c07921254476414911b90361f9288cc29d0239445e138876181421d8488ac8130e1d444e55785ef15554446029825d221f07841014063809e018a886c82d0fef1994379c6f30fed442e34786d720a61aca02fc03d00bd442621e8406a20f10dc2a650578d1e415a882c4490bf642fa881c3392203144424f50ff8c021afa35bc4970f561adc37ac6f5101d43f627c81a90ab51bde40286f7104a438634786d88abb1b242ae90e1103143ee3e686f50efa0b9287cd097005543de2ad868b08e21f2c3d38496a1eb1dd4879c6f7104a43b2878c1e3007e07da877c47f094143b634d86d8a1d711fc874c5130941439e3ba8769904e1da2872c55921c71e94870c81b0f91437e05e82d8a1bb1a1c35b50db8a0e1b4286cc10d052d2006400867c8f4f202c3d3472f8dea1cba86bc7a30f6f209c3db50d58f6e209c40246f18de21dac14b50d38f461ebe41387aea1a300940138590a19f145404481c302e143360f4825b0435432e35090c9821a12ba863c257043543162888631068a101a861c6dd0d7d430636a8663104a209c3f850bf8d6642f62ac846d9012202c3e5446388c602ac23650bb8b5e1b3c24f50b98d1611c424a50b78026009c1a750b583c60ae2859c2b5057242c603b81e304b2086a070c04f01c20172857c07908620c341e850ad9c320e2c70750ab8dba1832854c0a701561522853c0ab0176072a852c05506f61aa41bc47298fda1ca2851c37b214316fc2e38684a13f02c405b802aa13b189484dc6890b3a426636487d71016207284bc1e50d09425602a843106f1424e21983d0a1231434206508f8cfe1a0c261508d8a3a1572845c0df2113013c02e41d38a1a10420e6c1d3014e0732843c6350da142162b4842d08d5420e05c81cea10303941798284898f204c3ce44c1898e1a04260507f8ade15b436845678ace158c368507d885a11ac05385488acb06440e481cb0dc21594368454780f20c1c83e45438a8e02ec2a143a7885a152202fc04f01c60e9c02f507d87d210a41e4507b8d920b8c40c881b0eed41e60fa81ef005541de31a90758a2a1b42839c4f10776188426986c90f6e41c64138816a0df18841dd8614a0db1a1c35a859720d7201c3eac81b0fa941a611290678d921d743fc881ea0cb18d4831c50d0da1418627883bb09b1417e27684d4a0bb03e40b7505b88b2118405f50598d0e1a3c2f085e50bce18e482bc6b520ab1b5c829c80520a3209c412504f8d0e1a4c35b504d81f2053a825c6830d0217842ed825f0405412634386950d6d411e62982bb173d411615e82bf16dd410e52382bb145141062418485005540f681e903f8c462d1a81ec1f3155d40ee314826b0cd140e6276851b08ee134a81bc62709ee0f8a81ac26b0c520892359c6870d6540ce222844919f9) (ReplayFast.packedGroup 6 0x10c184834e8eaf1f7c3ab52778a32438293ac51909c5185631e8614a4e70b0c15a52718a12499a937c73d0f8149b63ef8796a4d71e9429092698f921562933c14709c542ee19f90baa4cb147426b5263901e4372930c7a7092d497e34790dca4bb1f243e587a51012125c33990dca4b706bc2b043e5888e189c1f252598632165292bc58b0b1200aa91fc4f9247d49563ef8766a4a710f42ac5251892a0c640ba8411034210f42b0524f89021382919c4ef246549368b382e4a497070c0de80bea49309ac11352478c361b42922c1e30435490e038806f246d490640487e6a47f01b403582bd0356059291ed16924771eec91cc80921b948de2c08616a46b1b84368523388e61362918c041012d073e07381cea45f1c1c3c3518f86c6463c02d51938322039c8c9522d80660124062922d0ff21c163918704a45b057403f522b848e0b7c1665229848e0b7c38b876f0599489e06383dd006a1c42912c50f02e9488e7ea83891fa139ce73f85b91ce54886217864ea43f18d420744dd89ba41322bcc0ab015219422b9c5790d9a15ca90ec07f0e8606ca90dc193023945c616f817b22e1208624385030a6a13823a9c24b03ae2082041c0c9006a0f8404142118e0e1d4c1085219850202f42335217831e074290ac0e9050117362e685d30d09484e265854ca4231644342520f80e605ca906c5130da1482e188830f0d09482683f81cca40f095417691faa40b20641a7520388560dea900c47f093d47fe3eb87bb09a547f617a86d0a3f703a414251f9805a015a8fbc19b0239439e87382e2a3eb004484451f3883611428d0c051234147c605c81c8a3df0f4c04051ed81ca119a8f5d07f08c9073e2b481cea3d3144436851e785a602fa8f2c47f2205478e17f8360a3c306cc04087438e0e1d0a8efc81906a5477627d86c8a29b45340d951db89e241ea8ecc3a900c5475e28884a0a3ab038c84451d3844220828e8c42b06f1202e06c880a847b08f436851cf860a0d3a8e6c02906a1472e84b81f688a31c3c22851c9860a0e028e3c0cd0ec2015c0168e2ca3770b6c16c4ed19da204a479751a788720c141bd5179807642228b6c42b070144fe3bf86c8a147063c0e450458c4a1db2821c79d089d40de3189074a06b16ac1a9421180fe00141084827860a0d42411c0dd07fa0262410c07f0e1a084240fc0e703952076364881b8efe0b9240cc30b06121a1240bc03f047a101404c48158f821f342ac481381ce1192405c46b2376119a388c06b0e21200e02a90a28dcb013437240f3849a03ca400c41f227d1c76077871c8ffb01ac8b647f982f2469a380c1790e011fbe035917880b7011c02d4057808e015a02cc04700b1166634485988b371a242cd413780da04da041c06b010508460378210827301b409c413b80da04ea1b2c04d06c90d8e026836280ff01ac03f43c180e20f021b0c04d06c10da6026836886cf01341b341fb809607ea0fec04b03f9045602481148223012408841138092044a087c049021d0efe03883be810301ac040408580d602123f6c447206d126e345849a89331a2c24c44978d16125a24ac68b0929084e03782128fd3411482147e1857640d22cec6890b39165634485948b2f1a242cb47d7901620023e7c80b0fc11ece40587b28ed7202c3b5479990161f5a3b6c81b0ed91e4640d87988eb3206c3ac473b90361cea374c8030dd11c7e401871e8e1f204c387478190261e423bfc7810efd1d7e3c0875e8e7f1e0439f47318f021cc23e6c7cf0f991efe3e787be8f6b1f3c3da47ab8f9e1eaa3c7c7cf0f1d1cf63e7873c8fc71fe43f4479b8ff21e6a3ecc7f90fb119f6413867c83bf209c0ef47df904e1f8a3e2c8270fbd1dce3b987ee85831f14160428b8fda0a2a3e1c7ed0f851d1e3f687468dcf205437346c990461b223e0c8210d911db640c86c88ecf205c3644749903e1b22375c81d0d9119f63fe867c8a031f0428042c18eda0b02145c7670515077e3a481de801b1bac00646e98dd20032373c6e7001945c6065804722e147160238177019a04b4017815322e147060bb91c084a7014c12951c38d4643fa866c0772199431e03b90c6a10b039c84243c980f20f2204ec0730139026603980988407014c10143cb80f20f2a1e7c079079d081e0298206840b014c102421b80ee086a1bdc05506f50476028811c82470144091412580a20492032c04f00c9025e0398096812b01cc04a409b80e6026a090c0510241047e028811e80c3013c030504d80ea41320a7c075029d0df602a837c86ff01541bf437980aa0de284ac30d212906c63a281b0a2e345c402b51c180da03bc0a98136a37f0ff423351bd8dc61b423aec7f90eb91d860668760a377100483f50638dc2418a8dcc051031a0472754c6a50d7d395672a815502a638b272ace5502b23aa28dbc6e120c946d60548652a36718d4203438180aa0e028d8c1910a9946be2a4854b235b121c273477181ce119a3b7c7c50ee11d363a688030edd46ae0c281f8a35314845d147958ee61e528d3c0ed024e043a8d2c02706a9465603a81972329468e2508354a343063405f519f83c207da8cec373098919561c5914284b7096c32a519b886e179238ac5f12181028638a80a0a29700e4027914aa33300ec84551978076038289ec00d227a01fa8cac0e9232710b405f513da27a)) (q (ReplayFast.packedGroup 6 0x1f8c308533b8fc61ef299cc11f054d4cde40387d50b294cd634886b2a66718bc1f1533188fe4cbe3568684a2db0ecc8b683b6a65b120c1a8532b864a4ca62c085948aef143c2bb5327831e4b7a3f2c61d0a3a4c9c33b86730fca1842993c51d0c3a0a1c99052bd89ea4af2992c6cf02dd3c762c38f1ca53f16bc021929ea6471ab425f52a58c4a18f42c092a50c214c86276851d09a54c7e31d85830c214c7631a8093047d4c6e19883430055469600991a4a6330b146e353178082027298ac7990fe94c4e27e80ff25853c762ff85ae9c7701e403a850909c938de78e8e3b07aa38da78ec3d907ba3c7293cc31924f14c468f7855aa61f116c2bd530da0a21b5a985c7ab09294c2627d92faa60f145420653058eda4c0e4039160a6031b3c11f52ff80e601d42898172a5ef01cc03a92f6a33b1aa48ce52fd8a1643ba8fac0a323e94bee91c86eaa35b02c4056807900ea46b42a584e4a5f316042cb52f78a1e07140b852f58dd64bce404925ea5e30eec30852ef8776134a976c473092d436635090d8a5d70eec30b52e98a321352973c7490de6198a3fbc7f70e914b963a487d90b294aae3f18612a53b08fc05780a305093a9692a86129ca3209436b4e478e921bcc3334e279c8e389c75281591ca11bc6378882a9c8f391c7a3526788d61032930c51d09a946b603c80752359474e37a8496a38f007c056811ca2cb49843754e9ba53a125235ac6870d69391e74d815d1c8d389e0a981551c4d45060ac8e58a27b095c0f38204a253010404c4fc796162bd41918ae29f7310dc4014fab8c46190c3b688291c2507a60f486849f471a140f482b89dfb40e428d8ed18f721f242ad4eb580de090c38b4e7383c20812734c0e908d1397e28392b69c5301c420f870e9c271a5c36b4df9831e02fa6fac191017d37ce21584669be317e42fa8ccc9bdb18949624dd98bde17cc2f58cc69bab40c47d985b92035373e23984d49b9b17d42ce8dcba0d61aca6e3c2bb05c9371624484b906221a126dfc36d00550a66028829893eb121c93347fd8a1e43ba2cdc5810b351d4e02191de8e470f641ea8e28813f027c15747218d0e412415d91648e370aec135907a8e1b1994108c6f31019027e95586a5031e072425482b9026a05a40a3814323720b6405e824104ba0954130809f098a13042378683091211fc2f283d1233208446fd84c10a320b0c38687231fca3ee43078fd88e1b1c3475b4211831e07442b4851905b2098412e82410392054416182110e361c843fe8fab0ea6471c0eb86f90ea244a41079141044239ca3fec9f50c1e40748158e8b071a00b411087fc93eb3e8c3a9cfbf1f8e16e44b447218e36385c39087531bf237b46fa8df30cb616e44fa4753809201c43078dbf1c2637c46ea80c70066088418181d701da44f238dc2131c2e084c38d8dc70c1e3752390cdd90c1e378a109ced1042604a479f860f1df9084e75a860f1db50846391821104261bfe016802f1c61084638d86ff1b9a36c46e38dd51ba237140038417018e08842dc836904221e1a109c7210252084a391c9df131a43b44e584ef0b3f457c26a409f8d4a074436e91b90392143c36886bf013e15c425986850b7e167c18890970b21084e71e82131df91c8671882131d691c360948f028427031c110807f0e1a084a37fcdb11b8e371406381d723a5027e0e886dd0392143c36886a50d7e05442548569073e130c23390af09120f4c1fd837b0b62019404f8dfb0e3636c46e38dd51b9e37146e580c7044200d437f471b9b7a37bc7108df71c2e031c01982210dff183c3a9409f8dfe3adc781802f01da04a4080871b0e3e1c8c3848111013e061c0408e688dff1bfc71880cd005a0204384914f1d66450475a46ff8dfe4b9477d81d71df91bfe01780cd01da04a4080871b0e3e1c8439187090dfe04440408761030e397a972c02f019a38f40408709229e07ec77d429980aa130214ac2950cea0a62971c22125c5449e1229126a5c701fc386820ea5c3095416c51ef8f9a1f020e7c0c3005a073c2b4846502a247ba96fc07704b202fa96ec25d04051c9e0248726a5b7075c10752d9808600aa96bc58d25ab1aac34252d3884a16cc1b152a7817a02ac102801500c104960c980f5024944e621892a6822705e489c8112a5a313d42ac87c90f961e94404849b092e0e1c33986b2a59f184c966c2c304120aca143c7bf105e1ef43f1863d0c2208ee33886d481b708ec06d809884ff0a1c054827ea5970b3c15946458a56191436a52c98a2a024c0ba52c7a0a21b5287bc6c721ed4b162bf8596a58711c424b52bd88e24af288fc6c50d8215fc88f52c18ab64afe3e6882ea57b456424b87a710554aee36f86d0a573142c24f52b7890e138a95ac63d0dad4ace1619158a5630ce425352af893e1a0c2d752ad8902440a955c18f2553096416c52a7861a0dea952c59506af1e643f3434d869a005c1ab52a38e921bcc33452a181ba026294fc307069d4a763d587c0a53710a43b852998dba1b4294bc51d252b13b42ad52938a0a120425052438c3e490a948c14705714a3e3d287d50b2a19dc24a528d89f60c9c1f344db8a52136a30ac61d0c294a2e24084a4a513141c0499287828e05ca942c34509494a0e35684c8a5030cfc93fc47f094549f619f84a6a4f71b842b852798f4e1252184c6830b5e) (ReplayFast.packedGroup 6 0x39da41bc507081900662258113046e3d4412580a5001e025c04a8635016600640a7850702f20e4c09680cb00aa0fd426f8fcf1ffe1b443808555083245f41468f4d1fd24e0441b4f51849605e409680cb00aa3d447a6841520213d4603780711f760ac48be8fec84970154122824d04963f241588fb69e9b05e409680cb005e01148974ee582a6054409680cb00aa02940298051008a003c6e18f4d1dca3d5c04b817908060fd42028f5b0bc601c420a8f510ec2091488a48518d2612b43da9262836706cc0bc805100aa05f4794844b022604b41c18f490ace158c968928502ea20ea0d9c383016e0294235844b022606cc3a2937d0dfa01540298fa910a204b41c180b7014a1d8441d8467016a029402a92c907fa0a04911537d8896044c096922525a220ea0d9c54f0896044c09680cb03664b46089844b10a2057402a8e7690a305440968055014a003c04b83fd1ffa0294007809707fa143404a84a710960c940f9885086d315541b44f1982ba3c628f0c06f03ae1b9a78cc0c50101231e00e800f0a16231a706c15d23c1380e02a804f1e32380c70683911c213c6678c8e0b070a386a942c0b7014a1004233522780aa014c35485e09e330e2c78c514da2c208443314fbf85261c0242ad14d00ad211e05b80a52509202e2c385ae8bc747f49a9446585da4d4a0fcc05500a21a0c33f84c883b718fc1628e128227044c1c1801d001e076c286850b069e07e20edc1db02260e0c05b80a508ca0fe40fcc055009e374c76483891d85044e0ed80511d2a178c9be805500a63ea402a80511e4e044c02a8fd50bc6061c9bf8f49070602dc05a80a500aa011400d824503f204ac7c5907f1c2a3ff440592d108ce487c73b9011083e086c913884584423efa0fcc24526fe03342f181871e9214640fc917d051a0e0c02a8ff1270215d436882ef108e02dc05284670c6a211442a5381816a02cc37082d880070334122870f0e4e1be40018056a6ff178c02a804f1c1e01446ef937d89564d8628c936083b701540ed8ec9071a3b4a9b7d37b26f9044e2f1811305ea4d4a8f6cffd072a406a483c389071e403a089c519070647b42ba935307064d2c176936f0226146414c8051009e37a470c8ddf0aaa12ac48341138846146414c805300a201141c68f911f5e3cd47f980cb025612ac41a8112a6df0e0c9a5805508964dbc80a444b80aa112a9bec055009e42b470f537b871a0e3c81451ed8da202dc05a80b3014a0bcc0e8857123da18d41414e15816e029470a484584d621129bcc8a104d621c29bbc18522f94dae02a80511e4d4da637b9160918f14341a748af921e231c13588ae9c2b0fec2334dbb9c2a0f746dd5367828e0ad2976c4ef25d94b4605b80a507da119a963c01d001e0d4c318834ea50b119c318860ca06b1acc96388049eff01540298fa88cfb40541cb901a8bc7015476485e3111a076c1c68ed71da601442b48e9526ce3ab20edc04f1ba507660ed81d90cf93d261c1934a8bc7153c2f14f19870e381a76ac5810c3e165a2f1c5e3070602dc052846b1da93bb6341867f09893b561b4804f1c31375e354936a8bc70da41c180b7014a375c2f1838f08d63b522f1c369070602dc05280551dd9177e2f1867f0bbd375e1b48383016e029402a8dd71ddb11ac7634e498a2243ba6ebc369070637741c4934b1d82375c724860c9ca702cc05281d09c93179c6ee8345115221e48b084f72179375e6ee8dd69bcb007400790349baf22a4968887c9b87370c7a481591ca5370e0ae81531c9119d633d8675095920e678c812b1efd0da69b4883906d201540288dc302523c9a6e1c36900aa3b226e0c12b1d2936d602a80511dda04a47534db38b4a1a12499c47f0a224a1247fc68f0da9044e149824d022523ce26f8548907301541b4844b809e383a21fc635012610421b4c43f089611246ee838b071a0e144999161100e201440787a520a21f3447988ff09ea42e424d84950ab619cc23a8369024e21521b4c83900a6014402780451bae1b6436a817b049a16e4376836891e736cc6ee8449088623cc1c2838d0706013c70483450c1936ce1c5838d009e387a6d8c2d91bfd230e4618dc31b6205546e048c3918636d40ac8de4918705740a98db2917b230c45e518f89ea156a005c00b000a463a9bac3931e31230e22488c28f0b1be43c28360a6e318cc368536fa6e24dba9b9c055009e38741c69018a6e30154028838d1e4e04ac7c5536f909e4da622488549bbb37749b4536d85860a9a9b5c05500a211fc2625369855a014479d9363016602940e88f9726cf04ac41f53658d06440a9b1c04f1c394d8602880550982220a6eec0b701660154028854b0a921a9424384c49ba337740938dd0a6bf4b1c3e3535d858a43b49adc2e326b31dfc41853578a12051c0b7534da69a432a749c12b025a3a4a9aac6d10a2614541a75353816a0294142427d845a09f29a8c83f11060434435534f8b0e17829a6c7af0f8d4d2e05b80a508d54d2600a8202a45705ec91546e58dca07ea8dac017003a008c014904109451cde05d80ab03a10f2605591b481df0c1c1e4407f81de056409c4009844201fc09b800300124b8a03fc7370e6a1d54385820f000a01fa09dc4d102754b8e12192e2a68f0bbc159534589124d0e18a8684a6831e9c3bc533f8ae20a6482d533d8e92))) (q (q (ReplayFast.packedGroup 6 0x37b62f48dec9bef0b148764def89ea4b0a4fac50913e9376607a921a8ff301243fc47ef81861fba26ec19709b936c61fb82351b62376404c4de5879a0f2c24083070949376600a8017043602f41e54db5828e13926d8c0a90156086c01483ca9b3b111c2ac4d0185620bea667c071121a40e448f4ccb84c60bea661c6f5209d24560e28576921f051c2f1490b83c2080a47bd067044d23ce24092b8840f078410348e98c4a1652463d24121b9002e066800a813f0bbc04f48bd825a00bc8b8436585fe0d9204dc0dd01351b9621a825a8017002c372484f89de213a457c3270b3522b645688af0c4e189467f48af915a363c3158d08915b1874310861f1a0121565ce86291a71214e23884b0909f13f427d8a5a801f003c8a08f4a909b142c25047478bee1d1a425c6ad0d560df2424c6251bda165c2c08d04908f17dc2f885fb1b1921161c68db4907718fc31e8cca906b1aac2c385da90672bcc2f78aec8cfb19f485647559c3e19f69bd867c8ea32bac3a3c5fb167d1c9e193832515c11c962f485f70bea333a37dccc91bb2330a326c4b3220d192e0f181f68bc7120427145478b1e00aa232c68f2069114e18291d086030c041ea83be8897079c863441d886623ca1b0c64b017a19321aec24706b7035433084528217010404a403585fe105c1f0803501061c44384810b0f120d820d9c62b0b29044e348857f266e1aca00cc62b20d9000605b80a500a20e0c00c800106b60e3479a846b00020064089838300a20d6c1c48f1f071a3cd40d98e3d06ba3bc40ae812d244a20ea1aec38306b601441c68f3507123c7c70a907e86b701440278dde849714540ba422f89de11cc24a420f8daa414c86e41b780663832087d1ef0ac1041626585448207137c0a74045841e1d5475a4001800239d4089400f82ba054c7264001822603b400c8383009e003c0008de902f2011420b835d06b6107470c8853109a044470b8dd70e4a151c42587071c120c8401b88491e320fbc6de4045801e013c0898001106637a40298def0032040c14682931bfe01140278de900320e0c70c83850496382442788c7270215ea022c17900a6013c6f780ed016e02cc02292071bf6091406880a10e4e1d1c25484ab26c6152c05a80b30a9e06da081c83302f2013c0298def01da0e0c05a80a5008a1fe439281030e52034c06280d11c3236f46fd81b31c120bfc01b91e11bee08bc140410380a6013c6f78245049a37ec2328dfe8003003c00c81130706013c0828e19070a105c70488350df6178c22580ed009e011408787290e4a01ac0388001224236f470b83f50205178e02780b501aa1d42225c383009e00640828e19070a382442288c7016e02cc0c393730bc6112a37dc04f0032041470c811301da003c20b86fb00a637bc05a80b3051a0a4c6d84845803204140278e19022603b400784170df6394a41ac053009e37bc05a82450ea342046fd46fb80a6013c6f7804505e60bbc6fd8dff048a0354149818510661ca2082c00f00320e0c05b80a5020a11aa2b5c2eb0ac20da63e6877c820b013c2b48299020a3872007c04f0032044c1c180b3014a049c6f4800f1c120e141c38e191c3e0da40e881c90ade15b42b484a70532387425588f706420c94474903712150da69a5884720fd003e0278113024e37a40298def070602cc052801d001e0da470c856b0396074417b82ef1bfe0a4c9aa838300a6014436792c7094222f434082a68ad70e0c089804f024e37a41b480b70166231c2b582f70ae21b442f1d2c7252643bc2a6456b8706231c00c804f0226049c6f483691c32105c9b780531bde02d405980a5008a007400781c902a2112c3659081258e169c6fd90ef06a2091406a907707a610144578dbd021601ac0199130889700640278e19082e0154856936f1b3a014c6f7811301da1b442f186bd0ad637ec14c8e1d048a03540c384ab121e20d448a865b226e0a4c82b43699c2a0da20e7c2c326d106de8dd81b6836702dc05291be820b12ac4264019803201543a88fd50706211400c8113089600bc9b5812901da073c08281b28207029400e800f012e0d3c0a88102836701541c180b7014a06cc33e885523d5073e9b5838300aa379433e8e770a8e04a406680b70166029402a8053008a3ea47729011048a1d8417786f90df61c1c0e788ad2031151e00e800f07d2151c949834e9bcb4dac0768129005e0e0c082cf7f0ec21bec8908104915b061c71441059bca124c08248458896044c00c8845115a39d6094883e916b09ac15d82ea915b015402893751e4921163a88055070602dc05a80a50036488c7a4856d094e39d494284670c6218d410d8845116a22b41928ffc908b01544228e76908f0ab44234ee5819a015402980511e4e3ea47f8824526ed39d61c183689b6b36d41c98395202d36d67fd8397200121561c180550cfa38548f64751816a42021b4c0b7014a41fc23541b38cfa0ff48f64019889600646da883e8033015402881b300320da40bc8f2686d3015480a844b022604b4065802f04962152081c4930205092e2a78368803306cc2258113025a032c052805500a2003c0a8815d02a600647928e751eba05e404a821d046e014402a8f2500a63e9c7e9824b0ec245f437c8fef0ea20ac496d8fbc803301540288f271efe044c0a8844b07263b940ae80550032) (ReplayFast.packedGroup 6 0x516e2f085dd28b310e41bc5457833a0ad2a2ac6312509514e99a82c526b5503e27687670f6e1d243f1851d1c524c8409a86770ce6185c8388209281d514629486d4a89f306c605863d0c2a51243088209058619dc15b944d826a13625ffc6152892082416193cf17fd4e1e23b9386a8971a9c99cc2b3056a112c09f814326711d6e3ad877905c60bac16181a1056605d4104807b044d2ffe1628c0b09b62ffaa24c63d0c2219c436b544784d61d6c3bc87e10456082403d82b302ea0b0c0d082e6a88b1f84a21c75d0ef60b8aa20c76d0eee0baa377c6ef076150fe6cd8629179950ce69094331a6950f627a84ed1a4150ee29090fca86b50d4684862f179550e627c84f714c550de3dd87b3219550d63138629171950ce28e91eea8631ecc3dd542fa85e17d42fd8cc4a85f363c2fc8cd0a85b50b43148625178150b66c7862d179550ae08e84c8a85313dc2768cf2a84f13e42768a7ea56741449594f4b89f23d2a9bdc51d26f533c627b84ed19e1509628e93daa8471aac2c78684a84314a428e8d4ea83f507c6b284f31519507e27684f91505507628e81af2815506e22582b2a8330aec9e2425985720ad412c821aa82f305c2768c0ca82b13b427b8c3aa82717e4836541189da282aa07c2c3056d503609a82b8a817458c86e540986321292a03c68725e9501625283190b3543d6354868496d3187c5b450f385aa0aca7f6d0f505c9154e16290491fda20142a990f2a80713fc50654018a0a12049ffc04309494ff628e87bb105638a49fdd0e127f304d493953f7858a41ea9fac643276a447470953f38d4e1a1252cc4f114b14fc623b8b9294d74fc427684f314d54fc668d84f914d14fbe16c82b2a66f4cdc25f4dcb8c3e372c99453eda76a44749ed53eb8c5a1db29f4c32527cf4ca4985d30b0fb54f8627e93e0a7cb13bc27a8d60a7c70c9c74d53e189de13d453d53df80860d4a9eec20905714f6e32186970da94f662398e9aa7af0c9c94753d58d1e0aec97d53d385761f029e8c4ef09f613d467753458d5a4d129e7c135056d2da63118b68a79b082491b53a7a74e1f6a9e5c5210da94f269208610a2af15fc3489156a26f0ad486e82c3226e20129e3d35b26694f160d7810ea2fb1f343da87ab0d3211c4290917ca11b148484653c3890e4c8a74dc68b1d354f061619070a77f4b3436b53bd85860aca9dbc6a906e612fa9cfc691273d2e6e5c18b9b0c424eda9ddc03f01394ee631c9334a7671a2c9d986eaa6870c4c9a153b78e921f8c9da50678c3e419a9dac5830c8618429d9c799115d4ec616782b499ff33fc316862b171933fe5e0862f19fd419e3118621171508a68338228812f00fc04b53af835620729d6c2c517e14eae16282e4a75310a42b8506b836641ac8b053a78f56126a981d28f26054e9621e8570a747123c0a684e2a74310a41e5539f8bd61aca9cec6a90bb54e6e186843107954e667f98ff1070a3faa9cbc3ad007a0ed240dc81b10614e560a782b8a7270b145f7539185ae0aca9c7c2b3032a053a9c6c5810c3e426684c8596a67b160430f933c9cd73a1473586611d1d4e2e0d581a713c94e2635485e4a70f14a426953858d3214a48385383a57e15629c0c3d1085210427abcf5714814dfe05d82d8a6fb06ac4a7537b8a4235029bbc5f50bee334a9bac511068e12929b9c7e70f324ca27f6c2c51fd94dbe34992faa6d71ee493452638c4a498a9b1d16125a217ec593928515cd4d5622e80bea63f007498f534b85861b6299bc6830bb545ce8b990dca46f187c91b51f38ab6068496442c7858e47ca99ac69b058a1b5a995c13f02e14c7e05b83d0a4a31454403880f0f4a1f3492852e38f561f6a96dc691118e383291dc68f247646ea7f4c5ef23de3fa441552d18bde4cd2963c6830cfe12fa942c33b1e394a0e31f85ef22154996073846aa4c717d49825255a68a0f42926c1350569488e2fe858723d948762bf85e90c4a4b92405c5fd1015486e88d92078fe6198a8f7c6970c7e1b528f6c6a30bb5360631e86431b0147ae31e86431a6d478628e85211a1d46fe3529344a37711cc990517d892a12b41c28558a2e300ac3aac48b0d0919f633e8754a28311cc86b9232a26f41448ac50d7a1ae1252898c643221544be24581192505448606a8450a22b093c38851078f6e1f1a35bc0ff0d6d431e05c81d088db11b48b046f78dee437230cc5830c861862856c63d0bea1192846d15921034afc8c7505788b615c281ac6010bb9400631e910a9fff010c2084ffb867a10427f7c7e3105a1b5a7f6d24d20913fa640491609fa718fc7094fcf831602fa7dec1ab021d3eee2c08f5c9f6f0d5c2cb4fa98c3a364a7d3c6150c3a49527bfc3251b993d76347906c9eb7201c3594f578352266a7a8d2410c293d362fb8e529e9706ac0b14f4981aa09ca792cead1da6155476b4f198fbe1852772cd9b0c4a3642004c24700113ad6062921c822717ac08941b7818a06da73ac0df00c9241e06392e2915f187c45748538d26214a422c43d10891f9648391ec830718f43f2413b830604ea729c61f26550a1e30e82869be317ac6f844db88ee136a714c4ed24c9200602688008e3b04b438e4e1789da42326dac5091b69243e282890e86031054180441d832e1072081c197020538560198f18887f145421f459b8c3e166a706c61d263d)) (q (ReplayFast.packedGroup 6 0x36b49884b7391ae4f443e882ad0d162dcc61d9467170e323415d94730f8245f46724b73855a1f4446b93d116e651cc8598543026a324a6a1c1af2621324e28e9261205a1eec3dc87a70f92530c1174b738d162dcc6148c930c460aec28e876d134a1f2468dc1af231d1f4615688d7216604d4a3985430fa2350c6888b971a52346c625852908ee0aec6d690729a870f4ca5788d727a2478465a8baf1ac2319419082bb1a85478634583d3295e11cc8f0832122823a6c1dd8c7505762eea8f0ccbd186232a45bd8529203f0aec83947d1855a0f4c46b9473216604d49e887d1203e4e4c22191e1294e0eec68a547383ea42cc09f814311be347c83c801b278b0aac47151e1a3c252929c9cca119470eec0c18ca2a03f1f4446b83d327a2271c80f86210c5e2df280fc2ad11ae0f4c9e890b3026a1f444e3868b03ea04fc0a188df29f614746ee858b20f2347c80f8b7d057630d280fc5430a3a11cc1e993d1077652ec3dd87bd0f7e1ee43d387e3105e1f24a3c9393203e1b2c94f53938a86047c24b855b0d7e3cec35181271361347e244950291c7237c01588e3016a4fba4e3c51d2a011f4646b82ad07a64f44a3393c51892348464c8b95138e06bc22182bb0ac21f243e387d1223641443bf94791a3e51cc9c982e4a78b0f4ca3388d7055a4f449e2947aaa071a940fc8684a8f71a2c5bc89ab185e0aec0d7947b021d4f1634583d328ce235c15693d10642110ca818d4313be4f146355503954a0aec569526ba4d642e2a65cc5705762e8a6a1c68b11be1d9c74d87df08de11c40fa80010b161a1435186a51a86532c5d155018642110ca7fd0e5045d53f63dd87a7045d53ee3b387b724c1528ea518b4ea9ef503c691542595fe5094a7b94f9889252e2a7bcc8d17ba1474a6d542599ea509468354f59a4609ac5ca54f381b201040b954f188ee146c86554ef863208baa76c3211d35303e6b88c0f18d253ae31e933491b752ac28a863111b6162c2d754738b0e4fcc35188d728e60c22a19c29b056534dea1e876d0f821fcc41487bf286649846b98d6f18d632dc5da85f110752e6ea1a87c10f7e2e6ca7594ec973734dc5cd8b8307762e52954c2b925520ad2a76c4f524c22a9241dc26b20761994224883aa9d713d43b387df0f821efca659261164d34de3b387df0eda1fcca6591eb1a6e313ca74c26b0cc9462e8c58830a9cf118c13f8b9719b234ac64d94e3088a3f7aa72caa729c709ac56a54e18bfa161c405830926360dcca6fc1e10bc14b3e3f987f12236414436a86db0ce24b3aa6ec7f30fe2446c8288615259a5122a6dc63d0d361b528c0c76d2301536621983caa9af0c8485c54d58a3227d2968c63d04d61c32108d45d04224b42a69c5872739532635494c8a9a3097c10154cf86e60ed2463c8c70c2553360f19484a73b0dcc9ce54cb9f56190c2c192cea9930dcc2f054b5835e0baa9e8d3d129694dae28e936b2641531e23983bb0642110c24a83e30f361ea2a62c26b05d5530e1c88558a17b42f486e54c1a98218bc3108b9ca983337c3118b82a97f11cc82f40d982de05cc06c8098a97b0eec8a054bb88e64182a5cc63d0cc552de00a8029069d52d6a5a84f709da335aa5accd909e2346aa59c58725a952c61dd923aa8cf519c3108623170d49862399260a95f52bc3108623171152be67c862f1775162e2c585892929215642a861d0c462e7aa56d0af097d52ae28a8631002e023c1a493808e9b1d341665433a86634e20fcc143027e051c03a858b0b12427c0fc9494a95313d42778d64a8370a6ca0d54a18866152a951c26b2545499e0398079014602c4933549188e23a6aa41c4f5093545062779140a63f078c47151ab8bf625b22aad0291f3215548164efd89da3492471d4a12929237e03a802104b123761268293025203348d548db814a02dc98f846b080d235ea4c948306960cfc19b83450a26483c0f79491292a068400088d711c6237c46e84f721de0eec77e88daa907144c240890f028e139c2199482a94f45a428d936aa5f71a1c97d54a589da156488384d6a94718f434d90c083f315240fc50d5a1aa4122a07c3bb281d528605a821aa93f04d4859549da9120ad4a4dc18f02dd526628984a6a92f01d403b82b6a92b00aca49c14304b15246907817502de44a40a180a50055523e7bd8ff30aaa3fd2907c075241d52360e88170a9171d9c3db916909b227541dd89baa91305bc0b980d903a1521e6cd826b17994e069c0840ea90b094410d51dba86a33e46c18bbb1ac231d413591daa19b0acc8668684a9070d14a40c307079551fe31e88fea8fb0eec0c15435a86a1884311861d171d51ee2238443197151e62c18643259e384aa3bd4771ae6188c5db54778c3a18a45da543fa87e188c30e8bcea8eb51d43108623172151d65e6862f1a1551ce36586bea8e319cc161861320be4f3e10493cea8df14849c188fea8db09ac62b546b8d9600fc04c80db03820beaa34c68f0c7e17bc8605467976a18bc67954658a42315aa27c3bb27d94d6ea2582c320df4d6c36b4bff8c7a0eec83794490c2208241618677056e04d48304be58c7a2f941dd944f17fe1a6ca288c5897cb30f499a8be49f4f0eec2788fa70e921d9c10487e320a20acc1619448a8c718743118bbca8c314a447f470d8e1a4582a2fc2c32895517631f85ef0cc5) (q (ReplayFast.packedGroup 6 0x2c8c2c58b330b16235c58481f90d1e162ca5787f524721eec3f3882b17fe2be23faccfb24721eeca4f94ba8b171fd431887d1250a07e446b858b1652147464f8d391fd234d22c5c631250a215458394770c6213d42c59363100e201488d905128f22c9a42ac631250a0cec28a851d193e215458881830772101c21e946916191fd60fc88d70fea2ca464f8b0e8feb235c9e881f9286a1fd42c5863d18760844a3781f511be221c58a8d1f164d162e0fa88df1a462484347858b13c243744038805101e1e9488d90510f5e1f34a3c8d71197e351c2388521258612bc465c1270ab51fd646b81f9193e32820fcc7d111ae07e43fa8d85124a34a4301868b197a0ab45dd8c750576476c16282ab18311fd60fc87d10fea0cec81b94ab0c622dcc5a447f583f21fd46ba851d11ae34ec685943d1b36111c5cd92688feb235ca1e87f51a422ed4a338cf30d16277c6b9844728320ab463547f58fa2235c28e8ddd0fea2c3a0fcc1f9164607e43e888cb067640dca55863116e62cb2465c1f911962cb269bc26b0576391a465c7d111ae4f4458382ad1656232c61dc44715ed232e3458aa50c7a07d446f860328ce324433387f30fe24b3c88d876d20a21484a6582bb28f23aa44658c690d96162c61d4c9184d62b4a0fcc7d103f23244a558b370c6240dc19d8b738c061b7c5b94c9183f22cdc46b8b09055a2cd457c868b295e3e9c4e2caa705762b520fcc7d111ae271469b903729561b7c58990370dbe50fc31892850676145428e8c91030618f41dc92cf080e103c21e914b0cc6179c85985af0b1207e48b64c918a3a13b46cc93db105e32443e692529a6f235c6c08d371b0227143e88dab0a3a13b40c183bb173620a4a6d82a917d936ae28e947509da34341dd91bb27da2e6c3dd8d990f9220a43d3851d09da08bc2ad831903423c7415486cf184e05d487682c328d5360615689c58fa2271419d9037295618c4371860316e742cc2d78143027e16245b94cd98576350a4e2c8d719b2271469bcce30776060c69e49c599b2147469b868b19b251d428e84ed03060eec4e24d3788e61a2c6448bcf203e343266cc51d0fa2235c6ee87f519432bd4a3e8b10991f10cc1e647f591be07d42c587f498771a8c342848b29c11fd628e84ed17361f242ac855b087a0684859813524c21eec3d38603045e0c642d786cf02ea452c1db47d18fea2ca43e887f511ae2ccc34784ed0a3a327c65091051a711f463fa87d111ae34ec6698d751b0a13d4647851d18751fd63fa8cd91646235c5738d811a6e2c1a6c0c5fb165534de27a947722c2201c4068805101e446c379905122fa51e4a7c81f511be24846a38d711a3f162c65f4cd98fea1f445964cbf8d521a14245883a9947122434248db88520f323fac8d711b6328c3188cbf0fea2c22666c63d0e191fd657494630a2a1a3c91c87bb0fea2cd431e85fb2216198c35982c3087a201c15a87a5026a08bc6499232997f1a3c276851d193e32fc5714ca391ae4f4465194af0d1e48e43dd87e710562be45ff8b3499471a3c46b851d193e328c65fd1051621328e46b8c9f1946322a46dc7d111b62cdc46b8af31626323e318851503ea323c65f83b90b5614742768407216610f409a8559220e498265fc47309da18c48dd936b0f7610f43d3822f0b560e141c98063080e42bc70748db8fa2235c9e8947511b633f45df8cc11a5a0c843458d870776111431e8fa729ba4ccc3338797043e3c6246dc8d7197e338c65290b3026a236a65fd475197e2e6c3e44cbf8a3a32fca6385590892343265fcc9528fa335265ec6312166050c0fa88df0b1616bc19a9078993f147427a868f24721eec41593fb24c1324e1dc8319080d32469ed93ed10520ee43d294ef080d323e28e84f503ea237c859813524c21eec3dc87a70f9208bc2ac8319072610f42d78e030b1530eea808d0a98630aec9824b9b8f722deea4f9260938b2e4462282bb262206bc4e249c78d0e4f5246dc51d0776110ca52483b891241e23e8c2ad0fa11fde13587f68fa31f4441d86bd206d20ee3e885fd06c2235c41d88db1a5247aca7348db90761f44a1a88d727a2179c34588db196a2ebc6328cef1ac60aec22292a291b720ec59987d110761a2c46d85fd1b022be441d88d7216604d49e881f50fa217f41b091e107760c8468f83cf069e401246dd435197a30c46478b7b197e0aec7d3483b8fa2118c46b827f0bfa0d8441d88db1892326466b94f51a463484221863d1fbd236ea1a83610a3a236c58791eb15ea0eec22181831b56411ca7b48db9942322ca278c9e9077235c859813527a21f442fe85e70d1620eca1a8b9b1a6d20ee46b87d10bce17f49e890b3026a20ec46d8c3b05762e1a46dc8d70fa2179c2fe93d1216604d4345883b11b6118c0fa8321088649aca658d1f069e401a46dccb716f230bc15d8b9a907750d441d89c724c21ef43df86f3105e0aaca12483ba4c250d43de87bf0fc61bcc417883b28f2236c648483b96fa30d441d8cd091b71efc41787bd0fc60eeca3c818319991f4615687d10a2a52ac318926711b60cd498f82b3057206540a18b7383de4f123e8c7d1055a235c9e88b73295e33645c48cef187a51cc3458473057642cc6738767026a323629487b709a92dce46b93d10fa20ab45b994c11706335c61c851d28e60aec4dc8543035e) (ReplayFast.packedGroup 6 0x32f4636820b8d1207e41738bd1197a082c2a890eb27a244143fd8aa1119a2e344c08447064e06bc1808e16919b060c1dd8a9e8ff7147434482bb24ce1db43bb88291bee53140d782ab131915460fc82e717a232f42a884ed0a3a1fec4668b8d1752111c68e8d42919b1474276863d03060eec4ba8b85035e1a644e847fb97fe30122a8c551170e13dc5fe4551919a13dca14855119ca1a643fd48cd857623343b6877717a52ffe09a918f056925e6223810e8417505410590eb15a61474567897918822ffc19394fe8603438c117420ba82a2f44934820b12f2317c5ff83011a3b156409a87c725660ad24bcc18307762b32105c20b16c90b9e65e81f90aae0b9c4bc8d1d18fa35ac5e1851d09da0aec87589f11a62462e0d7868b262134764bc81f90a2a155c1738cbd21d6463456b88c918421a2c68e8bc113de3ede28e8cd89a3b147431e823b0576462c4bf423b8a3a1a2c3b68fb7105208ea610cb9904d60aec28e82ab26ba2fca464d18d1762277468e82bb035e1a2c4644979997a14540fc855705ce25e4595851d09da43ac610898316de462c5cf4c2183f2155c65e89791656147427686891842321466c89f6984307e428a855705ce43ac65e8979165613b434492a317761efc6108b10a54725e456e52858fe620a433282dd0db5499e27686890eda1d9c41487b70fbe478628e85810c7a1b6ca3886d4a31f0b0c38d518b835e463c3e490818f7230869308989826a52724bcc1f90aae0b9c61090eb197a441428e897915420aac4aa8a99035e42046fb497989da1a2428a82bb0eda1d9c3bb87b7298a06840d7898912f249824c4c51d09da1a2415d876d105237dc1558988a20b2a9434482bb160e13d43b68777298a06bc4b14fb78a3a13b43b6876710521edc3ef86db24c2184c16193ce9843308456d421f8b02199410f8fb7247930860fc85150aae0b9c8758cbd15a6147456782ab15665274a6d813510521ee4a5f422b877209ac15d86890d921d7c115807b0fc21d243ec859b0c1e0c648828d3692f304d415c8171041201ec8f048c98eda1ddca624557a85a1874311861f17850b9e9338135197a07e4173937b0aae31f46b58d530d3245a43df882f1bee1b64a2f8c208aaf0b9c0fc8cbd24ce04d49bd8557119213b44bc8c050cd619b482f87bf105e37dc36a86d90c7a0b0ca258c1e91934dec5d889dd1ad2350415d826b035e18f434c918b0da9155e9bd8c5b0602319a173d267026a32f417391a91192155c5d58bb7130645a427681af1da1155e8d489790d8e13b44bd8ba3176a06bc34c85810c7a155c36a8829105e1f543e6855f0cc2165a4bcd1a917fa350c4bc8ba9035e18f49428829105e1ee43e6926120be385c5c9846f0892440c5bb52859bee1b6ca2f8b509a871a648b487bf105e37dc8ac86d5058618f4a258b5897fb46a44bd8ba3176a06bc34c863d13a34d7c2ad48c9a3522d8c5b7830116c90b9e3449267026a32f44648d4309da2cac27682bb04d615449428d4513a218f42ab81af0d362ff4a2582c30db64d6417352858aa21a649424667a566512a2abc63d0daa20a4416883122361bcc3bf923d0cce08242ab93bd05cd4a1613584ed05761fec4ef943d035e419c9428cb68ff709ac15d863d259e1b5433388310aae1dfca62455184d613b429085511a8a18f433387fb0efe2f4a6a1c2bb0eda1d9c41487b7180a31846fb8d4322d2417c60386732782512a6a1cd4313c1318628e85211a8d301615d87670f6e1db4414877717a637dc466916920be19cc83886d5058618f4a258c04919b09ac15d876d10521ddca5a89d1119a277a5e9c26b057652d493548c9919213b456948cd8d3218f436a48c9919249a46308c6d134211dc8b487bb0f7e1ecc41790cb22b2517c5ec48c9a4d21454105830118be0aac9348bd329b620a43ea87b924c2417c4c9844188de5012180c69908ee45a43dd87bf0f6620bc8ac86d5058618f4a258bd72196267a105d2691192315c6358997119a1a642c0863d0daa20a441787d522361f3491e86110ab6156410581a5035a11042cd84c70f260c02942c5f7089245028d4c51d235149ae28e852113a149a628e94649fcf18f41358fe69fdf3fbc91e52678a2a527291ec5810c253e8e7d18258a3d714240a3927109ce515ca5051e1857609ac47b43f78a12051c15a92a928ae063c27283f702e1476e27a84ed1a45463627a84ed1a3945068c68668a21309ac81d877b05c5441e2fb8ae2a20b10f420450738e921604955499393263122833c51525614156a1884aea03f319c15d8bb0a00b10d49a183d09fbf11549aa4f19a4664cec3084e47826a45a2701c147293936b61dd8327045e45043d481350fc64f3415c4dab864e524267fc32727b12f468338cfe93272f444c98c471b0b11dc6c241e984b20ae401281e89b0b146ca1b91689b031edc3e941e9805212440f44d1f8d124e3267dc327045e4b8c2ce4cbf8986131421b854883f307e465ec147216532869a0849a987702ac2a54bff990a111c6204bbb8c464f4a5cdd05521b91eae3d5880f24bd1dee379877a96e71a4c91e49259cd203a405e82829243180c754485581ee04823fad34d0ab11f4605d84688b1709ac56741f98fea18c43e892850b1607e4599946310a9235e1dc910890ab1a3c91c87e7105651e459847f58b16))))) (q (q (q (ReplayFast.packedGroup 6 0x2fdc28e9049100e201440788090f7241443e693fd21c223fc2ad855905860b24165841b01a60ad42638719026a1e4c3b984d508f60f0422383d5022619224bbccbd17ae08ec4bb868f0d662014828880722361ee458391e1162125de2fa8b10925f0eec9fe4913997a08ec4898bd70d1e2b3c4e38b95283a25da489c4ed160d0a3e16c826104ba177a11dc1f904160a3c6998d7d047631fc65e8d6d0a3a13d46c882a9184642cc09a92610f7e20bca6d8d92847734cc3458d91178a188c27a82bb0eda1d9c41487df28f236344898d6d047618f46c94913828e0ad416191591aaa121c3548fa291cf0b0c87647d786e60eb2147c20b166e2dec154820b1692082c5f384f513122ffc3448581180a14748598135027e498408e87bb0f7a1efc3cc87e3105e22bc2cd924328f20c946058c1d184e13d493087bb0f4e4bb428e87b90f92156c09381ad034a15643df882f08e61a6c5fe8b970fae191416182c9051e1144159804d11ce24bc489844b06e63be260ed4db1591302e4c794db13f530161058cbd16592dee5f384f504162dec5e68b71130a06bc65e8bb90a3a36b42ad8b910f9214548404b7b89ea082c5ff8689197a2dec6438d751f6e27e25bdc4f504161a246028bbb0f7e2dec5964c0584162b7a5ffc62d0c3e2f325fec4f50a3a49848af90ec97e318f469e4be784162c4a5f2c5f5043d2f6618c840897871edca5f421f8c5a1a249c6821f17861fca121d373247901160eb824300892f5e316861f17392f4e359880717871f5497c4b978d4204345cb4bc1857644fc6e34ba58d422e925cbc51b172d2ebe6c0859a974b04345cbd05509a92d5698687f08f870b1431e93c684171f0c10589d183f22cba3fdc2c313251f0e3fd820b166514ce05087c30a65271630f868904564cf23fdc7fb197a187c344820b21d60ab44e289d1175e2d9c5de8b970c7a13bc3b39051266a0aac5aa49d1966a2c8c87582ab13a213bc31e8c4b17e209aca2949d18c3e1a2456a89d1058a2afa5c4c61f13bb17dc9f449998c6e1b423fdc2ad0ff5264e34c84770a52167c36c4989804a524a466c6890e351fee65e861f0d12082c3fd88cd0a2626245e182ab132523363fd8cbd04162f04466813505562b544cc8baf17122d545d283bb0a52136c8af8df693332c8c4ee82bb0c3e1a245dd87490f7e1f642cd8319094a11bc830899909a92f063fd8cbd04162f0c1558bc097872ebc5c48dad172d2f061058cbd0ff6262430f8689132526662948ce693274f4415d87670fbe41445dd87bf17821c6c5f28bd69313264c62547fb841614543fd88cd028604fc08f82ab13311fee28a8cbd0416262415590b30ff604d45d78b9716aa2e945de863d266a11cc27785290b3d1fee1058cbd0a2a26242a890b3027e2f0c159820917a61fec5eb84ef27592f5e1628c0a8ff71fec69f8c0b13b6358c086826b04fe3bfa3fdc4ef1a2214a43fd4bd38576187c34487490ece1f8c828923d0c7a2f025e1c54305860b64130825517862f4c2778d111a5614a47f34bd39a7e302c4ed8d631922043431e8f0897870aec30f86890ece414438d8bc19836358c6a68b8b8a5237da4c4cc6518b2312c63b84ef08e61a64294863d0daa20a43dc898909a9277657c84f116452666833827f154e266459a82bb0c3e511c3cc92f90bee2ba24e8c71b166926665ea8c5918ee2664a7189bb821a3c0a4c9cc651b5a30f2466c513293923263cc8dec8ff7187c695863d05cd1f2e28c90708f6304d40b746c18c023aa2105c2ad0415199e96086d88aa30494090802504b10c060868a9885cf48f488e86da841707e465e82e704160c042a88bd10cce1b0467890eb0f621f2c3458c211a611f2ea07899313dd1ec64df8cdb0a3a462a360cbd121d623246b54551a03e154415d8b8b178251f45e1455198f6154461f430183f232f41738bd1041633c418085430cce1b049bd87cb0ff619b446689ef1aa21ec486582ab183d233633683bb27da4c846d387bf079e0c4c18a882f0d0a4fcc6fb86a318391fee0fc8cbd05ce2f441058cf10602199c360937b0f96264c4e847cb99d226fc23b87b121960aac5f346c19a824dec4ee81af2622156c33687cb0f66432c1558c0c8ccf31ec61f8c670aa30eec0c18c7c860307e465e820b203e1b04173830118fa0aec5c58bc1137625fa180c20b05ce32f40fc855118f630fca3e8c668417082c34481f905ce2f4418087fb0cce43ac28e88cd17ae27dc5e9940e97af1a244c982bb179636b45cf48cd938613b434481af26220aec5c746678d12233433389d117a70aec4c149d18a3a13b43b6940f105227546fb915928be2632333c51d09da06bc4c982bb13762ea423b87b12196156c3338b58937706bc28e83bb175613b47689038932706bc28e84ed2621233628e84ed119a26ec4ba869908ee0aeca4593f920e1233628e84ed035e33645c284770f62432c2ad8b4d0ccf199c3e347fb997a082c59547b5857644fc98c430184160b9c18087b521d632146218dad18a51ed6180851d0ff6317c4cf84770f62432c1558bd68f631a6428e87b10f6a1ee4417916927f21b623fdc30105ce082c2c08acd077636b43fd82ab17b11fee28e81f905ce2f449f68cbd051a1a6c3fd8513293a04d471487bd0f7e1f8c4178617259a1b623fdc993189e04d435181e88603) (ReplayFast.packedGroup 6 0x3fe486f854c8f971b743448553195a300c62e9057058a0aec3e548b38b3e11cc4ee8581099607e428781e9026a04fc458863d1e320ca4616822b16ed22c636e850f08b6415c14586bf0a9a05a42f3843317b24f9a3e7c6dd21fd167e344859f208e08ec68b459f8b3e1a34351863d0eb62e4c2a98d128eb714a419486d5026a20a43ad82b88b3f132c0fc86dd03d204d431e83291726313410f43298d3214a423b831f8b3e1b52006c2ad00190a2e36e930e83bb02ac2a640f1828e0ad416882d317e500360fc850f0aae1b743448bef0f9e0a34a2582c305aa0b5c5f98ad3001a35145da869908e20aec8388e9b0a320c9482b8cb6801b1a242c088cd116222cc5d18bb70c7a1a6423886d710521e9488d87ff092a125c91e8329063e03c40ee828b0019233636e8689057623346a3869908e241c474d8519064a415c65c47cf83f2143c2ab8bef25321a241fb897b0d1a1a8c5b287cf176a30446b98d6f0576209616288251fa51f3e5b283610d1216046078b5317462edc5d982c5225611c42f48fd3105220ac3ff87cf0b7a15441488f3e981f1a2415d876d0e9220a43f19479181d2d966368c6b16ca154c634497b83f2143c94c83f70aae1a24569897b176a30446b982c50e3525ee0fc850f25320fdc5f78abd15a61a244bd867308e2351ca6582c50c7a39424bdc1f90dba143c62c8ba3176e25ec5c48be516f2146482b4c59857607e436e8689271a31362f386be97df07e428792990d122fbca2582d505ae2c1c5f9c8df03f2051c12c90cf003602fc1e185371b692fbe1fb8d231a422e546248bef0c7a0aec412933497cf2f9c27784f119c52f9e69284fb19ed0a5625885b905292f4e950922496f70c9464a4b699a76321c68582bb27c52d5e6a48dab19ed274623993f0923711cc23b8d188aa717a431d821e84d3117c22b80be847714a45f3420ba67641820fcc23b13a208ec0fc82690aa619b46b4851304163644859813516e643bc6a8466d8a2612040a3890f09ce10cc62c455383f2082c11d82691b2234bc65e8c9f1ad109a611d81f9197a09a42768b2484d309a465e851318fe08ec0fc90eb0d1e4dec86e8805101e41443e686d90ab60b0c0d082b321e205d2134c269055232f463f823b03f22fcc2a98c9f0a3a4124402905128fe34c22a9c1f9197a08ec592426998fe08ec0fc88df0cda2d5c36386c309da2da465e847f19e2319c48d93750d1e154c86e8c0d100e201488d905128f209a46b34b69847607e465e918c96af19b45ab847f0a2607e4252804316f64cc40f281f696af31fc11d81f9197a2d5c5b48623280d2da65cc8c9f176119b663f823b03f219b45b486c309da32f46a0868f21ba201c402911b20a251e48ac8d6705861aac99c4b978d1e44da5b4cc7f047607e465e8b690c462e9c5d891a90d1e2f4a5b4cb69197a144c63f8687047607e4a4e813519b24bd25b4cc7f047607e465e8b690c462e645d38bb108e21a3c8d48b9696d31a1c97a8b57989a407c15d8c9f173119b663f823b03f232f433686c7282e13b42a98c668cdb32f463f823b03f242cc09a8cd90cda2da43118b57174e2ec4600c2c5132519b66728d4118b619b46004bf397e6327c6064c4d989a327c6334ce58d0e4dba66cd01f16e6316c15d8ba698ff08ec10581f9167d19b628e869b1bee0b1441490710f7219b482f4c7b8c224cec26b4c598a2612940b983f51bc9313e341848328b5312e35486850a8f16342a342658c3e20a441587d50f664be4132859a97cf11dc3e093850f7e0b0c92684d4847708ec5f38b32987f508c0154c218f5e414423b8529095e1b64084936c97cf2f9c30f85810d1e41b42fa823b1669307e2778473183b14a444243c18d1e051c28482b505720b0c10483c098170ccc2524c0580860d445fec02903ed2f9e105823b166d2f9634c810d1bee2f5e8ae84ae97a711dc5cbc88521b9271e31e8be492ef11cc442c807100a1ee482893fb09a91d6e104911b24791bde34786f68c93091c06a911688f713d45834441a2b24bcc41543c1a1ba201c402911b20a248dc87083b90a321392134d2d728465252132c387095908ee132823b0782327c65e8649165109960fc85132166051c4e38265055209a4347851d0aae110423f84a5172e0c6402181131b9a07dc84b86a91b291106859813516e62c7428e8b7309da2e5c23784d521aa2aea134d0ef0d1e437440287af100e1f54594859b06322af44b18b15094a148423790ca84cb271c8598135041607e4132851d0a260abc4bb8b7304d22a8a163c61f17a509a65b984ed163a18b42208ad084cb271c28990b3028e082c0fc82af154a25dc594862d0d1e437440787cd100a4144403911b101216045e99243282617d4569888512c611ec58a82bb035e1d6c27b852122b2157c1348265058e1b524bbc47f12ed2dee10582ae938f082c4e382a9180a2d2428e90b3026a144c0fc8b9708fe2dea5cbc4a50632010c2cd81f70fa6078c84b905105661a349a54b7b841625bc5648d851641271e602820b1692082c85981350a2614742768bff15be2ac4220c68905762eec37587bf0f32110426a4977894a1ab4489c043239523e663182bb17591dce63782bb1771192665e8c9f0d1e131e30f8bd30bea2caa23dc68727aa2b4a1e0c23b17ae32f448982a912ee348447c88fb287a)) (q (ReplayFast.packedGroup 6 0x1b844cc43bd98aa0aec1128d250d123e9c69e42258a6a27d2001c00d000608940fc850f0dc21b440e28781048607e21ccc7d5240d090e370823b838a143c2bd422597fe1a240fc8cbd162608945e68c871aea0aec277876727b21edc18c832519a608ae22d90b308e613bc287813509aa48cc28c83b90ae605a42044225962632f45588bff0d1207e42878adf165a13bc5dd87bf216604d4919822b1695061e34d82c50485000e15682ab000632f40c381f90a1e1b7435286bf0bce155c4c487930342070c0de809f23724aa415981690412078c0fb821b002e010c05e83d1081210f42b4845b098611bc1128b6d16fa2d6419282c51fd5089656d823b09de08946b9423b85761a243a48e9b0eba0c943f08cd0844b31ac64882bb2281061e0018cbd03f21b7435286bf0bce143c2ab89890f26070c0de809f2372061c95482b302d208240f181f725f2086c00b80430fa61f6c05e83d108121f7c3c7843d0ad2116c91e84c106b208941928398844b18f45bf418783f21b7435286bf0bce155c0d081c3013e0acc10492f90fa61f743ef877f0ebe48f40c386c709de08946488c6d2632304a0c3c689271a0aec89a400383f21b7435286bf0bce143c0018d3918a22e740c382ab17ed061e15d826b058a4d7488485192749000e1558cbd03f21b7435286bf0bce143c2ab84a9131209fc58381870d8e08ec15a82b30f26082422591b902d246640f181f725f2086c00b80430fa602f41e884090fbe15a49219237099a0ef47f08f3b1fea3ec470e8ed700920614001423b83f21b7435286bf0bce143c2ab82c3099e146411d857b087a2b3c33a875a830f07e465e89890e0e0ad4159813f023a061c3c9c1f90dba143c94c857b0f03100412541878896082409a850f160e09fc36e86a50d7e179c2ab84a902d246640f192f9043607dc3e980bd00861edc3ef92550812490c91e92370ad20ef4261846f09aa1b4c7e58f111bfe3e9475d8049030e000e09480028e0f07e436e86a50d7e179c28785570586133c28c823b0af610f456787070eb7528c5cf4707857619d68848b10899f143c2ba823b8386027a006c1f9001a2f44113823b063f1b842878998847708ec65e8be7063e246c34484cf1b5a2da45e644cf972233b462282bb099d0c7e3b98b5684771a2468c8ba118aa0aec18f8be70476349218fcd3b1a321a640a382b505720b0c1048bf11fdd0c6e15d8cfe844f07e4287863725310036006822701e207e40e2850f063e34ec6ac8d750a520aa44fc831b18490c7e11381f90dc22ffc33a891b0e0e356c68c863d09de2774659845b122a146427782a9216607a409a831e8e0f14a434c81f9038a2ffc28782a90e0e13bc3ad863d13f60c6c61347079a7a273c5fd863d021a140233ac0f11aee18f40788d251a9211c40fc86e1038a143c15489e3182a0434280859f8a3215d2280c69917ae1b5218dc4ef08e21ec45d2422797fe1a2418d8d3b179a356464382bb099e089c6ba44cf89de08ea113d487179a0aec5ff81f90a1e051c15a825905720b0c10c820917e606f40b8807b2886089a18dcbff0d1207e42878b13197a2cb4277831b19122f3c4598d5a863713bc31e831b0d321d6a18dcbad18c623e44e242438c7a09ac83741e98d321a6c604400d855a00342ab824309de2c3c27781f90a1e4a640f48b110b0213bc344863d063617dc28086650cc6133c4e88b930d3214a436a882910561f543ff87b326520e1433a44cf899e09ac62345018c7a4b3c26694dc899f18f434c852908ee099436a431b8c7a13bc18d8c2b192e2dd4294826b259e441c332431b89de1b741e9850f0a9e054422d90570516167c0c8854d086610ec20990232056133c06a8f67089e05a43cf8e8b0b161c1c042424383f2143c94c81e9001a155c59481f90a1e4a640f4831b165607e4280863d0f020c947a685f704861f4c3ea820920a21fcc159866505861b5c34c946d17451e063638c2f194e2de434c826b28a64d6c5ef45018a02190c31e83f71ae1140636e850f20ae0a2c0c8854d086e10ec219841308b60e0c1e9854f0b3e408c815901d01aa0c0c22783bf0f261e7a18dc3d30a9e05442808d0f1892348c3c094f50c7a167c64c85f70cca1fcc96794dd0faa14bc994831b077d167e36e850f20ae0a2c0c881c30a9a02f421d82831fc90fde35187ce83d3051c1fb82b505aa0b5c5f9400d855a00342ab859f0d1207e445881e90d1a1a8c353897b0f962f2c5b68b7d17522f1c2fb83250a5208ec31f928f25091f2e239868916a62d8c192813527b2125415a82bb0f460b0c640930c83d31a244588473099607a409a88cd16c62df43e58ba896c711cc3448b53064a4f6424a82bb0f46323462f4b53986a22cc65748cd83f20aac4bd48b198a22e744598d148f9714a419290d709a9167e0fc8557001a167c3e588b10d1a1a8c353897b119a2eac895875a919b11cc34488cd064a4f649f382bb0bda320a4bdc47309961b74287845b20ae0a2c28c81912552153409a81690866135420492790f7522c60fc8557001a1f2c2cf8473099607a409a813f116225ec5d58b6f13260b0c162944b16b525ee34488cd064a4f6415d8adc919b30dc65888b3857608ea3e5c59f08e6132c0fc86dd0a1e2774459868d0d461a9c1b0863d0eb61f2c5b18b7716a2415c14582c50322) (q (ReplayFast.packedGroup 6 0x124394440982f648a20fdc40b0d9e1022002c057000a07ea62dc03b21f1316634493ea98ab156495f86d898a71a243b6427984f609e405f4c5189e21baa626c6930d65312627d94d6988f06ac27c855a988b14748764bcd80ea01cc5e64c3980e601e42074b6380ea01e427347e58fca38245b18e1e986f40b480c838f1c3922c603a8073014602b445840c781ae0262004c0c7001130d609681271bb517562ea8684986307149124c2f88e61262616c6ab0bc130ae27b8ce4984302a486349dda84227746b24c158056050c15a4c11828603ea607c6ad1945300e8b382e897ff0ad40c792a897f353f48dd4bf38a6a4ada5f8c33717df120c25247558d521d525f3c07500ee0ae25efcbdf1a5a13dc6714bdf89ea13ec67e4bd98c5e110c27b810e979b028c056948c974301e45d04bcb828605ca072c0e503a12eee0a281728fbb05143ee4bb9890e4cba5dac03d00c5064e0c9811e9767482c24484be975f0aec8374ba5973623e25d1c7b71c512e86183802a97372e4c7568dc11ba50446076811097272e4c6ef812d1de12e4e09381291bd12dee7c18e091fa23b0c8e28f5890774cbc4e3883a96f318e488541dd814e07725b6c25d04092da621b837a8e033e6470f8fe31e7a1c047d9413d827a05bc0c680fa96cb1a1c98243c5878a101a5b1c3871c1d05060a084e296c325ec75d4b5781ee1a12411c04110452d4e0008874969f097c10249e38d1e2e6a107c68f041d27762908d4893a31884a6349c78d5a1d524e2c513208212824c4c093260d25ee78881291bfd23e693589db0a52274a471c5210a3a2c5246fc50f253107a634781e8919b03e434248b38a2a487a419c83315e122c60e8816c8fff021c0b847dd891e138a3edc68726111f3e16891e68f97143c91a47bb886e0ed23d9c3ed0da11e7e82893348f271aa42ee478fa48a0aca3c0c6a108ee0eec2788529077a50c42694773898a47dc25f475d876a4e5c844475b828e139a2f6cbaf20c1166e05480a705b11336182837c801b16043084003800607e4287800d038a1b8436881750c6e101425343c18bda3662115c4f1132503c634c8c20801b000c8598147027e237c0fc87fd0a1e155c11580f1109a129c340868309060c6402193390226467c0fb82c3001a0b5400d83c1099a416c5a0859b0c9a0dc492585728b371a0c3409058899b42aca2d8b40878316042cd8f5d0fb217d4406904f163d003625386d10c6e003419c851926d209962fc85f515e103c60788002845707e400190b301e20aac2ab8147026a143c5a4822b109a129c23783190b361f4c3cc87b704ca4184581426598de1dcc5dc94471aed08ae11581f900061ff407882ab216604fc46f850f109a129c34086830906010c19c9339283607dc03190ab05aa516c00d826906fa19f4579422b800603c40fc87fd0556155c8598147027e143c3688637045614642a68457087610dc42684a70af61a0419c91992672506c306867d0586177c669846f0782366466a8d5b0d3a09949ed43c18e4a18f497c91470db508ae0fc850f00061b44006863681e307e407886dd055d03c68598147027e26240fc87fd0a1e1b4431b884d094e003424183470a9a238c05e81e327dd003625383fb0ae1000e1e081f904561b84001850f0da218dc078868f161e2ca4277847324721eec37081c50a1e05bc0ba813525d200321dec5290779131e23984711a8d0f061e0822b055207e428786e10da2187c0e280030c6e133426387810eb61d745ad47818c3e1e045db44c7899a0aa40fc86e1038a131c3c784ef138e2b1a3c7c61f18261e062fa875fa00233341618cca898f13340fc86e1038a131c3adc47309de1a5486e88850496146400644c78d2a131a266c2a90c3e07e437084cd173e2d3c2fa9049101a1bcc856863d0a32198c21e8914899b0aa430f84cd0eba2fe2266cb070eb64124403911b1622160430f90ad0c7a1334308475b938e2c421e0c3c100051c1e1b983b28aef13c457a431b8d561772115c557000632f41158577063613bc27d878f19ea2e1c3c08cf286371e4c383875b1a122f2c18d8d728eb71a243ad8dad27aa2e3a3adccf5176e0aec9d947078bea1d6c383875f17191e4e3c78793190a36b462147938bea1d74620875f864e4c0a2bbc22b0d1215dc363875f0f3e1e4c69184f119c11e7e66f84f11a411e4e2fa9161101a1bcc403911b0b0242b431e86650c221334a7a475f987231246298fa718a115de34485771a7231445ce85f5186108ae3af822b09de2cac277875d16511e3e635875d18d908ae3c7822b155e1e3c34493d4845707e42fa875b0e0e2ed434791612472201c3dd928f06320c941158b7c8eb717d4344875a8f1f2b740fc85f50eba31ac8b088070f724a3c18c8325045630d23afcb0f0b0215dc3af8b95173e17d4856863d22c213349e4475f8ebe2c443c0c5f525a11d7e629875d8bea3eea2bbc6890aee2e7c5b085f50eb718f4982900105ba1c322bbc68927aa15da383c2bb0ceb1a249314577938e314a1dec4772191089e1938b7a801b143c36884010aed000e0fc850f001a000c5e88227044a0ef433a8bcd1aea11cc267822517ce2da233ac1f9001a000c113822517ce0ef418f81f9044a2f4433a8dad160519d63b993b319ed0ef60068003044e07e45e8850f174234ec67183bd099f) (ReplayFast.packedGroup 6 0x13fc364529f8ce613f48b2529583fe271c8ae528b86e64d3a942c62729d949e627e92789ecf09ac7b3527d86e6130293cc0ff22c937d603c84331be949ae22d81d2a4d331846b152678c7e0ca27a0d0a70a95388e7a08e2302523b72931d1590726383a92ac63508cd49361dd828709ad48f631285e90afe198c98a8594a453014c8fb4125824a35dc15a4229857e18bc03e84ff0451487e19c8e9aa17719fc34090ba983b11dc60e521b9f660a4c79e520f85263cfa903c319077222ca77ec6811d4e37e618c859c892b11c419384fb092934b67a594a093130aec62c47958026036239cc63503f11c2ea548efd1a59134636686cb080e103c06e8094877f18d44c4413988320624387408184c237e2003c41901920f6426881390e721cd43ca870b077e001c0404df18d9a05d2392c3ef2542005c9d046fb8df637c43928cd4a2530fd489451f783c245728f3c30506f1016e018839300b544d623391e108d618d491a427d84a209f201ec03d2111018603092a72269462e128918aa3c70eac8d651d9807a47628f0c4670a1a11aa8e9c0f90bb1473626583d08bb317442ec8684854b03d415282b48bab173c2ea51bb891e1532389c41b049e1c4a8d6c0e300c946a61c291e2a31f12ac1b3518b845a0a028c4c38d00b545ae1818362a243196c89051678746172c953837aa2bb206496c405b819e016a6e0c3e91b81137e26f90ae810f021c0ba5159a2b238241c69006a2b30e141c48e18a29325fc8a3c62f137d44fe3158974a277032c8a443f187e247f2767c6ad0985050628481409c5f145420347238e463b02716ce2d1d9e0f747174e2d87c20f54716513785fe4b4a89ac01706f544ae02183548ad70af427c856aa20f052c15a4733857a1cca882c2b9032a0aca87fc56d1025437e87090dea1f313d427c8a06a1c343840d781a91401438656a81a71419437e4b28959035624da86bc549235a02fa382c3d30e0943561c683851c1543261c89014a1834a7c1a64cdd89fa13fc66e50bf88fe43d21cdc39b0b5d385e95f8e16a15b1a4c3ed497989ee25e2855c4470ac130e63188c3882c71f0439e8162a13311cc07f84969d33003c74c4c398a220d1461c5081867e48027dec50b24f92f363668bcc9c9f140c368471b8c521c6a0e8c07300ea05b405680a303a2143c9074e2588ee13526e1c1591c9d20066e18e248e6713e47de4655809a032432a47198e961c6209dc8010e6604ea274c48709d141ce89c92030819419e31885aea0bf188427f876ca0b34164371854b0d4e437a82cc6a50dc5415e208840d06320ee49525055a2060ce42419380a047408c823c2170565408e015814d05693406680823ea03f509c54484f31ac1407630e92faa0330afc27c876c8fdf45ac3f75009842a0aca6e6c6251b993fe60a393b09fcf07142ba4fd187fa48c23a6c6250afe4b920fec24d05261d340fe4fb78d560a9a63dc621077613c463d47938f264e241b9860c9f634ad48a38ed49a2718ec6898e0c9eb74a3c7ad4fa7842e0ae27d1c01523993d9e15d82e29eb3271c0154f4b832e515a47fc51d11fd3be6349851b217d2f5e238869922b214845eb40c78a06143c0a740398072031a778c03f25413ba623b92ee9dc718f43094ec388764542753c51309493a862f4863f0d2e4302721c15d02a6390a38cc17b01a61c6274fc42b06fd3a6e28884a69c8b15c407385749c571a2c27e876c9c4b391471547438e86389274cce311d3e05547564e459d4e055474e47439d32055475041b983722cfc5a585e9168906e60dc8b3d0bde2ce20dcc5eb0bea2d0a062c0c502ba38543a181b89c07008c1a84ded8996053a185c30b06a13796358860c9bb705ec7714dc9814e02ec2334dc1885252026dac3b909c12a1e0098a8699634624159419b8336048a61accb1186a37226d6c06f00da3912543c02706a12536543894d035e290a1d3c6dd0af5095e0cd83a683cf079c12b82029b57242c6d3c03b1b3b02a48444d8da91206340b7419381ea064a6c0c0df03a128ee0918121014e004c030499588620c341c04945932a06bc0d58944932b26540d48a3a9aef06640914d658a6e4ea42704d5989fa4bea6a8c51b2529352636e8ea89a8713e49884d3f89fa34ee07f849a86eb16341ba85e09a5f1a2435a86712131349634184e309ce0c54a6c4d1d857a4eaa68bc63d07323b52689c3d50cc5127e820849e8c9310640c486489a2306241648cfe9a1f122c2624d0b9fa6451c6f64cff81aa106488b47d98b021f642cb4cf1a4361842674d09329591b563e488290ab2195c36a4ce78d1241ca641cc8324bd33965768aef0c762bc266cc051056a03d4015400b848a002a665c62715fd32e610a81f8996f062c03a80e722751c1670a87050ff132c6096812b1d2132be7b98f6d09563ba22f1c5050bc532b602a80511de212ac7c546f18d321bc48ac4ca389ee1db223cc0ed08f212ba64cc5091c05325e27b8d9c991b0e248044905911a148428e8904990f13d4a054c85a3a61aca641c8070f4a42e2640c33f0e5131fe19f8f1c98df175c5a74c69857a3d2a631c50d20ad2eee2848bba9167024c459428b8a1a0a2a006c61f00191d6e284875a98bf187c91e49158dc22452535d3e114d5317630f932897e7140c5f947dd8a121f72394c505251500d602480348817)))) (q (q (ReplayFast.packedGroup 6 0xc1e5a58ab104d62b7a13ac30726c60e7401d8dab211202a4739827510690906146821d04821964735922d1e710c1e6d5828d043a3f3402f8307232e452c780922d1cc90c1e6d58fcd04ea0a3410e805f060e3ce4916914b1d090c1e02f82210cb20906146821d0552452c8968e6f15b9088602f822104823f3479b4241848209d612f805c848300ec0f08275232e0c1c1c1839d04421c4c10385b103c2080c1209111082e01348cc8fcd1dea3ccc78a80710e3245aa183c1e100760c1c8c88da703ce080c05e8d9d233e0f2c1fa83f3047d36761838d9c9b4f078401d827584ea08126cec33b07951c4e7e68f2a840b36741024221844246647cc422187060e748c782211b4e39cc02e82758d560e7401d88351d1e176c8cf86cf0c6a1a0c2c691a28443034c0bc804903c2079c88782032222081c054824104be16c47f1901b1f8a3fdc818841700de0b7c32d871304ea1e2410e82211dbe44a4744518f80be40a276fd16b20413a3e8c7839d1d1e017c01d919f043a0a348cc9197229644b47e68f991dbe3cdc7958f151e0e390420d804d00d6034276fced9245a3a22747c03b233e08741468edf23323e848a58fcd1d1e48b47a1518f906a0e7478e4fcd854236aa7a3c5030dba121c35285351dc347e42614e0d8af606442b843db8faa446c3b68c5d07b63832201c4032461376e27b940282ff35ec2908d5282ef05dc0bf8179030a3d1a0bbcddb02ee06047754ddb9bb63b827e4cfc9231e3f32152c1e7079e0a948d4c14d22cf123c07d40618746459c2e5802900c202a41024083a35248bc04153c5871a002a9cbc0a7017611aa829d04920a64cd2847d397211d4f0627f84fb14994ece24384c2a243106c89053afa05619647ee53ad865a0f129d5c0e908d549be63484f924dd058e15e81629037206c7e9410b881a042c2034b919722340c3178bc4972318b43158b90a75318b43158a9e8db31a5c28e86d8a74b18949824669888e19a2701c0111c054dd64f8937508921cca9d0c11901f54e5e5b48eeca3f315d40c6938c87370e7c1cd4fed858a3fb2004c1590011030e06191f88e230f64388539388fe4ae2388c4150e214e3672281c90ae9167e0d0859ea71313e49d7537d81f6151a40ac6d310294dee0d58d1c9c2741447094f0f9e1e3dbc32c8f949e1f198432b8f769cdf0b7c737922d1e1d4dd69ba89f10c3e27da9bac6250c3a27ba4dfc9bf0c4a270a9aad35518ea2a240d389e8934327ac4d081ab12a1359629a8d6525dd49d609a9274895b11dc29484aca6e718a4a74530d8a0a4c3298ac62b262942662779098a31f108c8c7536f8d324f2a0e8c2ad03a143561c590d49dc718747714ee989e23ba2750c6251d4144ee0bc913a9acb140c6b240038b26000a004c18100114db607492e89fcf1b847f351a9882e46a29b5c63521b543c611890f0a6c700ec8cf4c0b8a22302a1bac6a906e910d621a917498c71b74631524f8a0a493a6d6c06b1b593f4606e8fd098b7013c62d4035870a00d27f7c61f1fdd442615d910885cf187c173530f8d0e1b2269bc61d289110263148d3681a3034420443bd8d320ef267dc62b19f50f1628383c4a4c3143498743e589ee0f924e8c4ef13a145662779260996b0c1418784a4994f329c2908cb488a74254229840ca02b456480a8ffca6bf142c9adc6dd0ae14d66286863108b60cec2035355a6aa06a40d78a44a6ab4df44cf4f5b89ee0c9c7ad446d88da43f2717c55909a610f41dc8e2e8ad706ac2b550ab89ee42aa9a6c519121d4d2e83b81f8a67b148497a5339821a3cd299bc3f923f9458e8b1904ea667144c90053298c7e4b62911c639106911e63519223269e097c48541b189f24c12080c4710d2613d486e8c87100e201440787a50f5e1f3496190b9095e11e42ac803702f2049c08080d30e3e06c2991c3b723920ed27a0c1911e8145f627a917ca5eb06ac97a52b189ba13128c1c627256145962c3934f2306176a3d8c68b22c9135623987b109a94c7e3548373266d4c5627d93d6a4f31a2c93c531186e61aa423f84be990b03fc6424fe78a1e3f9a986c7291b82493a984c2bf0c521baa982c2bd0dd54c0e294820ea5f313f407f8cc325854bd66fb93591a39498e03e8164a02b498c80a52f3890250048e552ef9c8a119c2b84d998c3a33326cbcd971b32190c6cd4d978c7a18fc6cb52e9885e11aa972c6a9098905062a0814081b314240a380d8993b1a243458c9ca5c718bc80c43998c4a18f41cc8c5ca5b32d5433152d38c7e48f2926c4f1249943d62c390f4a5a3051c12c461183ce0acc15c825d032a0b62105c3bb041618427e3c57f25491f063df87b90f821f240af855a9d6714648f74e9589f641c26dfcecf264604646df4e079d763adc74a8dd31d5a3efc7594e059c0e0f647024f1b9c6e3c6a393c7271f8e2bea967d20b06f147c605491f09f8f3f1c393832115d51c9e3938fc6a31318f462f4785a312105c3c252c1807e05ca95bc53b0ae644de21584c0987f4b5c61f4ed1a4160df2423c48f091a41e237dc4ed0a3a3b4426a43c18df6211c1e085f90be6362a1e0c8471b26164c42383c09eff18947bf46eda26e109437652b3804a004c0fb40638076018a958c4470cc50c5618a83ce99cf187c67352ab9652160459252a7a27a0a9a952c32703654a8e0d382e50efe) (ReplayFast.packedGroup 6 0x1a2402a804f0c760f6c3f98663087a0ebc18c874d07ae0562348c5eb00021a4443a860311511a462f588a916a6015402783b306760ed405280b708d222842d880b500a2430c6a486530d4e4d4431f8f3e8bd720fc9a98691114217bc35988110efe1e842f581f310d117ae2f588908f4321c4028804f04d630d445a45eb8bd622822ebc05500a601442eb8efa8bd7000443a939f100e1f542bf85eb11d20c642c986b10b620154027860507651e26162908c895712ac781436986d20ba23a8c62b1eb51cb6661872b89fa42e2389c4ef09a91c160d5908c8ddb01540298dd48cab142c2b8464d8c3a18ec33145d78b723c9a2eac05300a23edc15745cf8afe17a42ca41c183821ffa2e4c689243916ce240904c8a8b151470d8c8d202d151642290d51c21109631883450a224aba20ac33b20cd0d5e301833f0d7e1b2c36692ae82b331740aac3570019054e0a9815902aa3aaa0a9ce3102a6395a205c6570cc23f921fad42f1b224ddc6cd43ab80ea3f3a1b2c5030a1612421aec6e10ae909961ae82650ea22cf21aecb4b0e8e2bca16fc00700c508861c390c8840b403c80d8385205101260ae8eb4806b01ac0388e4a800f078410281e1000e00d4024843d225a00ec027949704420ad2120c6890d1634ca064c0c901a6396208ac26b13f903ae2fa8adc810b142c253406185fe0b7a024c0610076422407180c1014636ac146914b232e07840038035225a46642d880850706013c254837301da161c2e78547233e01240758179022a1cb43a582411d820d947634241843a00ec84480e31b560a348a59197021248b474182411cc9018601d908901c602ac05380a303c2001c01a8dab05521aac8a59197233202140278060809301247c98f811cae3e547bc8f891ede01ac12481850dd901861d68c6f0ba204ec13a816d0a9a15cc8148ed31f224ebc09389a0806b44b48cc8085000e00ec0f0804f075601842e485ff0b8217148cf821d1b560a348cb90892296028c05380ab018209d407680351d023b4c9168f9081db303c7ac40358a9a0d7401a8f9b1db648b474540358ae6106c32d824907ea03b47cb8f8b1f06396401a88f887eb3aec3698ed681db05e4076812710ae102a1aece671ee248b475b435b9afa364c6c881831ad90c0e7f58ff11ce2020c7f942df809a10948a142a587d61eca13ac68501df123c246802a810b3f34042803b211202a473980e30146001c0f0804f01de08861d6813b86de474c01540ef800e021401d908901c602a473980ef009e00ec84480a3015239cc6d59199010a44b435580e30156029c00381e1027505de341937c82770eb42e8836f06e600ac3429167027619342b9413b8a8a04ea042cdab225a00ec84480a91ce6038c06080a70146452c003838303c2013c03085ff0b8217148cf821d010a0ad209dcf3f1e761b4c78840858d5623342d8802b05fa4b5c2468313029e054406880851c79034671b8f1b01a238e2077c5d7075903461f08f2c810b021479a87130e121e241b18f26801f18d49354007875208845f3803b211202a47398fcd04ea003c6d586ab009e0e748cb91f70156029c8a5919900be44b41fa80d101de001c09d91bb0ba904ee1fa883506b6467c8d28233212220dc2a240ef87522f9c01d9089015239cc6d586ab009e0e748cb88190156452c8c8841506b5001e8968f11225a03ac07785d501f205dc74c8ee71c7a3cbc0038f3a81df0aa409d40d1809e00ec1ce83a904422f9c84480a91ce636ac7e680ab225a0fd413a800f03c2465c053914b2332017c1c1921f20824a4c42685d501de151415480d1027704ec77b86d31de504ee09d8f090da63c1209dc66105be2b72068c7131e263c5c7758eff1e163c34a47817d04920c0a007cdab007642240548e730d560ea41108be7009e07841ce919723ee20642d880c10156029c8a5919900be0e0c084800f04ea034434185870b9e3bb48cf82a9225a0d6c20a82330e263054811813b109a1514a478f7b1f96198456e8a8b034e27aa09dd1a507a642442a2948f089e1e843c48fc90cc22b7454589eb034e3dea068cdab00764224054804f17ce39cc35591f7001e271c34280f9091e017c01d9089225a46648a58e2702da07742b9805da91e2832007c04f00760ea41ce822117ce422405480ab1ce636ac35582c31032017420a91f701d604241fa81850b620a348a591972332017c1c18275054a195407c848f02da07742b9800f1002034409d895111f219847eb413b824e3e2a068ce311d3a3b140038eca801f05b408480490b6601ac1ae800f027619840688a7709563e5a1aec18500923c941ae8eb68cab012414685d52966467c10e85b300d6195491680d11d6d19560c2804900d63e6c7b88f8f049e0f6489045b39c6239643fc872b1cce1dbc91544158896408c1e842a5875200ec84480a91ce609d402e8dab0d56013c5f3881923ee0a348a59199073a106c20b841523220a947c68e790e0a3b3220ac415082e404202ecdab007642240548e7307522f9c027839d232e452c02e835b8d5620d42ed91f7233e1a0c98084a1047e18d48d24303809a01c41ad830300e23c2471a85b30ca904ee7818f531faa3f6409d8fe08e330b1415e881c8e27105c20d841520250fd63558eed252909d602f82751da5081601d820484eb09d402f91991f21)) (q (ReplayFast.packedGroup 6 0xbac5b990eb1a622e5c1548c7c972f2e5c4f84dcb83fe30b25cbc1af0d1e321c28c851d13ea35aa5b9c56b05d6354c5cb8135028e2dcc6b5456b85d615ac1548ad68dab13d429092c30f4a1b522b5c967035e36fc2b583db164936fe276868f0a3a083c32b90bc9807189c4bc456b93c6497c32c8c0285d72cbc59e8a0f05522b5c2b582ea9b771aac2ee8c2d06e219426dcc521041d0bae1758ad69b6f0af47154d9d84ca36726d5c489116536766ce8af099372014828880722364624526d2cd25691cae3958c9b1499322e50184ff15c11d363a693c11915369e393900e9b3b2bac8b0880520a2201c88d868f1b3a0acc16192b515dd3676104918915dd366e31e91829b1b1f3c15946918a2a1a426bec14726ce0a640ce92a88b3f20742cf90709a67140c91a4c9b8e5613e464d4cc3857e3162654c5352765329e653851d0a5232a265bc0930a2a05c2378c10d0de132c63719074995b1b848ad4c8d817647820adc51502b531be21b92ce98bf13e435a4c4d80861f62625d0cb0cf6436261fc5191a8530d63e987df18bd305623f88b28cbb1f64250456b8cbe19742b542eb89f206ac34382bd261e1ccc3bf866105d52f0e252848509062e860f88b9383d600aa5c4c0a921052d5e0c6812281b702ac05d81c8808305d402080da809f013c6dd83d507c236e22aec51b0ab92d4ea4c884d00864cb2529cc351ee127166ec8d8c832b0654a4d449fa566053a000c001093d0eae00083aa84eb000413a413b800204ea077c00101dd05de000817681db000407648478002211a482c0011be9151e00085469167000462548a9800236fa450c001187d226e000915c8103000404048978002408a448c00124ad223600090d6910f00048b84883800232c213cc00104f121f60008c1490f300045d0483b800220ea3e7c0010f9d21d600089c484d30004134487180023f7a435c001263521a6000932690b7000496f48578002492a422c001232520fe0009194906f000483c40bf800202fa3fcc00120b500ae000802a8fb3000482047c58002412a3e0c2bd034e0baa3d9c32713491ec615e92a28c9f146c8b1422799aa3254113864f19811e8630f862519a11dee34992388ea3421c001474d89fa13ec525472b89fa13d452946f5853a35da348c00101264b2421f88b3196e05ca339c635257519c627d83270ea219c4339930b0365193e22390068bd71a5497d415b812622cc0b983b92899055e28d815b25da43dc3d181571785056e0ad87c1297d175e31287d882b30eec0ac4163834e058a2eac43d0a32245226ac0dd08cd089e652822719910f8e1358a9c853307c414c432b916a1dec9b9431ba1f6158214cc001252249c410b80ee814b07fc18d405596ae047a027ce051b6d000600082ad009d014e17f832a80a311c43d8404f96a6014c45485eb00020294154886b107e1a548248807101e1e443d287cd111a10f402a804f07660c64028887d067e0ce444888790c56044c27b83e3112e42f41dc8dd70a32493c482405180a2013c27a94830ac206845c940a5887a0e942f3888d00020aa432786b3101e1f340528729110e13b477c93610ab102962f380010552193c359880f0f9a201c3d2888d107e0144027887d0baa13d444193510ac237bc0968dde80a722a400085eb087a0a642f38b530706116c1d288a110f2189c154864f0d66201c40686f30cc6014c43e93151122517405240538c720154029850b25721354340868326a217942eb889685332d4c02a805111421a4444182991dda14649138fe9112d1a464508055009e413c40387d50f4a0ecc18c869110b61cac43e833f112217d462e889a8d2320fc0008051009e07145cd45eb80aa013c5a983b50bd622a45a983830d22224405286f510f21d3428188871142226c1dd92da8e9b00043708055009e1b442d383ae8deb0004376c63120c51a465a988a90bce000434882a90c9e372c44d41cf8a32073a348c055009e0c641d745eb911a2d4c4548055009e0ebc1da85e70dda21f427a83190baa220c85c86f518991756446887d0bce0a642ea85eb0a32193c23986b3101e1f3434846ed86320cfc19c889110f218ac3768dd7112e15fc83546ed9106313440387d50b391a4641f888721fa216c0e793668c9f1a5443545eb911a13d42f385eb090e458432788070a321e9424b883f01fe49c442d464f89ea458440787cd0ab606849ab885b08da20fa2f5c88d193e221a2eac2a9000116f631092f08abf0f5426944d5a102375c30243db85864d9a1ebc2f10da10a4611e8c30816b11c45c440b38a32135200ed0c30d02213200dc519041d000600e85e70002006c4508897016a02cc2ea82c32002226a05bc1af0abd02d645480b38c0221d2052c8970bfe21d200ec01d016a015402985df016e194200ec89700371a44448801b016a16c405b86530dda17a4450401b8bd622a45a985e70d2221c405980a50d7a20fc448857f003a21a400d90770392216c14581a71bba146414c8cad110500764508625016a0294142883f10e20154028804f05764de43d08c3522821ddc21e87d5075e0c64474401b96a621e434888911142189441f86bb0bce16c405b80b5003a006c155886b1136164432783cb0c760f5c342846f0d3e15fc028804f0b2e447c3e987c50fbe16f462f82910412084c6f143d78c4a) (q (ReplayFast.packedGroup 6 0xe6c07b86ad01d62f9c2da81ef03ea354c6fa80270916046489e8b4f05be22a471b8e4b195238848498212800f0d6407580f70d961b3c3d58e3117ce179c1b881ff0b5a001c0f981f5027642ca003c201106a001c22c865099071a1c5578b11163e2c0427d877b0dd60aec9658adc8f57179c2c386ab17ce20ec6dd842f0ae210dc8b2435981d6161c35580f717ce179c0f781f504ea320c71887ab160a2c1c294847710a2083c1ac92228f5703ac07b8c830bce07d40f78e3128aa1aac5f3858704ea16bc18c87ab045e2c5457b84fb2171320e35580eb0bce07bc5f3858703ea09d42d78319107639cc2fd8ae315ce320c5724e7396562c4458f8c8389de320a718c6ab0bce0dcc7188835269e11648bf4e39961a17bc58843718b0e1aac9a785dd06e238e2737d1ab12b539ae57a84ff140d39a627d8a049caf0cfc0fa8be703de064e3ec84a281ef064c01d9089015203ac0f980f7248a4ef472b4e359cd22b722dac9690bde25b20c9c0eb03e638d407b836103f242cc6fa81930552073486f8b9b1ed63e6c2da89689beb03ac7328be70d5a0a9c08c8df49cd317bc56c4e379c6e2d1a732c2c31caf278c725d1870c7a38de2f78b409c6b03dc89e9432983f307c2f78b3109ea2c3260fcb3509ea2c425e4d03f155d251e6ca8623179117ce05480bd08d10e6e1cd86b110650e6e2fd85f3168503de07585e70d56161c71a80eb073603dc4a385e70b0e0cfc71886ab07620dc472580eb128e161c5f381ff03ea307a4a3c0f701d6179c71b8343128e42241ce80a90156194441a494781d60e6c07b8e310b0e1aac2f383b506e2251c725c5dd1c731aac3c6915100aa3eda4a3c0eb03e61aac075858701ee38dc1a18be7066207fc13a839b0bce00ac15481f928aa00e44a34e3781d60e6c07b85870d56179c1db8e358076422416f85790bb938c63558be70bce0dcc9a781ff000e21ac8b2912e81ef03ac0f980eb17ce03dc5d2c1ef03ea1f64a5940f79c621ac41cd80eb0b0e1aac5f3806303de07d413a94b30a8638d42d6889b240a03dc07c82a90dc641d40e68ba51ec63e5c76b8e1d204e0e5c38e4e359c621aac07585870bce07d45f381ef04ea018c2d790670d9e36ec05e80ab0176491404c82a90e6e05d44a393949c6303ac2c38be7107536ee35592cf106a38d49a7439b8bce03ac21785870d561ac45f38e3128aa0e6c36586cf08d202a42bc80e701c603746dd8835014a0dbc71b883703ea05d413a8c1f128d38de23480e71cd245ba217c42b085e20d21cdce310b0e1aac2f3839b106a4d3c2178e3584021942718c5870bce118c318906707f20aa48de4e058af24ba26a9cbe70bce21ac44885ae9293252427a84f715e925266a98b08928f0734a5980f701f22e6c74c8941129e250c4a494b1128d279e4a681a70356279a6fac8370b1220ea6f7c589211d00e698b8039076d298627d8a60938f43444e34b699b8a2da26f1c2c324ed328e3158ca29bbb00a400b81f68037006c48a4141890e05026eac4ef09f62bda6a9c4f509f62be261dc0a7187534c62408684987f0d042514c1f8fb24b525cbc341094d001e00383b0910b0b5416b80be8c9f064c15a45238d06128228fc54b032e139a1e5c73707950bae34784ed0a3a42f2139c42b259d03ae35881b901d60bac2fa82730a3e4bf4588451f85d617d42f3827301d61ac413283731a62221459544ad88c24222139c2a901d61ab417585f50d621a1c1398265166a2b7450a8373057a06ac4b684ad162211fc8f28b01097e18ac61f44ad835613e407f925d188e1464347810981fe1adc86e8b2b101e121c3978109099109ce07582eb0bea2cd456e90eb16221a3c17585f501d625b40d78c870a3214744fa8b2a81d71ac407581b881e3187c5a340eb85d617d458f86b104ca1aac34785e7209e03ac588929304e62caa075c2eb01d617d458f896d209e20142f392f9142a143c078829b26ce307c59540f1963e1aac5b980f105862cac37b89e3028e146431c8dd509c509ce40287af20a23074a3084ad09e218e41ac8b0126ca176a075c2eb0bea17e45cb8b35163e25b413982a901d509ce0d4869309f2228c44f92f9057a413c5888807101e20448b1864f22e61cec3e6877f0a32148c28f8b2b0ac20b942f180d5048e04d4139926308a12e5e17585f5142a2c7c1548b969aa30b6c080c52102012e5e17585f5166a25b456e81af209e203c3e68d5119322caa442d25f100e1e941178319075a0ecc230917885d71ac417581b88cbf069c15e865e85d71ac417582648cbf13f432f42eb85d62e5c1b9868f25fa0bac5cb8d31164a259c44286b71615221635881b90d6209945cb82eb141e143c44290ef161522161758b9706e634c459285e708e613bc92f88850a324b1c26082a1185934c629a93c2972f37745cb8d53152227c497c8d31209e4a4c6b584f31839377e23892789bbb0aa46ee8b188cbf45cc32f92fa9bbb1ac41328693172e283c56b82bd12ce069c97c91731616197ca0384f309fe375e59292ad15f5375634185dc821304240974b978d622e5c0dc4c7d8c4e31425cbcb3d16321a4c35582eb17ce413c4029051172e2c2c63e8b25010a2134078848524512e5e40290510d262e5c63ed36705864ad459d4b97983e2c925b9c56b05690bae1758b2e8ad7064c15342eb8ad6) (ReplayFast.packedGroup 6 0x25242d180d70bde1f6c2f5481796de5344a6944df81ae17bc2d187db01d62cc434a8be709be4bec19f84f906e2084a3edc61d1682515466543599bb238c2075c0eb0b463ef43ed869501ae168c2f385eb06b2515412f8817160a257c5878af50f0218f44f183db160d205e27784fb15fe2bdc31e83db13c50d662f78e3912d213bc27d8b2715fa18c41ac47db8b4617ac5bf9455042613f471c417f8a324eda06bc00702fe035c8758e6f102e05fc06b85130b462f9c3ed88ad0aae2eee19c8bc28fb7168c0bf80d70fb6144c8778b1f166a4bec61584ed16020ce43948b2a902f2f9c0bf80d70b460cfc1b8c3711d4d1f6e06b817f000e1ac407843b1828e4aa2078c513055e021437081c51862310c3688087102d037e49892431259035e0bf8be70d620ec458881b91ce61a5406b8b3509ea41243ed92fb0c36155c078809324a211bc2388473163e35ac5dd81f11165035e0bf86b10372168c2f38c1f163e0dcc3ed845b299e1d7406b80df24491f6e7398695115a1f6c5804c1f92da39cc2d1817f209220143d786950d62001c238810d095e146460f845b122a0aba60fc8ad215a2c0212fd4d306e6097c2bc875c87631a3c2d183b128aa03ac97d8b0109f62c421d8ce391ce61a5407583b109bf307c97d43b19ce61a5400386b101d64bec27d8b010c62418c15740998a1e48d40e281f503e6143ca2a85ad244a05bc04c80dd09be1f5c1d844df81f21f1441b43b1838a143c912816f013203748a580a7015624541d8854d09be1d6a3e2c029061e1f125d2c50d0c621b420bfc17f174a356672b85a2974b05fc07585a30d1e35641099455174a4bea6acc68f02fe03ac74e8d591c713a760bf80eb0b4651545d2940681d7168c74e81f301d53a76a2a81f3286905fe4b68a151d3a05fc5a385a30d0e142c8778b1f209e201c82f921f160105fe73986950b462cd427c904925f6203c45680f10f9a47940bf90fc9d0b142c30d88ad08b60ce49568e8507593ad6090848510993a763478a15162213f497d80f11679162e2c58aa09d1f1a1c3758809209e4bec34a8aba9d0b42bc2034cdd890e14d49db408b8a0e18d420884070122022c1e187cf112d2dae5b58cdd14093a0e2768a5c99bb13c45054b6b89fe13cc57b4a6196d633745304ce199c229bc27d8a6299c313f427f8cde974b2e94670425fa9a62dbc12f91549d03283c27f8afa9cf351f453e4ccb8c3a332a739c007158d39be3498695180d39ae80480be99c3338427f8a709cd30acc88282d899730ad4159813f197202fa725c3b5076e0dbc1aa4e4385660ad410a8149017d370e2458117029203ea3a1c7431c86370c7a24b6b99ba29b2377c9950ddd290e5a78a01057627f2513cb6b144e0aec5214b6b857a0afc5b54e37829a096271ac9ff057e2a62718d39b098105060a084870fba50aa6edc02709121dca57ccddb15f213e45024df5858a11026a9d4df0f89322e35483731dda1782641c2d305652f66a1c8a8896ff39ac27e8e6896df1aa4945472196de43e45844039813600e22d1c39b0d622f642d181f31b39168e2d1872117b21ac46ce813b97ce144c5f8813b0941168e2f3872117b21ac46ce85a319162f645bf8c830d2a2f1c97d4b7f953a0afc5014a5596fe0afc52a4c8397b2320a654c2bf280d2f665ec81f31951334631a91e897b333445ec85fb0e42001c2f38ca925fa354c2d18ac7168e2c044b68b1f15ba0b143c086f7269a2caa6ddc4ff09e633d2668c72117b2142c5f38cd1246a18dc6a981c517e205bc0a188369aa73344a1a85fb16022d6c50a84ff280d33462fd85f90e42179c59e85a38b0e168a5eccca903e607e42f38ca90e42161c2d185fb0d0e2cd47378b01155e2d6c50a81a917b132a62fd85f9167930de06e8096918f2e6c47c8c368e43231c0f9872115c61c842fd8b108e431c843d5c6b1000e0aba390c721000e1eac0fc850f038a018c4ad816f1bb22e6a3d5c0070e422f1c54e8ab514061a543d54721918e001c2fd903d195207bc56e8aaf158e1c8427e84ef04b228540a38b2a995332a42fd88c719a21b840f78d529b6b18c486d4d53968e40dc12c8b01026a051c19094bd165533460fc8ca9918e17ec65484fd09ea2e943768a8a9953231c2fd903d0bf632a45adca15057e2aba51acb5b057e28d2654c5fb000e17ac5634bc7978e33443118b7e9907001c55a4c438476208c6184bc78c3a18a45be4ba589fa13ec5324b6f89fa13d45064b4f857e0af454d494781720b4c3c748c78d62099241dc4fb15f520d61fd834c8f570afc6ac465f8cbe4a840ba4335866a419a075c0eb0bde2f2232fc03f02e916d60158891181d03ae07589468b470d148334459988618bc5b740f781560252075c61d0c522f1a003c0eb01ee001c22c8fbd07351166075800717ce2e921b8c4830277121441b4007800e0dc434780eb027618cc318861b0d0e38e471b8e4b03de11642f78aab16362bf427d9239261220ac508946125a22c9a22ccb431906160c10488c686e303ac09d8be70b4620ea09dc007027603dc07585b51c721a3c725835906e217bc593930316350dc658f930316550d6671b8e4b03ea0e6c0f78d5303e62f9c2818847246a38d486e880722360d642f7865f1422083c28c87dc86b32d0c5e4820f276a14646da4213942a17bc508413b800e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192630e863d1b324004a3f86490cc51f6e08687d79e7a06360918a3b031a1eae76c8e1f025a3e62311c62320311e2e7418a5a8f0f291c0d78a8a898f131c9c58f5718e117ae95685ea803f007c72147858b0e37ba3b9c6b11b390a6671d82988ea314543a84371a5fe0dc2397c5ff29a51c762ff8b6e814b163c05245cf8c4a173a383c509250d162630190ba866b162419a403580da00d2120c68704811be62418c0a8dcf13b4717466b8f9e220a322c66b253d17ae28890548baf187467844798bfa11e2105c6210415168e1c68784833b067482c41fd830a07f22c2c6251a2d1546a4b8cd889bf525c44b44c79482252c0d78a84895b0afc5ce4451927a0afc4b84423884628e415f8b5e88470aec15e8a1c8817345460e8d20875b0cb49354363929e28cc53a83bd14fd0c8e8b085d710190c76192832313710bf6354837308fe1dca160c05b25710a260948f3c84f350242ce425fa09a4aa20ecd3e503b108ee7b28ed91f321c7470f4213a31a349a0ecd43d1a51056e2a88f3c82af345408689ca821303ac53f84f114c503ae27984ff19e50266a1c8bd909fe33e202dc3410fb2213200dc05b03e6006c362809901d639cc5a3869521ba201c402911b20a251e45a140eb8f56016c04c801b22260afc10980070d6217bc5618b410d2a07e437080f1206e2c3457e90dd100e1ee40758e65056903ae09a814729762c9a04cc0070b46016c3d58be70bce03ac04c81f901d7076400385a300b607d4a2a85b100362f9c2f38a350266055c7de825f03de042412c9049026a201c40287a50f7208ec0a6802b05fa03ac4c18a2926262eaa075c7af0d2a006c36385a307061a1c15f8a9312a221944318a7701d611c408690b9095e00dc07e852f10a6056c1b1423b8d8e131c24b823b057e03fc4c1423b952652ec54041d9800e168c02d87ab17ce179c0ec809903f2076600385a300b607d42c3801b17ce179c71a869502ae3ef412f81ef03be09640ec814d01de21ac015836f062e43741dc8807100a1e9488d905104760afc11289548477284c69b92cd0c29076600d80070b46016c0ab8fbd03de096409a81df1c6a1a54a2a90dd100e1ee40ec82bf12aa1adc55241d9940a284ca5d8a0a82af006c00385a300b607d45f385e703b207bc40b825902ae0534435802b06de08361d991d50759055e0ef80071c6a055c8248807100a1e943d7820d057e08969898aa2841b283450494f11415077e50382bf1541055e36386c50d0e25844af8963126e055c4b241d983ea2f9c19f8c7f0d9e07bc000417f8d620aba059c40b275d016e0598b470d6239cc02d87ab0dc2001c347801b0b4625b40bf850f01e22c4486e88050f5e076458f810d08e212bc28c8c31122a116c11e8ef083b3016c05985a30f56006c5a3817f038a143c3708be724c23f9c11d92350a7a14ec230863704f21f3c656417f92da39cc37086c7142a05fc58f904f100e1e949898b110a162d6c8438b010f024a4c595417f92da001c35881b90d1e179c1b986a925fa2c4407f90dd100e1e9424b849b08de0c643b987d70e0e004c25640eb94e24b0c53b40b381d605442f785f500b6006c36385a30706001c3588ac10d2a05fc10e87ab05b61b84160907712ce03c43c58afb1616437440388050f4a1ee43d780b31632043423890b9095e214c18e842306c502ce0e2850f044a3f9c0598b2482ff17d402d80eb0a1e006c2d18aa905762b5c37081c5246a498431b415b8f0e1b9c1068585051207640ef40eb8bea006c36385a30d6203ac34a81b91676283c4b3815b161603fc86e8807100a1e9482892c3092e51fc58c846f02fd056e2fa805b0036283c15e8ad70dc22cec36392fd183e2c6431e8c1d041e2c9428c930d0ca9016e02d8e7300b603aa0a0c31902b504ce53282bf171d042653882bf173d016e35881b917ce016c4b68b352092201440787690f5e1f340848b1f29e22caca1d81331429042602d896d166a4124403911b01be203c3e6880520a22d1c00386950b460e0c1b986a9113e042450a845102822caa084c6a906e606a487e851902124c44588414182824d9c28c88e680b72f9c2fa8b2f12ce4124402880f0ed21ebc3e6805b163253c4592943b141e04ce0fc936705320b0c28c8c4a80b717d44b38b2f209220148288b3b00361b1c2d1805b141e36fca6d94d51649016e824880f0f9a1cbc4029051100e1e942fa8893111e1a540d490fd2156158457d844d23ca2c2c95a82c901fe04e424d81330df2016a228c69521ba203c3e6880520a220243229297188a0bac0d281ad059224bc22840d7a5da4a5c8e091588037001c00d80d70bde2b0c2f380070b46035c00d84df0bde1f6c2f58fbd28aa2ae455b84fb04be3a3a2f5c0070036035c2f78ac3000e006c26f85a328aa07cc06b85ef0fb61a1c55f8957156e25e40d481f913fd137e00d80d701d717d40038ac0803717ac00d80eb01ae17d42d184df165e13b427b8dd6985718f49b745eb803603ac06b80070d6230ac07885a30bea17aa615c0d70d0e179c2d1801b01d63a143b688070a1617d48778c1fa09e2c622f5d21f1d01006e00d80eb01ae17d426f8b0b0bea13d4597401b81d6035c26f85f50b462c2c59d84fd09f6283c57d845b0c7a414c00d8ad689bf03ac34a80d70bea407459d40eb9ab2168c26f945501d6) (ReplayFast.packedGroup 6 0xab430681f30b521bb415492350a062df4a1a8ce122c22d9440388050f4a1ebc52382bf06c5063604a82db031a0aa415681e715de0b1c70f842506322df476c80b5129e275439689ca858f006c5a441e7831a0ab4154809507ea387c0f38271816a3b620f3c9f913ee26cc4e589ef0d1e3dfa0c6c095055a183430581ef03ea16ac577818d16de17c480a80270ba5063604a82ad0c1a07cc1548aef05b62df42f39161101e06345cd8947024506364ea89cb22fa27a20adcbfd06a502560318094824b0d3c23183050cf902d609487d6812b0b1c0f780b50036025470f81f503e6056c2d285ad055204940c686ed1e7a43041a7809d216e408476c83051d1204a40f390290cfa0f644d241e7a46a372406390b2824b1a3c00d81251f8a0f7439593bd04e104960f38125043642c47d98f3d04a2072c7fb82930e010f761ee867d212a4084307830528b240c21eecdc11c0a40840fec60f2061056e16381f303ea02d400d80951c3e0b6c154868f02b606342a786ed1e7a50d404e8e8903fa1d3435a8ed90252058449f41fda01e387c3f28393212a40a4810842b07ba119c0738ed91f322e6c062415b816a0b1c154868f03e6006c04a82db0d66201c402911b20a210943958bc704e2056c43c947903fa3eca212d00f1c3e1f941c9902908c60cd48e842c7858e025405a87730a2e0d34831850d07f6109228bc2c70dc202d400d80951c3e403c3b987e5072640a48e88ddd20ca1c9a163c095016a1ac4163804306a6477c18282a90ee621e4357898f0cf90b1e05a801b012a387c80782a90ee61a3c1c982c720524e5c5b78e0502462e6c818863d13e113461c991d12051104610d82b2812b0aa405a8de50d62182c2c3801b0d0e16ac2d481f3012a1bb491a943509d6140c20882ef20fe06fc34786b3100e20243d287b9056a04d482686850b8e405437584d10a2e28bc5278a4b0f02294228bc2bf16ea4c4c5bb44d1934a26aca5d89a6882302d41548095031a2e6c6f281f30dda50d420843219d322dec49f894306422502208c6e100361d7c4b64095816a37940f98095039649149a340958a2e02d46f281f303ea16a42d582a90d62182c0f7801b0d0e13443b182fb0d9a458440382b50566376410d8b9b015202f404a84110a8a24fc4b989ad25c626923b1c0b51bca1ac430585ab0b52145c26881f303ea161c0f782c307ae13ac859868f04e240542e388cd0ba5151680a85c7259d09c600d827089a307cc0fa82a9016a118c9cb81231736151417d84d1085211ac054878e8a8b118c1e9843d05b60bc41eb8db509d60ffc347907d11f23e5c7438ed7217a031228bc0b51bca07cc0fa85a90b562f9c15486b10c16161c0f7801b05ea0bcc11b825323fa151427585170b8e40545e38b650ebe295228bc2750a2e07ec84a90050bc9072e05480b903951bf65f3827484e32f1c35a900114a90016066824504e21d8c37e914f0009263e70285de8e8f08b4a6645f1a14e2dbc1bc90148ba7171c2d3d20b213e4b3a2a2c60d03e648542e280bd0dda4eaa0aac1551da910de2168574884b49ec33e843723cd0d7e05a82ad084a15142d387470a16174c15485f1094a1214090835f0f1b1a0c3408d5286bf25bc5908ac906be043479547478a161d1c2d692348e8f010c28586e10da20fec7d18e030cb90d7e590835f1689169e2d3860c8b8b03a490c45a78a1616a491a4545816a0ab4212850b00c60aa42d385c50ba615142f8c4a5196a1a04341837d06f2516c05e890a8ba72f9c13281ef03ea00022e2c6e10b8a018c33e45a78c16183421285a7202a171c28592cf086e49ea2d3c50b0b4e48d22e2c30506f210dc32a45c38c7a4b62212c2a900c62d2c2f885c30b8a19f421284390ba64b3a212c42513e517162318e05084b10943a3863d2061170e5a585f10c3a179c306858715fa118c81989f31c3218e42bc878d0b8617140e580551f5e07a496c8f911e6a0a4c095898e93e7118c819863d205517c66cb83610c1617c481849cf816640c47f1865b20511f6e3f2867d08c60fec8f4428198c22e3205ac2ad15e60ab45d482a9016a25bc5898b210c3a285c6ef81f3057e2ac20c6c6e1024635dc0cd80b9014e02ec0df82fb0ae644d414040b58e8e18343ed89cf031a02d24eccac9021a2c824e7c747016a3cf44ec810d139d276651b8b9d1845273e53c8b9d1aa902d64a989d913e613f405a47db939e34643ed8bfa8be317c45a24ba9855a2d2a5cec4fd01fe0c949d38e52971f3b0c8aa8572971b3534294926896fb2b6c1568b4896df429c9324b679a4613cc5384afda5262bf253dc4f709e213fc53d4afd98720d14288863117e24e0401f800103da025405580dd07a24312545ca1f09fe2e0a53fca0b09de281a53bc7d522363174649800c94bb13cc2788a5c94cb28342798b228c8b191435a41b782f606da523cb8d173a2ea46248b7c948301dc039929c8283050411748178bfe205a51dc50317e6208429a814d273615d48dc84c08427084c8c684ef1ab9220e43e8883005528e6623927518d126564ca83ae946b2fc441b4a33866a20da4dcc08503d6016a4bcc50b210124f615e82bb127124be59d8625168d24560d48b6691cf161c85f4897834e1e1a449c4ef197a2caa441c143032a4aa243cd11103ce0aca431c43f10f20efa429c4f916c9)) (q (ReplayFast.packedGroup 6 0x49619a83f924061f9441941119ba625bc58980ff142d015e70f8fe31db23e647d9802f025a091402b896512aa25bc49b862902be214a002c2ad000a099439680090552022472485d31c3e3b647cc812d06c6057474490f10565001615491110e5a0024156808905b639240888013004e4acc1a9821d04ca174c70f8fe31db23ecc7cc82c70fca04b490185b10009044615680890552444439684a922322e6c1328e1f1fc63b647d98f991e7a1d840bc811081bb3b4c7c88fdd238a3d82004c00903e607bc0fa872d024a022406e81bf038e4bf45f382ad097a0564212867d239e0b1a0acc27708ce16b421587e508490026044812525fa0d3439682ad03da0224092872d01ba071c04b81bf05de0ab4154827704ca0f748dc8dd9256608cc7f18f651f8a3fdc76c80091d110446891811081bb03740f98089055a04940fa8be703de12f40ac81d7084a15cc5b4867c83af02245f381250dc20bec06e81f503de07cc25e8159055a0aa46e490b125fa28ec21282b9029e009c85b92030fc905660448be701ba07d40f784bd0e3d0376092808925fa0ab41a687450ba60b1c61b82a9055a022409286e105f644443a28be70ee607ac13281f105b603746ec92fd069a3b647cc8e1f025a0c8206ec265256e119c06e8159091603ec15881d682b34bf40ac82c300560dd43a74773824a1b8415480891476110e8598947093d05661a68727020d04965f382ad01121cb40ac8443214e204c18581f503de07cc25e81250849110e15681590e5a110c18581f508c61d8c092c125058d1d8e41987ab12b5110e5f38089088607d40f784bd8b0e1c8a221c2ad02b21cb4185c4630279056639682ad0112110c8538813061605640f9842524fe0cdc1bd867c8617022423f86a911ce0c2a221c2ad0e5a05640f9808911ce11fc22185a5084a0d8434284630cfa12f44e78b9b12d9110e93f808882b31cb415680890ec60f0422181f124fe0c641a8830508c64a4c33e8ce50ee6332465d8cd302b232523b1c08908fe1aa4185472d97ce0ab4044874503ea07bc2d0872c8e9f25bc4b4913112d51d16156860c8617128c3428043061504f61a6813c8e5b182c391c7551b5600aa212caf30736109238fc2ad0c15134671687231d7d110e602927e87bb421489b846686cb187c30e8b3c84e3009c1a941ed858e174a09ec2c709a1041e7c28e0b02563c8a04ac44312d5022603182ad03da022404a8107038a1b849648c42820f2f9c154809503da14541b2808902a20ccc0838631206e28cc1eb91fd05ee417409e816f024605145cd854311f238747cb8ed71fea22f47f04107808609940ad8271020e0f72199c51525920bdc84341079c3e3b640178271008614540a882db09260ccc250810710ea1a0434184850e3e0784a2d81210e8a133479e913b0fb60bdc7cc41ed812a022437a813b06ca010c2d687cb024a118c85b82a912b604840f646f583960d347018fa3189a12821b2c60d0b5602220f6c365003607b2327c0dd186107b66598be303da4ce21c8ce1d1e7604a476b4089811202541c88243044d0e460448095072207142878fe7085a1bb46e4846701ba05c47f381470a990e4604a8089044f07cc0fc40898c1a0254a4c83910dc202241638773044e10fc0fc4089812a52641c886e10c1a1b2c36680890fca10f4154877307ba32cc6608be3194a11c427a85210fe9022623190950856103c044846a89a31dcc1134391812a0e4483a84d10486100461844d187224d2c04a4391812a526430682651b4d089e2318226858f0b1c26883910726387a268ce19072a40a20f6ccd5192a111c66041cb8a2614541a6409580c602520c9c2530396080a085c0ab021502764ec896e812b13440c98095013a0ab42e981ed068a10942a2c01b15e510965e3842489a30274012809503c61ca415c8c83029d10965708a9d15e6280c27f80b483270254154809d004a048401482ad03de07940f0860d04ca064c7d1851109421a04a2d84cd0cfa0fec83183d723fa2dbc1a5cff724361c020c9c2ad013a07bc132860d0052403c3f284d11c3d0276156834b0ba602545f381930696010c3ec834503e6027442692930a86329c7438ae1153a01f4501436588c609c4814835f936a269422389ac869702540c9836517ce0d2c02187d9109a12843668511104e1f6a1a5c34b00360d7a1a5c193012a0d2c5f387d9068a0d94154884d08c609c41fa902886cb0ab42d5860c83272f9c15680950e52193c0c98013002e07d413284a31d36129c1b284630a8a10921afc2db06be2df2327cbe7055a025430681f50325183e3b98b811992325452b8689045117c62a183f511f2409a1fac3f513d611144de45d38ee62bca2a2c2c71c3e0e4c81445178d0a2f9c3ec444392ca25744b6947d12c51096653854320590fd6221844913850f763b989b684e309c470f43d98dea193a1b1c9511296254c49d89430d2a3dfa1a7cf991c3e04ac79e42c7a01e401c1cb8e0884a7094c96e82fa84ef41fc40f41e7935e269c4d28cfb1355075e76c8fc51f32387c7448fb31fc6075c0ae86ff120d063611882b880af033413b874f00ad02560318094816b0afc5b24095812a0b6c0c682ad058e36bc70f82a916fa3b6405a89f7129e26cc4ea89cb09fa1a4c3bd8f7f261227bc0f98980831b063404a82db0bce) (q (ReplayFast.packedGroup 6 0x4ec9794609954e13d455045ed9032115a1b2c365125d16fe2df8eec8b8b206489545bb942e2c0c03e8ab08b4725b4223895c878b137c19683c48ad30af49c444d19a0635b41dd8d90897b30d476a447584b2086c826445f8572441424f4457a12e48420a2c509028a1e52228d2ff17860d041978b9281fb03f4374443195ae2b3456a8671159d10962128a8309e2299a212c4ff09e633da20fc6290c4a2aa220ecaad1666406450944078ff215ea201c50b17e1100653f84f309fa2c1a1fac26b174d09ee314827a84d309a484843c58c6a2f9c15984df220e085443883c487e73b9430f8fa887e34d0c20743ed91921baa1f5c7bb2645077628581dd0ca903260648d0c87bb3a7c3f243d19d2637421cdc3270bd90e5e18c92b886bf0fd41af43639cb2399c6de8e5d1c7a3efc738434b8afa49621a4c51905cd0c863168a1c83bb07740fe4089835e0222186c64d11ae4b6a185cb6709fa13bc54042f585ea13f42798b9485f3265420342f7888e1cca17aca1f09de288a179d1db1ac613bc6954089834e2892023c04701110bbe31586c8838f06bc18d415382a60bbc0d78a8c82b305645b88159038d0bbe4d181531491086e05c821b22090b4e27d8e50851338ac3bb41999bb24aa40cc82b484f70aec3fb425181260cb400741c9839215ca126d2451cd1034627f807d11ed013e268804f02520342122c82320fe489211bcf211bc20e24794405780ae2f3c3128bc4822304444a94221894243bc3408c4e825b38047be812d1d79081e7c18f91072637a2102c9a70f6626ba0fece0d039215ea06ec0dd1fd5011e023862512fd07ee312862d145107b605e937e827b04f40c98d9283af15fc2cc41c7857a28aa0dfc1bf040905e60bc862b0c5a2e0a0dfc221200e0e2c7fe41938c4a18ac6864179973218bc66d415f8c5a451a0aec6890d1627220acc2bf057629220a9c1a9034e31e20a7c625104904f631386251a0504963ec82c0822327b40d589a2820726fc313862b13e103de27c8cee81e724f422840e993ce267206ecdff07123fc2066c697265103261938d3c816704fc05940c58d9a0be40b840b385a60ad2044c0471305015e314862d1b25011e314862d13e1001603180048083482c26240318a7615ca004c5ab0c1100160028be70112002401886e120ca01048c286e1038a14542bd857501d214f43354041801200140188be7195a1b840e285150af6117c22b87ce80630024002851517ce0ab41548089006240dc17882f705ea01041a4824b02de0ff46ec81ef0b562e6c25e895b040e19f41a591a7003602cc4fd40418c6214540fa81ef02de12f46ec804080630024002803105ea4d2a018c2ad00120014132860d1c3e3f8c39c8ed90a2a054483a83d705ee3fdc45e8f9880130014004803103e6171412181f90009010630587850b5d00c600482f3000a00c40e5804123f900c6002800900620bcc17a850f0af615d4074842d08cd00c6044800526660ab4306830a805b0a2470f400980120014018850f0dc24dc40168242806300141138008805b3bc46184009800a0ab404490eb0012090c3a2813c8013001423181c50a1e1b846568575085a00145f3864f0f9d001600282ed005a07bc0f98008805b001402b8031019a031439682ed05ea0bcc15682a901ba087413d908704ca100c88790291f323fdc70f8e891f664084064817b008e00b4126871081bb00c402b8089008639240ad40cd87e60fc2062c3fb266d00c602b872d000a0bd45f38089006228cc19a86ed1b6a419c24582370cfe161c3c28ce903f6480c12b92c68063015c396800505ea0bcc15680c520ca09948078f991c3e032c023803103da0bcc7cc82ed1fee05ec13d821d07a644d407b936d08263a2488a9030818f27c419289cc818b015c00282ed05ea0bcc1548089046e4acc06281fb056a376408180c7019a1302062d2b3000a0aa40748111000a015c07980e90552443c11b872d05da0bcc16d918b018a0ab413240c587a603742a78ed917363a240628f9881bb4db45cd8f3d1fee3ecc06e829313190446892811c81ef10041ff91fc81e70fb41f591fc81bb40840fe8fc4819b44e4186841d08621aa49d983d080af1cb40028be7055a022406680dd00ae07d40f781f3097a03cc182918506f503ce33e842481bb1cb402b82c701122f9c06681ef03ea12f400282f3055a1d8a066c00505da0334602822d05650336002872d05da0ab402b82c705660824116860e818f15ec2b9853d018d015e00282ed055202240748df305660ad41288dd9107e1302017c1531ec10026a4282b2800b1cb40048be7055a0aa404484a9000a0bdc02b81f503de24cc19a86ed1b6a12f4853819314d60dec5b7867d1066387c7f18ed91f66406c814802f082e4f142d185bb15e62b8c4ad8a0308ea321202bc2a910f20ab4132800505ee1cb400482a9011239242e980cd20c641949598057058e010c0ad4057a3720bbc0df84a90ad20fb4410814f00ad03368538b6f058e19f402191df060a429202bce1f1fc63fdc7d99021205a3cf47b280cd083e03ca002c72d00122f9c15682a901120b6c00281f503de07cc3188933066a1bb425e820700ae0e6c0888833071e0374092907301ee0dea092cf8b1d9204b44b740dd92660e6c0888833072e04940ac8dd901b905661cd8b9b12dd) (ReplayFast.packedGroup 6 0x1dc473490f10466393c1e688f112b524ee031860725663774090837d0fca256c5cd800523e2093247ec4a3094e1a0436686be87bb0f7449d48c7857a209213ac1cd118e073447e406783e6019c13a8005055e16b4497c8df03f1241e39b926480cf07cc13a84cd176a001415785ab000a241c126867d015202f403384670dba2e9213ac27503e60014157892f127a07cc002903708c63bc428781750ee202f4126492f800a07cc157892f127b1b740fc492f83ea07cc002903703f20364126850f0af615c405e91b084eb07d40f78063000a0abc497893b1d3e1f9435d86bd0b4216a434282750da2097c0538c8c92770b1c80a86bb1da124be00281f3120f018c0cc824d23e223f65cd895a91ef1a6c2cf48f392aa2564884896c86572bc4565832b153923c60278ae091af3aac6f381291ddd233600991de881f26bc20789b091931b346f8817303163602460c43b233522f64a5899b26ea279232dcaa904d62cf2268cf0f1f263e8432d8f7486b713441ad485392da25541358958837f13ec9424067815202f423581bf00ce19f2428d13d16da0aca41fc51d21ca4bb2339c5070ce51d1694b90e325d911663a28458880f142c20346efa8aa116c9ac863106761bbc0e948338d662034379830c8faf160c75247b3a1a64bb2373c3190dcd1eae29085598ab24afc8f747158c7e1c523c7c1a714e51e2e5e486290c3a2ab23c2cadf057a285a3b9c96f166e285ca1d8b208df71a24651469d88e61bea21fc43f077e0c641dc8bf888f711ec58484ef164511ee276847a8d2b0e6490385d6897b18f425e46798d2e1a6458d464f8c4a18b455745899a162c322adc95d064e257a256c6430d8a20cc96684bc88a74d0c1e74443977e26140d48a2a8883190c8c0440f935226b420789b4883b18fc8c0440f8d12189418f434790ea0d1c253440ba3ae0d4425143c596aa4dca19ec50714710ce631f92e6863f1a7431f831e86674254229840e863f14848c040f794f603da18ec93709e6258a07bc78b0b1203da178c48b274101de03b8073047d0246048833d001d08162318593069a08141af900684c302f413083790bc90a5e045817e811f14540478ffe816b14540478ffa8117006c00c808b016a0a46370850f052102d604581f103d6006405a92ff10e902d605a9161100e1f5476a87aa811702d400c8593063e022a05ac019066602d2084c51525fe2eea05ac019000a022c37081c524c1022e0fc801982fe006c8b088070faa3b5405a9161101e1f3400c8005142646dc04591e50672042480f8b33052e147460e846d13a90a5e4ef943b1a8904265f380050c6a0a5c084408b81161a3c178831d1a42193c4e5431d993e2ca2178cd611a521adc4f4408b97ce001431a936b052e4eb4045833d05e20f1214bcbe7000a115422e87cf220e39aa099c215017d04269d6808a816b458408480b50d1e326c5574109955a02d68b088070faa3b5405a85930aae001400c921f22c2201c15f8e2b161d02d68b08a130d1e326c50a406194ca13e4a0840198b26006418e817f02661b148ab86c70b2600141c180b503e207ac00c81090d1e45848368807101e15f433b85810faa1f3447888ef19f22fac682859d0e4633ac2208db90a420b2416585590ab6018442841338b26042414b81331a5d0a5e2c988ac83af0c640eb40b58b26006418e85930032042405a41339f76026205aca0515f22a7c9d480b48033006c14b81f103d618ac08491570d1e458400c8807101e15f42c087d50f9a167418c840b14262f9c20e81330e461ecc64b90ab0a4206a44ea41338d623654099844705d635ba20ec1eb03e22f9c3ec9161100e1f5440287af22ae35fc60c89e90e46352c1de8d610a0a09e2205c62b22c2201c3ea859d064e203c3e681090d1e00642c0857d052e07c40f5915711fa1e3c69a8d290e4634542908c96852f042431586870d1e458400c88070b021072099c5051a624804357410982120c74099817e82af0c941174133800a04cc0f581f1052e0424456868f20da19dc2c08cdf14c61f5c4e041338f0a042434391611012055c36387730265055e5e88b7f1a5d04260bf801b08861a54002862b22ae0064359857d0cf2160440387d50b3a0c6419381091a5e12b40f581f102ae0a5e5f3812482af07c40f588050ed21a5469a88fd0e46102c699823305660b0c0ab8296895b251c859849f11e612b4537410999c223cc0844443800a110c0f581f10c561a3c8b08019100e16043ea88c10b3a04941938bf6888718dc699844290674b1470987d286974e4c1a5933089330c9c24c4827800e2d9218ec5f51601081618e8204903f2a2c27d84fd1439155621e85548f1729ec3c5458989da29721abc58906ad1fde27789768feb189c68947ef857a49ba3afc61d0ebd1f6e5f38d7c8faf13f464247d185b6279a3ddc13b16a5155628c855480c3034c03047b39b062a4c4fb943b1aad1eae5998aff0ce22c3a3c7cd831a1219c469c41cf8532073c9b347858a16133a3c0c3270b391dce5029309153d19ae3e7866a82bf45240af913e8ec718f46824761880e1d3e99f853b10ad1d16314862716bd10de21b857a8e5b18bc67a403181b600c238fc3a50ae11c4622482ea81871fbc061466b8cd632b2374d0df040d19fea4282ed85da0aca327c51d08d9193605387d08c1f)))) (q (q (ReplayFast.packedGroup 6 0x478c01d908900ba077415180a31fe603047f58063074603f425481190d0a316c2d08ddd043a020c73840fd87b2077203fc07f01c645e203fcff300fe017407e81a51fed030602f8ff300fe017407e80c1034b19840038b4a81832ed41d48ff680ff465c7e54053887a39c403583e100a61c2470a405d834203f4157919705f6452c6f886e103ba3764713805d00760b7c8448fa501c6283406081a1034a523c85484cb1d76012c7388ff31eaa3f2c7f8806b00fe105c893405da29606840ee8dd91c4e042c07e82af232e0bec6f886e1000a0e8425d805c81fb0aac07e914b03cd07f626284c1090e42a20f3c1a103ba37640b640fda296068407e86dd0076018c844828b014602a405380e3080e15cc15581dd0336047425486a5124212ec2e292b3043a0c0a041c0831fe103f615690e080a71e0c7f593991fe2014c17f80fc83c325343e881a918e5077678881271d7507463c381a9112e31da0e5cbe7114101ce03980790819072631283ec837f1a2c74a41b788e206fa0cac52109ea11c49b78501105220bc3d287cd11964b0a0c2c33f06e105de29a850306b9057625c84b3212d05267018a871f46226a085c1210246004c053908882071cdc1e490c70ca503761d8854c812f0ce44b64067928a274a019c005055e019c01985870bfa025a019c005055e00cc03380dd0206074435188fd008624ec0fb919f03ca1c9a081c51303a21a8c35e86d121d2148ca4c8483090a010c49d83512452192c1fd840502ea05cc9a582b326be070c13088c10755037600282af0066074403386a30ea6037435f86cd10f21c9c2c7858d0d06001444181f10436093405e92cf051e43342ef40dd800a0abc35e80670bce00cc1ec80630d46001406e8c992696118c08190150be24b3c39b8b9a8207150c653839103cd037603186a3000a237c287861b02061ba421e80dd058607b42cd84670ea22cf458c8b3b0d32170a06ec273000a018c15980dd0466000c56082c515ad040e46f861b0a1e001408182c303da166c0ca83b10a9a15c421e92550006331c5f08cab198a1a842e1410380c600141598209046612f45b0800317c20b1461940c7847209fa04bc6a30d0a1c9c3c6890b017a4b3a024c1a712b500ce00282af00ce1a8c01986bf0d9a012411088fd09420784021878d090a169a024c005055e019c35180330d7e1b7436686cb00c6025c0248753058e09cc3f240978d4607cc405847903ea481484a92cf04e6042a019c005055e019c35e8033012e4a4c0639293000a17f403186a30206010c40c835119a2192c22f4103a5261a8c74d84a308c6405496780bb04bd031e1ec8274812f001401981cd055e1af403385fd00c6012404b8b9b0242048c42a8271272e428480a40978bfa018c35180971bba4f7c00281cd0bce102c21e82730396131c08189a0812f00142fe85e700c61a8c0f891df012e4dac0ae81cd0a8623e48068e1d1f2e031c1c988bd020716149aa4097839a118c10284c7040d012600281cd118e0122019c005055e1af403385fd00664a4c42680850906142c02186d106a20fec0ee404f95462b441358b1e8067001415786bd00ce17f42f380630d460f640198ddd27be013c16181ed0b364b3c3e2850d03fa093421e91f1173623ca027cddd27be001413f88790a9e179c03182b505660824878804f07a6093405e91f1259e2e6c25e80dd03960d8c0db8e06809f0014081881309ba372424f86371c9d00ce43c8be70bfa1a8c00281f1127a00cc0f6859b22a24b3c23385e503fa151c0bb8503029215340e44033800a025c0f891df10f2153c2f38063056a0acc104822d04661b447278453009e15b426e82730ac603740198185031208da26ed0150ae61374850404f897a2e6c83f804e897b26cc4da84bd135d013e5b0804f17ba0b14614481381b615b43b886e88adb036c2b692cf20291f163e2846720291f161a681028e4f1a143e2945a8e0b4d2c23146e9a02a31bc2b8440b839a1ba21eec0bd22f5019e5f38066812f43c404b80a91cd109d600281cd00c6329c5cd89ad127e261c97a8990809326b449f89a7130e26444d482c50e0900ce5cd821d1c0e0d8c019804903973e0c7c583891bd1056e39b88128207256c55a8ae50e4e043478f406780ce0014157860702060f745da84cd008624ec6ee815b04ea072c4118681081524ee02181eb03961bd41a390770d72477a411c67d0d7e208c36e890702e90f760338607000a0abc03183dd00ce09d6002827481cb039405c914484eb2bac5788ab515962bb41628d0a8207019c3038005055e040c5da84cd1276010c13a834d02b6477c31a86b90da20fe433e42758206010c033893b099a2ed43038005055e007413a81eb0fb219f48eb846284eb0014157801d256604845da92930a8609d249ec6dd20c909c60098270927700145018af112b62ad45658aed057a069c162881a91e30acc12a8e688e9b24dc27e895e8e571a243458b0a881f2afc0868b168207019c3038005055e018c47e83dd02061b740e6872b118e103c49f82bd1321040e00282af0c0e018c1ee88fd12761d340e6810326d6150c65390df1f2d040e00282af0c0e23f439581cd193a040c463c3d917351d368328005193a1d340818063033223c45cd4103936a24fc4c389b11322040c46348f1800a066403180db23e2) (ReplayFast.packedGroup 6 0x2c445a585e30dba052c9c643df85b60a3429a89f51e8e0cf60bf8b4a86370b1434d868b0926228c44f8b35039e06bc8468667163e146428e8b2b090e11ec4fa8a1501fe15a415e8d1d1a760c6c3bb877d07be1cec3e6833d160111ee162869b0cce149c29287a30f5a1e94828877f0f924cd417493190ac209247a442d3890e1b742818f47034a359214ac2ad15ba0b1414684a9021a2f5c59a829516860fdc0194295821a11c41568add058a1a6c16987a320a21da43d7829526690b4e2d882ad15ba04341628bd7166a1b7434d868b2626285446f861b08f62cf43198631155e2c0405382bb05a511ee24a8751160111e601e86a508f22cd497e83f7162211ec053933488f70fdc5a186a52186179c01e8b3d058a20a441887d50efe3f1c580850d08b60a2c0d08dc7014e2d1c557863514ed11e64b682c5051a11e487692f5105e28543e690eb1a362c4223cc96d167a1a2428c851d1656121c9d98dd909c6397c2848b01115a1ec450a442d85b61e240d092c921bd0f8e15583f71a9200ca11cc53b226e4d6a024c3e3000a2b2c2168aeb15e211e455a82390d3600cc0248d490bce3ec45774049809211e401990eb12b62ad434d8005159608e457481cf035e199c28c851d13ea2b9a23cc2ab07c511a615d8212885b0f8c155842c882f0dc42d58466865706ac6d182f68093012419587a115d50cae0f98bc68093280c1f1832b0bce012420b8ae308cf0aac0198461a1de1b347544049800a01245654417800a2b2c5018db70eee0f8c68e82ab15690cae0028acb140601240028acb14060af41f1832b03e62bac5778d1f09f213fc574893d15c10cae578841706550f8e0028af308ce151454e8af107c61182233c1f30ba511863148ccd15dd10b655a869b15e2105c00281f315960f8c54e82c5175d105e31e8aee8273035420c8138881b001c8b0440b8b0616f2203c2871dd105063d287b90281101631092ea878b1a7c31f82c507890cc61988f1c87db0d142888000828b08741839161100e1f54404826b114a0aec343943516022d94628839109d62cac50a83ed028a28d21f6c0551dfa183a096c34f053a04b21f5cf071bfa04a475c404b80962f9c306860b03e607bca59884708ea18340f781f50096182ca5985a10b5607cc2f38be701da1aac0318005283642cc0fc856b01f20b542d385e50c7245545c7901503420caa1f1caf107c62b2a1f0cbe7150e226a1c8c2bf0721076e2e787d50fe61f4c82886250c7e3f4c96991ef03b6344433243bf8cca1e7c3f843b38c7e17bc38642218c7a088217dc7ab0d861c5201ec60300790be62fe82fa83a7116c0e9914b05f10ea654a8a830776299a1c8c4ff0c5e1baa10cc21921e50db60128e3685fb28cc1a940b5842a02d2168c63d0a2a18d41c842b786e61aa468782fc84fb085416882b6841b07cc65e42078c3a18f48a6414188e605020fec0ff141d029e0539186832f09f4478415d845a23c208ecdd90336215427140a78c7e18f45a0403d8d4a057401e801309161a142d2820c807b05746a486a51d521b2c0cb80a71dda07f401e85ae814f065c01d9089014e0aac08e419782ba3524352819707660cec1da842d08d2028c0fe886b096a425a0cbc15d07660cc426082ab238e20da0aec2ab02ba0db475486df0d4a2f9c0cc84c3091620da0aec1f51d521b2c352836d096636cc2d7815d09761b346a48197197e2d8c8d4802a832f02b40cb820700550e8e4aa89590e3625b21d0c51f0a850e7e215839f10050e4e0868a2c872316040499057087a1a52181c7db26ce0a6416185190671073e39081cf043a07e2109c69f058a18fc83741d98dbe40da0e7c2f30c1207cc0e783030e16084c00381d8839f0c0c0e7860903e60bcc385808b04250d8e4828845077d0c0e4a4872125121822179c6091292073c339847a839f1c84181836307220bcc5ef81cf27a10bce18183630c6a32c439041d985e60c8c0ec43918e42006c5ef863519610d8e0fc872086bb0a340bf4339800e4da2181c60908f61c8415587da85ff17742f0843922e90bee35186be83c3036c8f883ab234203ea0e8c1d1134103a60f080e8827304e482142f78c4e0bda152c6290e364b34834428f8a262f0a13ac143031a2f2a139c217000502d631a8871016a218a130c871077d097e0d487448167090c7f3842d000a02cc230866a816f2cbc58c8521167a02dc507896704be43f205bcb3d165e2c6405b825f8f8e414413a40b7967a2cbc58c80b704ea2cfc58c877b105502de59e8b2f1632148405b8c9715f502de5978b190a42097c5758261161609cc36f8b3d15ae112413a882f0f9a02dc4b3427598562cea139c6352419098612f8aeb22fa2cec4178c2b1679097e59e8521012618d459d85eb18562c2c41784f50f9a47ca126c6990c7a514211cc2c5156908de25f84c1091646e2110c52127064dba103c68301f508166a48c6308b60faa0f3c1a909f215820eec4cb0a8507568758082834b143c4108535054a15c207ec4fb0b3d030623b852923fd020e155803280ff006c7ae405d8c3a006c66640598c7a4434a754053871a014a02ac65b15ad014e37f805880970014157403780fe478c060805d229600ec16f806321120e8c0ee8feb1fe63e9405180a70546012c041868300aa03b40ea8ebb006e014a041d14b00fe)) (q (ReplayFast.packedGroup 6 0x4ec0ea895f064a1b1c362928f10520aac4ab9133266904ee00289590576255415e893700921b1c362809712ce25bc2fc830322c2258c4038c1d0faa1e944b0815712be144c23f8278812f025c09d8145034a25bc0f98955057e0aec49b8959038a1b844b5801b0ebd069604b82ad12b20aec25a4097840a025c4b081a512de1a4c0a2868721ba20240e9895d0c4e31f44b190ad1902257a0e9c09702760814318850d28aa0cec0e94205834a25bc0a281f3000a214c02e896a834b06944ae813b0dba2e9409d41b78c060a2c8cc8204834b04ec0a286dd012e258431381a512be1a2c0db84fb00921db41fb8603105225a435f863f0d4e255c99a8236834b04ec0a2862707a61a6436e8357009211140d2871512d20bee35185fd2185069609d850b0a3214a432a92ef12c610a49274097812e4bf409d409792d6025c4b7801b027606940a2876516ca01744f1874d04c60b0c0f98cad10a5069620b8144812f257c3458145034a025c30e896a834b04ec36e895f09f61d34277895d034a258a04bc13b1a9217f44b4803d0092051404b843d088a2574286935b0a321a5c20e4097827635242fe89690bce025a17bc2bd046d07660fa88908277051409d835f12c20bec195840912d207cc4aa841712ca0bdc4af868b039e04ec18f82bb03b22562195c41712ca0bdc4af868b039e04ec2d183350d4617f435f86df07450bee4b2813b126e0bec4ae83350d4617f435f86df12b20734195433592ca168c17b835f12c2073c3d5896885f725941af8961027610244b482fb0092180c19d8335014e0d84290916d205e00ec61d908885f70bec4b24409a8aa020a1afc965027600f4024844905ee257c352868b039e0d7c2fe86bf0dbe105c1d1c1f312b225541d182bb102a102220bc62909690d7e02484490d4a25a42ac85190a3a258c24393b3097e44e427482ab1bb10bde09d896506ae105c4b0893312ba118c1af81451b520ce449b82f7046d105e4b28417126e13e40a2813b06ae01244b28449044225aa20bc33902750bee22486990a420bea19cc357082d04ee4b7925f100e0ce44b2896f0d0e07cc09d893712aa188c4b5433992de25940e7833912ba05142d186270d1e0bac10890bd12c625a4290858712c2121c354909703ea1bf225ac1f312a90ce6318896f12ca051425a804928aa0cec4b4801b067112d62fd8449040e25aa19cc68f1fd214744b18507106625aa169c96b067225840a285e907a615fc31d92fd12ca168c91e85d706320eec1694339828a17a42bf83390dba18fc1d889630e520c64474923d0fa610f48288eb30ca90ec627884770a523a848f788290faa1ee42af85ce86730f4c0a289650b460ce44b1851b1d410ce6394831925a50b4e3948962846f0ab44ac4145828a2b7414a8237158d05160a28ba8852b05141558b4a828b051459a8295163e1484169840d0672201c40782c30f721f341d88add188e28549b382b51c8e2caa1d8c2a905a70a5458f8ac7096a0b4c002808b167a006c0c2868f07621aca25ac145166a37d456e42d385a605445888145166a0a546a88b1e852b1ac414a84b515ba12e40458b3d03e605140fc44b9896a0aa456e44b58d62051459a82db0dc608dc563840d101e1f34169896d035e4a5c9a58b2b177214240a38d2485a71ac414a4145828a0b4a24ccbe71b1908161fb820484bf03fc12f43478a260d1a23dc4fb093103c615480f088a3144c22843df85760f7a23cc58f1b95100e2778c2e87db1a6436a4041891201021f5c6270cd10f7e314924886372f9c65c4145828a0aac14ac29512d905160a282d3958e0b4c56e8237846e25b20a2c31b028a2c441558b4b1126001c1698add155e0aec3c58b64863707cc59e82ab06362d2a0a2c1450a1e22940f8833d83d619720a2c50f05a62b744528aaf04fe0aac3fe8b4b12da2c7c003904f100e1f5419e818503ea07bc1b8840300c600ac1f685ab29e603d40a283ea867b2cf4327859d06320212169c2d3114a02ca169c96d055a0a565a58a15067a2c4407f925f100e1f5414a8b3d0032001c169433d96960cf45a5925f076307cc55781ef03ea1a1c50a88a510120e441f68b00867b2cf400c831b800e103440387d505a73b545a34295942a13f40f9801b16b61e2c3224237846e06bc0d38b35142a0a5458882d30ffa2c7a169c29516220c6c6fb882b0ed60b1423d90d8852b0a5411b81af166a069c50a850f03420b6c146833d0dba11e42ba82d30a322cac6fb88290f721c4a14ac2db051a0a5458f431b8a3208dc0d38a1506362c7c294890f16550c6e11b81a7142a06bc3fe8b34846f08dc18d8b34846f0f7c58f82db051a0ec459582370a3214f46fb8fed10521b1c15e87b9142a1ff49548b11026a373a11bc3df163e12d411b87fd162108de25a83b116560f7c58f82db051a1a2c27782af0a1e0b1414686a50dba4d6c2ba8e4508f208dc21592990c3649545e08aae896b0ec459583df163e285468e87770f4a4bf484c8b1086370f7c58f854f06362c4425a851d1656141487744b5a5ea43ac50a43df858a0f7c59a8521092b1bc423dc67b17c90f7e1d88b2b08ee14a45f243b185b60a3423d83df0a720ec21efc47b07be2c7c14682db121e2c4414ac295055d11ee1ef8b1f0a060b6c50a82bd1a3a3fb43bb87790a321e944049313209e) (q (ReplayFast.packedGroup 6 0xbb428786dd05f20b8c89c816f02d205d473a929b202905be0b781731cea1c9480a42e384ee0b8c0b4c50f0dba05a41d3843709a90bb62d6834c8583094c1fb82c11132237c035806f05da09dc731844b0dca4e6c72e8e8b0b7239da176c06d00de0bb40b482e31b623d3a176c50f1de20e9a171c06d00e23d7a160c6dd04af40dc3a88256856f0e24024427780e201ac73d425780e201ac03788b711a224b449583df0eae1852129c2ad115508ee038806b00de0f949368614822f045c1558b44822f08ec5558117081a20443bf82bb04ae0b0c12982e284af045c20688070eb20acc10487e10529094e1358294847707cc59c8b4102af10343478c9b0529045e1548ad8819f08b408b80cf02ae0064206880714022624949806082af045c347862d040a1acc40387d502ad045e08b822d8552022a08bc297019e045c15d8a010d620a5c08b82bb0dc6001c2c9934b0861045e00381cf0c5a2d92067c1510032001c15f862d1a5e13e48b088070faa3b54599405380e60aba017c3d111ad002e5f381eb252608ec875927f06820cbc19f831923ca0e0c039847f095200ac16090ef0d9e1b3411685b10d520adc1b993110d8242fc2298dd9022e14648548565055e15f42a4923121121d7412984130bce095c045827700162a1452f8e791521002e46188010e8600bc0058367019e1d2c381805308da01746bd42779af227bc2368a8e84af22b407b835b0b321f4c3db87df04ee095c54a8d751caa135a13bce990751095e9ee8616845b49fc1978073067e11fc22b86a5055e08ec3028361045a273c0a2423ba4fe43ac7e8805f074a0d04197833f070601cc0f5929325fa43bc2308be704760adc12b9310847700ac15786cd0d9e370c13b822d1a0206e411d422d845a0bb21cccfa700550cae5f3832b005501ce0f9807324fe1ab423f90970bda467408c82df97ce226a039c47f0d5a07cc03985ed24fd01ce0f886ad0812334403982df02320a9c31a851107ae0e62039c4090c6a144423f92d70d5a425c60a909f014601cc89a8a40881311fc96b81f306a249fa1d1d0a108110b7e0f993310746144c28582ab0b820b7c00282a1039a10261328392874711fc252847f03e64ffc00292d706a2421c1ccc2ab25fa1b8a1c9c34f00fd054e56f8a170ad22cda088c15302210d7e82381f886870d0c1b985ff0b0e11e4391433587e607cca1f432b83c64e3c85a419b96ae066c2ba43239bb24ac4260431d890e413217bc5ab0ea50bce33e84cd058d025e48e80971ad50b4e78181291bf50a3e4a281a907250a2e0a290df09a109e654f826b1599074e7b88f03024e3ada044c089127225c40d5897c8113022448a8a1a82734bfc14741098d12411202dc50b00b6129a04bc61d00364584347863d00ba501c4068c5f2216119412384ff0de604e4331409586ae1b7428592ff1372266203fc07f0212025c4b380951a3e25aa03fc07f12ca04ec0e784ed03a504260a2809712ce17d44b782ad12b217dc024807f003a189409d80950d1225ac13c821d02120bcc3b682f684f301fc0fc813a80ff01fc00e809712ce04ec36e875080ff025c4b3896b0b020514312807f12dd08de6e68319293100760a2813b012e259c4ae827912d60a2c4b28237063a0b4c00e87bb0c0225a218ec095012e259c31286890dd61e644af855b1e9a172402483f712d10a2e4ae828b12d605144ac8279012a025c4b386fb05ef20a415594eb12ad0a2e1568278846f08dc09d4279812e259c0a28625012a1a244b785f522c2201c40487d50eda314427584fb12c6257c2408278846f13ec278895f03a719b44b1413b828a074c156823721be25640a2809712ce189409d874d126e1a24145871912ad0a2e0a282ab03a508de0a281d3051608da0e9c09712ce189409d874d012a074c4b7428b812e259c0a2862502761d344af8095051625bc18e86a307ee012419282f721350c7609d874d028a0a2c4b7809712ce189404a868912d20aac412895685ef179c861428b812e259c312809503a717d45b2413b926e025c4b3868902760124002895903a617e48b08809028a189498292930639074e4b782ab12ae04ec041800512b224dc04b89670d12051431282c50ad24bf44b2413b8276074c4b782ad0556255c0a2809712ce18944ac8937012a1a240a7871912d20fdc86f41d38276025404b89670032001c5b281a58c4a051209dc93709fe0c74956895c812b025c4b386c5012a257c09d896f0516458440387d502ae24dc00c82bd03a5055e6fc9498827704ec04a895f10860bdc49b8513172e0ab443a895903d60aec4aa4095834a0a2c4b78237012a0694145896f0bce04ec04b896710860b6c15e82bb02ae24dc4aa89610a2a07c413a8145055617a430889690a8e532204ac1a5012e259c04a89690bd2051204ac1a5051625bc15581a5051625bc15689590576255415e893702760fdc3ed80948517025c4b382058bea05120e9c2a912b106960d2896f012e259c0a2832312d5069604b8967055a256415e82bb126e25540a281a505a225aa0d2c493055a256415d8145034a259404b89670ab6168c1cc896a834b255409d809712ce210441e83f7127a0aac4b4855b03b6255a0abc2bb12aa24f44b2842d0556255a09dc13b0092025c4b385f7028904ee04b8967009200144ac82bd126e) (ReplayFast.packedGroup 6 0x7e182884b003e02ac1bd837903d601cc16f802321ea233200fc305109600fc05d82d72722007c10b82de807f0c141558be7176a212c002803f05660ae40f981eb053a226c07c81430bda07841d1403f97ce085405f83051096085c16f802300260c140f990f1022617b4138835106ee1444199402397ce05840f988cc802f00fc014802700460c3c00b88a1062203b41bf80ab00ca3a7c163803f0356482a051cfb9098500fe01f80a3015f0aac02540a380c60b1a01fc2ab23a2480c119823b014600fc05782011f6e12dc08c932f2966508c015857d04ca3f8c0f88265000a155c1838f5d00a9028e85085cb096e3eda01fc0a3085611ac01f91d1014610ac11986cb0d9e2f9c05f853d0aea0eac15a403f814610ac01f8be7017d00fe8e89203014600142158233015a046c7db81ff0ba2176439184b3007e08f40cf816d241108f68d683ab045108ee002823b015e47ea11dc00504fe0014119920323a2028c11d932f096e3edc10082848477480c8e8858f0ba23edc08c81f1005508ce051842b17ce22120b6d2c102da145487f412d8e46161c0fb40a381ce46b490191d1055608ec051848b02320e7ca598fb705860994096807e8147028c90191d1047a228425b8232847b07c400a80a904660a74208423b854208ce07391ad04532e6c03f41ab8d4e171c30541a9835606a40d38c648357265c0d589da83b72bdc1938b0683470d7c43e418d9ace0fdc6ae417599222a920b0c1f10fb105068fe827e822708cc325411182860bc206fcbe725020cfc0fa81ef00021b3c63f8b450d2e07cc0c287d922024eec042872913ba507c2a1947502220aa43578685062a0d846cb902501be3b74746918102c20ea2088c111039a0c1c13f8f7281bf16ec6cf40cf952e18f454a408d806a076a038c68b23b901be99d840480db050421f87c924a501ae292864708c901a634781a30a4e321a01ac069006a01bc477806d100e1e44035823d11f501b6114808c80d701a401a806f11de18ac04680df05b605fc00d807100d61f543c8806d0632044c2ca83e7113215f427886ab1a62247a036c7b900da4ae4067406d806a01bc477806d00e211bc240891f09e21362067c069006a01bc477862b011a037c00d807100d6033c49388b90ce213dc47d9161100e1cec3c8923f07ce21840b2c319027101be034808d01be0b6c0b2817e806b01a404680df05b605fc0b28931011a037c16d817f0d6201ac037840d100e1cec3ac83df117218d401a89270dc648fc83a8860806b023406f82db02fe01b4037840d100e01ac3ac83df11721ee43ea80690c4a006c038817510c200d448f923309b623ec1a5890c82eb023406f82db02fe103440387d5101201a4312801b0d0e36dc98288fb09e6247c240817511321aac342857d0b2a0c64394417580d2189404680df05b605fc20688071b6e23ec3438809260a13cc48f84810faa0e5c2e74069811a037c16d817f00d224ac20688070eb205d40f988b880d3023406f82db02fe01a43f38809081901a604680df05b605fc0c6808d01be0b6c0bf823b113201b4038892d081a201c3dc94b300d2248c91984db1202239c488406980d2211a11dc07100de186206fc08d01be08a611486b300360232114c68f0119037e4398807223608ec11480de847b01c4035862b251908a640387b9101200140f981ef03ea08f44918229125222ec0468687126207e43118864845322ec046868700de1bb447a822925a2219211ec08d00d201b4038923327fa240409289288477201c88d807100de185444e418d811a01c40378f51081905962069241248502361298873011a05940d3884082cb023415e806d00d606340b284f309fa2224949887e831b1cf43be818d10da3474046418d855622aa046c08d10b9060e0d3807e82d31a24177413385564aa201ac09300d2051c8678cb7006a36b40de83c3026503be2848147252207c413a821701de0e643ad934523d50236455825302d202340fc417580d601bc49883df11a505be3519034811f18fc0a2408d811a05d428a8173011a01ac037808f0562398a047d047011e02a405e831a811f050c046816f02ea1ce40c1808f10c5060e0c183e90d21060e39c806900e201ac03793071cc200d410a813f056245541308e6d1cfe41f40c1417582ea023413b41838da639f20bac16f079a0c541e78313237e4fcc0f682b502de060c11e817482df1c1c046c18d028e02340498071027e050c12b85190a9210ec2a190eb058205d4176823b1262248c480862113a24fb40b788990c024e7211dc06d00e201ac1f2823b0f2e2e8c48f42ed80d2151c4488899115a01c49f689311256111c75042c180da23b44938929249a245a12bc257012601b4038806f058223b44938929122e185431e84f10fd60ca43df890924660b8e8758b088583024c0ba82c1123e08ec49142c180e201bc28e82311f81095e0498231028e0c541e683cf017a0c4c9f98e68847b13dc12b823d11a9095e038806b07ca08ec3cb87b7199d08f60368923118a3004488418380e201bc4678927125218543f1882d29d622fc0a386a708a505d603888f511de060c0a388ea82df238446c88e504762bc20b4c16902de1b74287823c82df09dc036806b1c9a1b7483b850f028e323c46d857082d31b7412982c104ae237c02486370f76))))) (q (q (q (ReplayFast.packedGroup 6 0x141c03040a5a7fe472a045c4f7192e42ac06a817d002d01860458245014a2c9403081f3154a0aec12b406180c2022c19c8139058a1a6c08882fb0b0e17f40f9803d082a2a941328b0715ee50d415d81be8223044455e814f05b62c9c0a281f302ea11a4552414f964a02960528139957a0446155808a814b02940018060814b05140528061058a1a6c14682db15ee2ca431e8fef041223c498e40a580c2029427d8b0707a6164c09c86f508a2121487440a587a6022c162869b028a02940a781110bce17a459386a321862c8c132844718a9053e03083190272076a088c1450d36164c9558b29036618f40b640a5828a18ac1e9806121d62c1c0ed80a5251e2ca441494ea814b022c16d8145051a179c2f485f71a922c9c02483730149022e08881f3164a2cb4045824702fd044659681450116006c0ba8d991651022e59681111652055c0454111964a018408880b3a5ee02ca088c1f303f2018201fd161100a414440686f30d1e4ad402e861d2972536c16582c9007d03de088854680670024019409783764caa038c3250091018612982ad00e2025c1298a0b050201840a7868907ee03dc55e8ad3154a2c8c162862d0ad1053e0c68c0c80c301c45928061050208f4200814e80c3018404b868122060a0407b8071047a05d40d48c671ad6359c1098c0c83530a04130406184a60a0407b807100c21afc2f381a9028a2b4c55e8b2703ca2a920d4cbb118ce35ac6b383c51819018612986dd050201c411e8b2500c2053a07bc253012e0a141fb8601055a0a0407b8a81182631b46b1937b267a4bd43ba82711a8d03de04b80f7243e09dc3128253050a0ab404b83f705021a240e78a0b03522b4c38c8abc850b094c1568253050209dc07b823d029e24f403042818556094a13bc071164903de03880f7164906362d882ad0c020634633937b267a4bd43ba8d4104e3146482893b9263d03de07b825305560ab4130c23d16d6053e344814515a62af40a78b2682d30ed41db932306d60d5207bc253012e0fdc07b8af704a6025c1fb823d02d21dfc1228a0b16460aac9bd8abc812f025c5968261000a0024024807114162c945698b0708022af403f81a7064a03fc6508d1c84c30014130817504fe09c40e68a0b03523dc2138c00925fa00ca132c8e3164505d60ba8b2a84c3119c445807104c207c40f587d909461aec0a4426183e207ac3ec91d680e307cc0384253812e2cb2038c097165a098411e860306ae00f403894550dde51dc0e7825304ca1a2c5834265962a1db441482651abe30ac6b74265863e2c8a129c1cf1a46351c6b98d7105021a2c34c844080e3098401e8357047a0ab40388a8104a6348c6a38ddf13c101c61308357007a08f40388459147a2b3c62b8ddf132d01c60ba826106ae099411e8071170e296c66b8629051209c2038c17504c208f4505862706ae2c1c038877f04e30d5c583868b0f824fdc155898a84cb213c66b84ff14d1098611e8257800a00240a28abd15a605d43e18b2884a71cb45db4097812e0064123c40d100e1f540038ed51651025e11e81e10706091c48c8a7d012e35a2123c1e103e6091c00d9161100a4144403911b047a51dc5408d73280e51e46dd94551ae1091e0f781f308ea08f4a3b9407048e05fc5b586ed00c1091e0f982a9296605d41d98116847b08f45928253048d05b63cc816c84a700642068a0b057a0aa4636868f193631aa11eca0b03e608f2123ca0b057a2cb4122c2ad15a508f615f8aa4835b0c8452f40d581aa06b42b040df81be002211dc2d10005080632182008467362431e8d8a840318fc6c7406f80de45620ffc1a726264d0468e406d8a3a01b20f2c5e907890786002800902fd06ae31e816c833f11cc28e86e7045d05b63f3882b277e46220a0c4f30ed9044e40c83f081f3385c36c40ad815a02c42a540ed8d7a387a025c04b0011007e7f481890c520ecca2e824704da106400f82cc815f18948ab40a583324b9477684c1090e47b47a591528143028416185870d56001c00485ff05362de42ee40a183e61aac039d41b16e50196343876c80970d0c78e401f8ede007a01ac0350c91010e01a8532807f00d467f4023806a0282010c0350e1d007e01a8716802f00d488b40098092018c0048017015e1f92004c01f00120a8c40c829d00861d4c01083510a220cf4021864b0565007e00482a310320a7402181ef0aa100261558bb5002e007c34086ab0012008c1e0867d07260014483907f109a20d2011c1f30b5a0aac00f86ab00122ed400b80050cfa008c1228cb108c5008e00b8005009619f200fc0230b4a1a1401181ef000a2f9c5da801f0556002401f85ad002e0c2444d80f90cfa0fe41fe817300974824114403f8b4a010c0f785168047007c1558753008620641a88511078200245da8017000a0a34011919f0cfa0fec8f486e3028215bc380402380461d4a00fc043003e477c00f8017007e010c15581f70c1a11e201fc01f004700840f583e102c2475a010c043000a008470181f70c6a290200fc5a5002e16ac2ed85a5002e16ac6168201176a19f42178650802f005c182884b003e008c16f821b04b20db407c81430d0a169424f4023815e008c21c8be7060a02941be803f03ca4cc201fc025002a0bf4a5b4023804a00545f3830506f60de4a11847f296e0d4c155804b1465) (ReplayFast.packedGroup 6 0x1bcc4038365111e007c3439019003600d459d405d80222b5c92f880906ca007c2a786b10d0e1b8c9a581b1141d010e0398048803f0044021801f165e07cc0a294e500ba2cca00fc17f013205140f781f503e62f9c05280a1022e1b14206880d0de60a3494183b305ba21bc00f8a9a814304b405040a583c202640f781f517ce04942068807028a07cc0528a9b159e18a471582451402083403040a583c207bc0fa8be7024a10344029051101a1bcc403911b000e07840a281ef03e61e2ca0380a528aa029c08b937328f22ab2052cb7f25a201846ea85768133497c0088099141e143c44a8ad703c21ac405286c705762aa413a80ef03e211440308b0b0fee307428c8b19172607ac1578489115102964048807002202645078687014a22b457d8c510eda018427d866d1615029600881e10d0e487c58583650eda13bc030830319790266008806595ae078415e835d158210344038065243e2c2c1b28e2a80cb00443438afb20be2cea021c1e1002205140218b2f03e61a3c553862900ca02645068af9057e4bea04cc0430022089c5974065954e18a490f81cf280e0afc0fc8a0c808701fc0f08011008607cc1488895141e019458c904f100e1e9498989b91615019600881f30d1e0a4450786e103c201fc0058b0b0d6e01849b58bf3104214d415483588087010c00d81e1028a00440328aa9083e458440388090f72026450787fd038a143c0bb8fe71616018428c87128133004434382bf072238ac57d8073a43e2c2a032c1f50dda01940e28bd30485019634781e112f207bca1a8b7f0d6a0aa443c88171c6a42cc1b080a71bb23ed490789e2808707843588043243e03c4a1a8fbd00222aa45078e811951010e00d807f22c2201c40287a50f5e019402181ef100e1e943708145002201cc58c4065802207d45858b19055200440fa8ac126260ef45078061038a4d5a021c14500fe01945518b0505522aec58e88810d1e458440290510dc2536c3af82071b3240040c481c5083209b41338a090d6e010a032c14522c2201c3d286e100fe0044032807396164c4c50781c50ebe2cea032d161100a1ebc40386e100fe01cc14683bd021a01846998503023a36d430d85a90f4a03649dd867f02762dfc7208f0704460192039d161100e1e9403f82a915724c4c05989fe80a72844a2a8a048023014c04c807309021214241801103e20caa029c053052e103404c8011100e1f54003862b02ca1672039c2970132014c3158007081a201c3ea859d0632128a029c22d014a17d40bf840d100e1f5476a817f081a201c3ea80730022029431285f51882014c53182bd1092165c33a86ab0afa03ac0f881eb0df9014e03980990d6200440298ceb0d26029411b8098814b08148b088070faa01cc76a8d0881330a5c03980070b2622b420688070faa02642cb80a500e6160457f40a5881a201c3ea80070479026620688070faa001c76a8b0e812333740304073852e01cc0f0921f0d62004400380910552103440387d51daa202431a809908b64eb40308141142502660088297000e103440387d503c201cc76a86b1014a024631a8251055232c2039c07302ae0a5a039c29717ce078490f8011081a2014828880900e607ac15480a5012202640158061028229bc54984ef0fee02bc60e8519022e29d41b9912e828313cc34781410d6e2c3a0a0c99f030a27da052c2970552103440481e1243e073c00886b10dc64dac0308141014a061463a8c9f159d05065448c9f14dd02966c18c9f1a71026628380910056137c6f193a280e714540f8805b83d609d4015404789c20182008c22d00210066a728bbc80230a5c003859300b600442ab8b64802300440fc81cf03ae0a5c20688070faa001c76a80988023000c00c840d100e1f5400385930022011c2ab834a808f01cc0308019081a201c3d2805b0b261a1c023817d0eda18ac0d681792132057a023c07300c2006420688070f4a016c2c98687014a13cc0a0810918b2011c84c8b9e814b0f4c039854f00c2006402d81fb104e091417a8247061501ce0088019081a201c3ea80070b262ee42be85570b2d004603980a50021075e90f81e0814b120428580190b260294355840d100e1f54003811703ae4ae2008c0730b2600440f1845e80e70064206880700e6089431681f7159e2dfc4c442258032001c206880700b6164c40f8225262a25d450e92f9170908960bc8b6480e701cc00c840d100e1e9409dc13b13fa089455040738a9e006414a83d3003201cc123c1e107061034408877f101a1bcc0038acf1ece4dcc81d88b5049e106c069844f02f61e7443d802080e7016c00c862d081a201c7158019081a1a3c64d80af022e1aac20688110efe291403982c31ecd0916277882683ef016c2498019081a201c5bf8c5280b7000c521401183c2016c00881f6847b18ac3c041e583e62aaa0edcc27184a51f45f641bfa43e06a20ddc2c511ed06ce87390d88353001400482ae81df14240a3929126ce1f6c14c821501de14dc42b87ff110905de0e28176831b22cc0dc41858d124e9205ac5150126025c8db82b306be02d20bec4f309de29620bacb9b10a505b680a83af0091053e0c281e08117325c8c183eb084e0924045413987ee2c6a01bc0371ef5033e41487c926de50ec067409d86c202746cb8f4282232c8414b8b1881ab)) (q (ReplayFast.packedGroup 6 0x78403f801f249a04ec68d803e816b07dc965407580da13b409a81b9003d01b6276851d026a01d403690eb016a04740df915f1c4902d60f981d726961b8c9658273068d01b60a1813500ea07cc0eb813726961b8c00f82cf016a01b401f8281047501b6276806c826f147409b94bf0f7a1efc3f1882f003e045c1769189259a1b6a0f0c451001106e61dd8e29270e52ec1718140833b092412381f1073103d6122827d038202fc1308d2d00c102fe11b80f500c1025e28a8093012e051c65b827d03820d8c05f825f015103d612882531119034e08e90eb026d02a60a3824504c902760548005243e027205cc18919cd02a6371908701aa334404ec05b01ae03c40f08042808f085405e80a9093243cc47881eb03e218d411f805b17120ae405c83ef07fe421c02380f522f208a2023c2b305722f9c6f6802b0492011c1d0819d1b8a376a02dcbe70c6a1454049907703e22f2c0f5805b10c6044c04e845508ba0c6c06980bf10b6095498e40d3827e44144348cb6813b001435c86e2811b024c28a863504ea07c40f5802b075a06a2042c1f3010a46dc0dc80850dc2007c0a2806503ae087c3a88184810b075c30281b9010a01cc0a280d3043a06c400282a900a60234193804300163ad404e4085837204f40d881d70afe1a240a2808f00e6019417985cf254a0c64042804285e71f4c3ea879920a21fcc1c891ef0cc6175407842f1800a395c31b41f783ee007a175c2ad05d6010c15680b305df01fc07f80f08543402c150900285db18f408b42eb8a1600145f3921f1f7a26e426742df80e608b403442dd814a40e40a842db8a32011a168c521058a1252166c59b03da11aa003c00704861282095cf9b1e7e04ac71042cb8bce06e486186a7058f2b0c0a285e9158104160c88104858313b4278810080930e1402442a387160122150c38d00910a661c78048852f0e1c0244289872a0122142c44900910a062fb804884ef132c248427189961522136c4cb0799099e26583ce80c3138c030426589ca0182130c4e700c1097e1e180608297052c0304257878e0182129c53f00c109462a08060849f14d4030414d829a01820a3c14700c109262468060848f123c03042458a120182121c50500c108f62818060846f121c03040c18d320302119c4ed0ab908be277883e83931a240e441e783ce438c69f422d877614a420342259a66018210fc63d043d088e5268ee2842303fc03f420f9bbe01fa0dfc1171856007a0c2c1bf030a4a4c10741bf837e083e07884fd0085083656882c51575081e3cc8ed4840b0bcc02442019eea32bc7b485b71635030e1a78deb0186396a0fdc473073505a6725816883ef1604104840483cb1f0403f41e184be01fa0edc1831039000600081da83af000459f409d8002027206fc00101bd033e00080ce82a700040a941c580020cd20d8c001168906b600085ba833f0004221419380021dca0c4c0010f090616000842482b300040ac40c9800203220c0c001032504f6000813c80af000402b417f80020c1a0bec001172105ee0008d9682f3000448d4177800250fa0b2c0012841057e00083f282af000449a41518002356a0a7c001181105060008d4e8277000464441378002338a08ec00119d9045e0008d0c8203000467e40f18002285a077c001152d03ae0008a2a81b300045ed40d780022cda069c001114d02be0008bbe814b00046c340a180022d7204cc001184d022e0008a4880e70004581406b80022eb2034c001164101960008ab080bb000456f405380022b22021c001162500fe0008d3c806b000448140238002000c81b8b3e803f00045a4401b8002309431e8c26802f1f740304011840208ca003c48100c1000600381f3000e007c2a7801100020f4c318801700c207e428381450036458440686f303c20cec029830d1425005e00b801f0a3a13b40008011000e153c92f82eb0dee083c403880f087a106c12787b90f9a4a5c069817b006a0ee426984d708fa04dc39a802303f2216201ad0c503f2281a00bcc9f003d000600f800124be201c402880f0f4a1ee482887cd002e018428e822f01ae456491d82eb11fe4a5c37b8735030210841ea824f01a621dc0114017803e000492f880520a2201c88d84f5000e00442a781f910be27f4502862f280e0aec4238101141243d450894791425000600f854f03f2005c03081e1000e07bc5f381f50022281c282833f0001005e008801f002e281400d916110124ff41dd8a12802f001c00f814f15ea051422382ea80231e2c00f84f9280e00440a88007003e0af415f8b4f10ce078490f945503be0aa40f29113028a01a471a806b04224a0c1d9844d0592005a008c011057a0afc4338a9f24be203c3e6880d0de6007c00d807f01160512008c01f09f2501a003c01b00222cec00880350086283c0038ac122c2201c00f868715f64b8c02e82db111e00fc0a24007802200d457d801f000e10344068b3b0de6366c0a2405d8022010c0328a0e8087007c008804300c201741ed86f680bb146429089f51631010e92f880f0f9a004401a8afb003e147464b8144806b007c2a7801124be201c40787a50f721f340a28035141e1ce402e80610e22067c021405d802200d4507805d028a0b6c447801f0a9e07e47fc801b1676087401f8ac0806b004492f805d028a0b6c4029051101a) (q (ReplayFast.packedGroup 6 0x57c00081890b021a2400081850e921d9c3f1905104461a640344031801e07cc0af801f006200fc0f981d70d1200040c287490fc61604771820905660b0c0a9403f80020622018c031001e07cc0eb8001030a06240844031801e07cc00f803f159e000404581d700fe00c45688699262601ee3d381aa807f000401f82bd01e100fe0f981d70d12057c00081850e921f8c414800f003e16041118699006201a2007c1f302be075c3448001030a03bc09d82bd0eda1bac36487a70e7e02640ab8001001207ac007800b03e204940a880a5019e01fa007c009000203bc15e8689030a00fc10880b5014a02e418c80c9001e01ec118940d02cd02e624d803e813307cc0af8001030a075c344813b01de0af404c82c503b500c600a81f3002a06a4157800103d6031414d81a9002a0abc00081eb018a0a740698be701820b543fc8031110a02e41b98eed0af21e4a05cc015055e00040eb818501b20ae4104801f02f602e206cc9c71bd9034e11b824f1d9d031606086ad056a031408c8ded046e093c048868517661642062c6ad054e21441b980911a1e37b2060c6ad1e96441408d82d724fa4a9a00ac015017f005c0d44057828e018200ac00b002a01940c2804300ee1a2c0d8801f02ee05ec7d592cd0fad005600a85870eaa43d411b807508961c740d44015830a002c1208057002a05643b681450eee0194078805d030622d200ac0c1002a02fa060c48b016608da05fc6a92395005600283730d520aa400a832304b102d62b493f90fdd02ce8598093043637b2056c14d00c1012e34d81aa8017012c00581a88127009485a81e3220a37b203bc065057e03c2005d0ef048611fc874927f2502002c1a092b30c9601d68828ded0571012e02586a524fe39240a4927f00961a9423f800b1225012e23085ab24fd00a6a3c801e804712cc0b640178002005c0a390b2802f000c00b800117ce012c72b81f5004607e404b86cf0d9601d415a879504b20b5414f889100521fe434282770e9e15ea03ac04b000607d45f38001002e07e404b86cf0d96050c03a85b504321d8203ac04b002e007c01182df0529012e00081f901660aba00bc017015a010c277868b000207e43e581c500ee1d2437987670fbe414400f804b000601d4049813b01b218f434d92b5058651e40d885870d520acc22582ff0bce05fc3324093802e02b402184ef0096007c0e280770d161d9c828814529d6014a03ac09300ea02645c5815080eb093403a4093827609345684077800207e43e5809300ed012e05a93b100ee024c0e280ad00861a2c00b84ef016a0ad41618077000600045f393b1009605fc83d404b827618a43b3938520a22b447e9804b036102d600b80ad008613bc3458001000601dc09a80bf016a303c0048331055206c40bf80c105760a9414a40c18276499c56840bf82862f9c0ec8002816b050c5f38837000502b62898be7000607d41b880df1cae0cdc0f780051105025e0de813f2649000e000800303ad024e15d805c80471b2c0008022811b3d2c90940778002019201ac26b05720ad410482c32889005e0a390b30003007c00b8001052201dc15882c3028e04fc09a81f303ae02340f682d925c2454412e931d04da024c01a92fd03d201cc1dd80458c7a4ad488e800c806b160430f821d00e618f41dd924d1e323f6c7e18fad0a5a14ac567803504de0112049c01700020a4403b82b1027e0234970931d05b209740f6915103e6075c30f82c30286051c09a8be7022e025c1dd93f5036207c42a38792811b07cc0eb801700ee00041588147027e04d45f382d5011a4bf43568093015a045c0fd803e8127143c148863501264c74089826907ba4732056c1f303ae160430f80770586005c0a18147026a18f403983bb04164fd423781b103e2072a046c1f303ae160403b82c3002e050c0a3813500022f9c04681e102f2025c31e820b00e5025e0a8822b022d01de00b814300ee07840008291055d01e608e82ed065101de00b8147026a00045f381f303ae0acc00f815f0412160403b808d00da1fac3df906100e501de239804280eb53ac0a7406d8c261014176401780020ae4118850f02e500060008147002e18d4049934b0dc6031403b8096802f0004122814700da09f40e080bf002e02a413080ad0339005e03a82c30002051c122806d04fa07049d881f303ae060400f83b900f24e6c8bb93f50f9e06c412b843301ea005c340868307324d242f24075800201be0a382b480db000412281470dc61b4415a81f303ae06040008245028e0b0c036823502e22ffc0c7806f01521cdc8d7406f803e0ee49fa81b10d564d0c1e5406d828e0ae2000c1f303ae007c02d8181058201bc0008157014a045c28e83bb27da06c403680990572082410b92370fd61efc0f882dd01ee1c8a036c117077614740f981d70b021a2434d806d0cf64c8415a87bf058620bc622406f80b600040f981d7003e18f40378101077608b400681410fce43ac3cc88af161101be00f863d03e6075c28e82b9041249cc17340018002035a036c117077647fc060847302a243ac01f400180da050c09a805b09da147400f800100de20a43dc94bf22d206e4069406f83e6075c2c0851d1bee536c622813b022e0b0c159800504121144037803e80db14740a1813503e6075c03680750f7a1ee43f187c9016a) (ReplayFast.packedGroup 6 0x122c07d814300c1006e00280090332006a00fc31d2551006e00080330d760104005806317ce0bdc00d86cf003e05b4011848b174224bc00080330d76018c00582f70036007c0b68023046e01045f3848b0051008e02080a2803f000436780330d76010435e80050012007c011850d059a4e5c15a8323063a0e7a011c4631b92159c954831d0985007e00088df20ea118a00dc00100661aec02086bd0bce00140048be70da2186c2d486070b7e1d5434282371742006c00f8239004600c43a88055028a2b5c5608059167500c63b8865e804708dc3aa80b2803f001400482cd08c64e5c15a87391bd9006e0008be700661aec02086bd0da216a430385bf0eaa2e84342800b05ee018c011935b00020014019800b039e1aec03185a90c0e16fc34282370eaa031c30d8be703f201d404981cd0412006c5cd8f71008e03cc83480888037000415680330b7e1c8c0f88174802f00043008c8a802b000c42a84a0801b000415681cd21be003400c8da314862a6c4fe8c03153e0054005921f0df2018c1428de91f221ccc8e8841f1f160d1415b8f82802b000415688530b1603fc756400d8002368c156826b0c52538c5008a4309f2350c08782850cc21554300860315b201542a98ada8007000436682ad0016144428585130486005435f86810d1a1a8c35381dd039a000c006843d002e17cc04d9221124a2f4400d801f006214a47ce8f730cb23e7a018c001055a07343f48529006236941198c76806314a46d28fed0466306a00fcad11636007c6a68c07058a03e200fc63f1f423ddc2f483f4803713ac26381d101d2022400f86890bd218fc13d8ad0801b000436680150d7e1a042898003055a142c0e686a70d461a3412185110016006c00683b526460d5c01c80bd015602ec21c828302462e6c018801f00cd00c600082ad039a077426889d7006227aa00dc0010d9a005435f86810a26000c28582ad00161a8c13f8033187e006c844401f83a203a431f801e808f073434484c71b4100c600082ad039a00c2021c51d13a5007e27584c701121a243168529003e010c15d9180808714a423b81dd00860a3c2804043987a28fc5ea807d021a066471f401f81e6460200ac0010016007c00a82ab0215005603f801f23ea005424284831742000428980270a220ab428581cd06ae1b348e18243001609fc01581d2802b0054251402b80022f44156804f00aa1a2401587e908460ec4513402b80020ab401540318a363e5a015c14521be09e4a7284470465007e0008513001600548da86cd004e470c00f8381094602c4121848500532e84059401f80020ab4289850b002a14440b6864d094616cc099401580021aec289802706ae1274489800383e60054251800b00fe0f6400086cd0006470c28582ad039a2e6c02f908923b2038400dc3c900c1000e00082ad0a1607340058bb500062e6a00bc00106ae118a00acc3f004d003e35d8000801b000435f86a30409000e0008511150e0aac0904001801a000472b81a8800300a409e800f0002000c0ac81d70d120614364877f002a03ac00f8001002d005601481d700360052014c00d243e009e0058032801f0004007401f8002017200dc00102fa05640eb817f01e20b0c344807305660824068401782fe079200ac145030a1a24000871b00b90006154800d000a395c90f8001002e006c042813d0362005482887df0051006e002800d0016000435780171cae377485989470b66115a00ac00d00161f1c0c94001800a005c000800d243e4eec0058e57256604840eb804300fe006c00f802700d602840cf8015021a38cc7a08e3e804f0614006800b19861f240c9401f802e03c200dc00d000a000400b921f03590006002804303d6003490f8be702c207c4000824300360cbc252401b80560534018400180020614006807f03d62f9c0b08e5703ae007c2c0921f001605940ee83d910f2011c01380fb04ce04d403c8c7b0776006c79884d7021a0a1c0a84047801a07c40008be71cae075c00f8581243e04f45c9854700ea0cbc1b78317041210d403685df0fce179c1034043801a142c002921f246a0bc40068be71371005602380ae801b010c0328005002e003400a81c500ee01a410780f0808f1484035400d801a07cc0eb400d813a0264029869b001a01cc021814500ca0014193808b01ae0bac0428091008e100a045c043001a01cc193809d028a022c22380ad00fe126c11781e70f521e9411b80f10f361f2412287ed192e0ee416d40ad80860004177409d801a01cc045814500ca01a40f981d7013a0bac06b84470442007a04ec04308e20264029869b001a01cc0a2847b008f1e9c023409985520192023c1ab003d003600683b900ca07ac31a800520c6026404e801f01aa07c40f981d7008e0ad415c8265058608241a4404781aa2f9c0a5814d00560cb48d9804710e1026604c8144801b051405a809917ce07cc0eb81f100ca0aa431a822501aa051400f8155001a1f8c06b8053105a30aca6d81110a3208dc056818c816b18d40329063013902963d983bc80cb051402180bf01e2017405f81850422003c052868b0e360192052c2c3056a04d405f8185038a1a2c0b1807e813318f400f408b80e613ec02140878386021a030c1cd051500fe7578eb10cb23a8a018c26129b20182007c0310016003c0f981d7003e)))) (q (q (ReplayFast.packedGroup 6 0x143c36882bb15461b1c04b80f30145002e0a3824502e1001e28c851d0151000e00180270942121400384a7065e0d0490f8e570da22f9c5c98636800f1b34253802706820294008800b0096005400e921f1cae1b3404d8099000e12840ee919f0f1a07e403a802b01ca019c01240a5804e1b3436580cd014a0d0419e40a58d9a129a012c2011ed90076013809b0d9a0294012842b172e02ac04c80b1211200741db40a5817e1b34253801d8016012c00a8027243e0e745cd801c812b06bc1b4925a80a706bc60b401f828a18f4562401186820cbc05f805301aa01f40648011031e068a008c0030942002c03e80c910ea487c24280bf023e02f400880bb000e13c4001807d017e007c05281350ff60d7a00fc00b011e2c6a008c00b000e02c4082801f1c46002c008401f803e40ba029c00309421a04003921f0016026405c871f012a014a05fc0bf00ee0012072cfd509563f8205fc04b0122027404c80e501f607ac101807d017e016c05886510bbe07c490581a28207026403e86cd0181040609a869d028d010e5508ab900861cac3da40fb8122027404c81f900f903e640e82c5153103d604480f5154103c604c81ba817703c431f876280cf022c03380bb0f1d03de555806d01eb09ac0a240f3826a264c0a340f19a12190c683405b8166016a004c00914d903be58b81af01150096001800b070247245f7401b80360092076c01b0419006600d801880030f8c00040eb85f60002074c16f0001013e00d804e81cb006c61040e18036162a06fc01b29c9037600d827881b706dc0004095812a000201ec03d0001015600d805481b3006c07240c78036031a06bc93d0001035600d810281a7006c5ff40d180362322033c01b00cd033e00d8a42819b006c52040c9803622c2062c01b03d9030e00d81988183006c4e240bf80362f3205ec01b1b0102ee00d89448173430c00040b59a920002059c01b0b3502c600d8736815f237c00040ad87ee0002052c01b2911028e00d92a881433aa4000409d8d7e000204dc6bd0001026636e800081271a9400040918d460002046c01b15ad022e00d8ad08113006c567408580362b32041c01b140101f600d81cc80f3006c56d40778c02000203ac01b04fd01ce00d8ad480db006c56c406b8c060002034c01b153501960008d490271012600d804880c70024538405d8012281a02bc009146100be02b802f056601743a3801b0096066402c8ff31fba3ebc7698e1911ba3cd2030c00103c61a9401e8041002e1644443405d803646648a5802f056a153c0e7807f1f2243840d7824b028e2b3c1138acd0a3a53fc1938ad6805f006c025859b22f2006c03f854f0096166c02d8199005d016e00d921680b3006c025861080af006c000807f000a012c30881991f5e3cd402b82c305260acc55f83f71586016c055814504b6016202dced322f204a470c40578002006c02581991e6a184403f8ff30b3607b402b86dd00ba017c0c78bff2146016c0b5857080bf00041d38573011a08f202ec04b013e3e440938ed280af000403f804b081e00f400b8145165e2cc42f4805680b7006c0f680dc80b318fc81540578c4a0332029c01b01b60644909403380362aca004c01b159e0024025803316124cf455c403380962ae400d800100a61a2456782c5001212a415e803300fe069c0d28fed103a14646318b7e80a7000400d8acf057a2c2c0a282fb03e6162c1098b0c809347c48a240098012073c27980491609012e155800080132c14000805300962c2c01e80091571014e03f804b16160514582801b00022b3c0d382bd058a347440d8775161a41442fe93351a9218e4584872f050a071a025c01b00022b3c34482ab00fe2ae40d381a50e310126000801b0d4a1b7411e8237049e3b8201fc237007d010e550862d161500fe28c851d0073091402b40318b122c2a014c569140e4af4504402595b2342c56b40239daa1e64025401f8a52010a00dc2ad0001004e5518aa1014a2a62008c5290a3a2c5a002c001010600040088013000a00243528199003d0046000801300360014004819900c601fc0198d49004600a401280310022056c083829910710096000801b006635240124011800200a4002801b002600240cc806300fe00cc6a480230d4a1844018822700720dd424484c91e964aa40a3827108761cdc1508107028a0a04008403980660024002819917ce00e40f88b930916304201cc001003600cc6a481f88063000401986a503aa00c2014c0010036004c0ea80630066352401186a50052382c0768038805300a401f4047835e2afa01fc03f0546018c70c403f8026018c7074039a69600c61a681f5240900a6000803300363524231802580b607e2011c023004a0a5c70740258002384402480ed0e0a386a011c289056e406a00fc4c1098a3d2c00f4013800200cc352920b003635240028be700262e8401181f90399008e00280630012066411440138002006c0198d49001200140cc848b01f6050c00980ab085610e40cb80608027000401986a5004a482c5f38013110e0024002848b003635241bd85cd0b0e04b410e8029004600c416682b280630004002801b006635240048199091603ec0a181cd0016018c878846307a6437c061814500fe0a0401f81fd161500a6002800902b9008e0008005003600cc6a480090332) (ReplayFast.packedGroup 5 0x294c03e822700850046048806d056a01bc047813509de0ca2006cf030cb23cfa003c021001a07c484480e30156422c00e804b018600441598217004a07cc0a2805f000d00960f98be7012601042c881f1110d00860108011003a0d84025800d01862f9c0958025012602d4020807d03e2068a012c003001a004415a804b018600741b08021025607cc0c582b3042a2f9c0028145000e035c3fc81f102d1008600e80a680230074053804b0022016c059801d06c2030c8bc812a8023000c02580b3058600741b0800d018600140a280b503e6035c33c81f1115a42240b480a7087a4b641658011021a3a5a00ec00d028a001405681f3009601640618017000f012c1b280b7000e0066001808916122ae41688b04800f000c0e78007162e2ccc34c807b2585001e001872b000e065495e863d003e0b1403c40078006073c04580ef157603b458e869b0052011433383b9000d00360a28075001a3ada008c0b500ca17a458c400d800a0034056801100aa03dc04785e906c240c2006ced9000600640448011000a01d475b80df00aa012c2f483ed0cc203dc027822f014208dc00686cd0039006600181cf00960044010868b004a189400c826b057651049fb80468033000c008804b00420094312868b039e009c00c8a99035e0b4434d82c50e8a03e4333804f007e033a013caa70006189434581cf009606bca2082bd004e07e450c4027835e189416282e9012a1ddc3ba87d50f4a414424b93350cee195c2cb40258d1601545548003039e18a415d93f700a65102010c003039e012c0088b09035e010a00ec0c123390046002801100d20514008804b0066000c314803d01161a640448471021a004c02892c3057e1e8c3d690510f5e1cc425784b1025e04c4290852f0a62013406581b50e82008416486410dad004e0018089039e13ec06d80848023000c01e804b028a0044009862904d600740128187042601940e793f70d163452012c03d157500760018145002609ac314801100ea012c00e802500a22ae2012c003039e036c0758361004a023c7f240258006073c075854f004a13ec5f4402580062c240758bf4803b000c13582c504264d740d985190a5219bc38d81cf0172036c075868100722982009c003002200f40258145003a03840278a9900261a2c0ff8699058a0b4408a8019048a026406d943501fa037200ec011007a012c0a2801d16a2084ca298b1b0c7201642c380e8803b00f4025807507b20c0474840158d160a9401a84ef028d004603a804b028a00f400882bb057a38d4510811507b226ea008c2bb007a07e406d801105860b140378b51169a08b45ac40118132)) (q (ReplayFast.packedGroup 4 0x1403b8ac5095a2b0a003c0031572179c0e4909d158601dc038400180fe001c025800101fe002400582c3000a02cc0418145001a02fc069809f003604d40a3808b0026264a006c00b002e0092005c009000e000407f808305660ad4004800100de002c05a80b90022022a005c04b006604d403982270202361487881a1011637c405040098012012c061400980122e6c0048007000203fc025914b23ea001400b800d058a016415a82b313fe007c005803b026a13bc19480611575005e02580b322f1003601b8009a332000c00b8145001209ac13180bf0096001c01686590cc200bc073800d00320b1454c81f3058d00365f3804b018a020471081290019006600b897b000d005e0258016801300248cc800700960b4c00bc10301422d5a004c0750096001c06c8049016a2d5c0044001800600040f980890096051455c82c5000a01640618031015a005c00c4009815e143c04380c722f20b4a000c0030096001c03a80f5003a02d4000802105a6452c004919924490026001808903be015c03182130011008600180990096066c287805c803b000c07a80750112012c0038b09035e00740498021004a2d5c16940258096030c5cd4021a3323dc200ec021003a452c068809c8043000c02e401d800603d403a8089161206bc0e7804b0186) (q (ReplayFast.packedGroup 3 0x179c002807700d6002c0018001000a01ac3958145000e00241628077006201fc04d85e7078a3f4c685883115521dfc00682e5035e069c5978a0f0a1e4194923883b01e100360018145000e00241628fd3105a1bcc414911b0002179c1e2800500d6342c554808f00ee0a3404d800f0d8a0af41df8a0f05c241dc57d85c506c22cec20587f5028e034c7c3400b96723ec45a04009800e051400085e7000a01ac046802300f1001e0a28009000e1b1c00584fd009600cc54c89ff04d60052005c00300962ae2004c0030002026c00384eb00962ae427d9087156d001e0a280010096001c560806b0009001e02585e7000e) (ReplayFast.packedGroup 0 0x700120b1434d81450002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33326 : (runProg 6 (evenMask 217) (s33326,get4 s33326 0) p33326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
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
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6693 := (m.poolC false [43, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h74 h76 h84 h90 h93 h94 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s33326 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,Z7801,(R u1 Z4 1)⟩,⟨Z961,(R (R Z4908 u20 20) u84 84),Z961,Z961⟩,⟨Z1966,Z5475,Z1966,Z1966⟩,⟨Z2700,Z6854,Z2700,Z2700⟩⟩,⟨⟨Z269,(R (R Z4153 u20 20) u84 84),Z269,Z269⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5033 u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2115 121),(R Z5643 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2956 121),(R (R Z7027 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4579 u120 120),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u1 Z1666 1),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2370,(R Z5740 u120 120),Z2370,Z2370⟩,⟨Z3357,Z7243,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4780 u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1817,Z5256,Z1817,Z1817⟩,⟨(R u57 Z2512 57),(R Z5844 u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,Z7463,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R (R Z7838 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z1079,Z4928,Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z5496 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2780 62),(R (R Z6880 u44 44) u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u92 Z1375 92),(R (R Z5063 u20 20) u84 84),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u122 122),(R Z5668 u117 117),(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z2185 u74 74) u108 108) u122 122)⟩,⟨(R u57 Z3034 57),(R Z7069 u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4638 u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1723,(R (R Z5163 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u63 Z2407 63),(R Z5764 u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3417,Z7269,Z3417,Z3417⟩⟩,⟨⟨Z758,(R (R Z4835 u76 76) u120 120),Z758,Z758⟩,⟨Z1851,Z5275,Z1851,Z1851⟩,⟨(R u82 Z2590 82),Z6305,(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3691,Z7488,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z3979 u20 20) u76 76) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,Z4985,Z1129,Z1129⟩,⟨Z2038,(R Z5604 u117 117),Z2038,Z2038⟩,⟨(R u63 Z2834 63),Z6915,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z334,(R Z4356 u117 117),Z334,Z334⟩,⟨(R (R Z1521 u26 26) u29 29),(R (R Z5096 u20 20) u84 84),(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨(R Z2237 u108 108),Z5691,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u62 Z3190 62),(R Z7147 u74 74),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z629,(R Z4740 u76 76),Z629,Z629⟩,⟨Z1753,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1753,Z1753⟩,⟨Z2440,Z5790,Z2440,Z2440⟩,⟨Z3469,Z7291,Z3469,Z3469⟩⟩,⟨⟨Z798,(R (R Z4855 u76 76) u117 117),Z798,Z798⟩,⟨Z1894,(R Z5299 u117 117),Z1894,Z1894⟩,⟨Z2643,(R Z6732 u74 74),Z2643,Z2643⟩,⟨Z3742,Z7675,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4107 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1175 71),Z5007,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2074,(R Z5622 u120 120),Z2074,Z2074⟩,⟨Z2897,Z6976,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z366 71),Z4487,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1620,(R (R Z5127 u20 20) u84 84),Z1620,Z1620⟩,⟨(R Z2342 u125 125),(R Z5714 u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3306 126),Z7173,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z669,(R (R (R Z4759 u20 20) u76 76) u84 84),Z669,Z669⟩,⟨Z1787,Z5237,Z1787,Z1787⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5819 u117 117),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3545,(R (R Z7388 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4880 u76 76) u120 120),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1937,Z5448,Z1937,Z1937⟩,⟨Z2663,Z6761,Z2663,Z2663⟩,⟨Z3787,(R (R Z7727 u44 44) u108 108),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,Z7810,(R u1 Z15 1)⟩,⟨Z1023,(R (R Z4912 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1972,Z5479,Z1972,Z1972⟩,⟨(R Z2716 u84 84),(R (R Z6859 u44 44) u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z288,(R (R Z4159 u20 20) u84 84),Z288,Z288⟩,⟨(R u57 Z1250 57),(R Z5038 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2123 121),(R Z5650 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7032 u44 44) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z493,Z4595,Z493,Z493⟩,⟨(R u65 Z1694 65),(R (R Z5150 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2384 126),(R (R Z5747 u117 117) u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3375,Z7247,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R Z4803 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,Z5261,Z1822,Z1822⟩,⟨(R u121 Z2541 121),(R Z5853 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,Z7469,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R (R Z7844 u44 44) u108 108),(R u65 Z33 65)⟩,⟨(R Z1101 u18 18),(R Z4934 u120 120),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u71 Z2007 71),Z5587,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2787 62),(R Z6893 u74 74),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4182 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R (R Z5067 u20 20) u84 84),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2189,Z5673,Z2189,Z2189⟩,⟨(R u121 Z3058 121),(R Z7076 u74 74),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z548,(R Z4663 u120 120),Z548,Z548⟩,⟨Z1732,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1732,Z1732⟩,⟨(R u63 Z2413 63),(R Z5770 u117 117),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3427,Z7275,Z3427,Z3427⟩⟩,⟨⟨Z771,(R Z4840 u76 76),Z771,Z771⟩,⟨Z1860,(R Z5281 u117 117),Z1860,Z1860⟩,⟨(R u82 Z2599 82),(R (R Z6673 u44 44) u108 108),(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3712,(R (R Z7614 u44 44) u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4006 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),Z4989,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2047,Z5609,Z2047,Z2047⟩,⟨Z2848,Z6925,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z338 7),Z4437,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u63 Z1571 63),(R (R Z5100 u20 20) u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2241,Z5696,Z2241,Z2241⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R (R Z7154 u44 44) u74 74) u108 108),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4744 u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1757,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1757,Z1757⟩,⟨(R Z2451 u127 127),Z5794,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3477,Z7300,Z3477,Z3477⟩⟩,⟨⟨(R Z805 u76 76),(R Z4862 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1919,(R Z5304 u120 120),Z1919,Z1919⟩,⟨Z2648,(R Z6737 u74 74),Z2648,Z2648⟩,⟨Z3759,Z7698,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4122 u20 20) u84 84),Z194,Z194⟩,⟨Z1196,Z5013,Z1196,Z1196⟩,⟨(R Z2080 u120 120),Z5627,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z2904 u64 64),Z6989,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4518,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5131 u20 20) u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2347 u125 125),Z5719,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3321,Z7191,Z3321,Z3321⟩⟩,⟨⟨Z680,(R (R (R Z4763 u20 20) u76 76) u84 84),Z680,Z680⟩,⟨Z1791,Z5241,Z1791,Z1791⟩,⟨Z2489,(R Z5824 u117 117),Z2489,Z2489⟩,⟨Z3572,Z7412,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4885 u76 76) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,Z5459,Z1951,Z1951⟩,⟨Z2667,(R (R Z6789 u44 44) u108 108),Z2667,Z2667⟩,⟨Z3806,Z7769,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R (R Z7819 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z1046,(R (R Z4916 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1976,(R Z5484 u117 117),Z1976,Z1976⟩,⟨(R Z2740 u61 61),Z6867,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z292,(R (R Z4166 u20 20) u84 84),Z292,Z292⟩,⟨Z1355,(R Z5044 u120 120),Z1355,Z1355⟩,⟨Z2131,Z5658,Z2131,Z2131⟩,⟨(R u57 Z3020 57),(R Z7042 u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z515,(R Z4611 u120 120),Z515,Z515⟩,⟨(R u65 Z1701 65),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2391 126),Z5754,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3384,(R (R Z7261 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z740 71),(R Z4826 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1830,Z5266,Z1830,Z1830⟩,⟨(R Z2556 u117 117),(R Z5858 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3661,(R (R Z7479 u44 44) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R (R Z7851 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u82 Z1108 82),Z4956,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u71 Z2016 71),Z5591,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2815 126),(R (R (R Z6897 u44 44) u74 74) u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4221,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1487 93),(R (R Z5071 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2213 u44 44),(R Z5677 u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3071,(R Z7081 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4711 u117 117) u120 120),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1741,(R (R Z5173 u20 20) u84 84),Z1741,Z1741⟩,⟨(R u63 Z2420 63),(R Z5776 u120 120),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3439,Z7280,Z3439,Z3439⟩⟩,⟨⟨Z779,(R Z4844 u76 76),Z779,Z779⟩,⟨Z1867,Z5286,Z1867,Z1867⟩,⟨Z2613,(R Z6713 u74 74),Z2613,Z2613⟩,⟨Z3718,(R (R Z7627 u44 44) u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4026 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),Z4994,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2053,(R Z5613 u117 117),Z2053,Z2053⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6937,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4447,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1581 93),(R (R Z5118 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2310,(R (R Z5702 u117 117) u120 120),Z2310,Z2310⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R (R Z7159 u44 44) u74 74) u108 108),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z652,(R (R Z4748 u76 76) u120 120),Z652,Z652⟩,⟨Z1761,Z5213,Z1761,Z1761⟩,⟨Z2456,(R Z5803 u117 117),Z2456,Z2456⟩,⟨Z3517,Z7346,Z3517,Z3517⟩⟩,⟨⟨(R Z809 u76 76),(R Z4868 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1923 u117 117),Z5433,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2655,(R Z6743 u74 74),Z2655,Z2655⟩,⟨Z3764,(R (R Z7708 u44 44) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4138 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1203 u20 20),(R Z5018 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2086 57),Z5632,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2939 57),(R (R Z7005 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4540 u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u92 Z1639 92),(R (R (R Z5135 u20 20) u84 84) u120 120),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u62 Z2356 62),Z5726,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3333,(R (R Z7198 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z702 u94 94),(R Z4771 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1797,Z5245,Z1797,Z1797⟩,⟨(R Z2501 u108 108),(R Z5829 u120 120),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3611,(R (R Z7440 u44 44) u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R Z4891 u76 76) u120 120),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1955,Z5466,Z1955,Z1955⟩,⟨Z2672,Z6817,Z2672,Z2672⟩,⟨Z3826,(R (R Z7778 u44 44) u108 108),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R (R Z7827 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u93 Z1060 93),Z4922,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1986 7),(R Z5490 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2745 u61 61),(R (R Z6874 u44 44) u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z296,(R (R Z4171 u20 20) u84 84),Z296,Z296⟩,⟨(R Z1366 u28 28),(R (R Z5058 u20 20) u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2161,Z5664,Z2161,Z2161⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7055 u74 74),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z535,Z4625,Z535,Z535⟩,⟨Z1712,(R (R Z5159 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2401,Z5759,Z2401,Z2401⟩,⟨Z3390,Z7265,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),(R Z4831 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1839 u44 44),Z5271,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2584 u18 18),(R Z5866 u120 120),(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3672,(R (R Z7484 u44 44) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3963 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1115 82),Z4980,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u71 Z2022 71),Z5598,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2825,Z6911,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),(R Z4239 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R Z5092 u20 20) u84 84),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2232,(R Z5684 u120 120),Z2232,Z2232⟩,⟨(R u92 Z3104 92),(R Z7126 u74 74),(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨Z621,(R Z4734 u76 76),Z621,Z621⟩,⟨Z1749,(R (R Z5178 u20 20) u84 84),Z1749,Z1749⟩,⟨Z2431,(R (R Z5783 u117 117) u120 120),Z2431,Z2431⟩,⟨Z3449,Z7286,Z3449,Z3449⟩⟩,⟨⟨Z784,(R Z4849 u76 76),Z784,Z784⟩,⟨Z1871,Z5290,Z1871,Z1871⟩,⟨Z2632,Z6725,Z2632,Z2632⟩,⟨Z3735,(R (R Z7639 u44 44) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4049 u20 20) u84 84),Z163,Z163⟩,⟨(R u71 Z1169 71),Z5002,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2061,Z5618,Z2061,Z2061⟩,⟨Z2885,(R (R Z6942 u44 44) u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z362 71),Z4471,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1604 u127 127),(R (R Z5122 u20 20) u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2320 u61 61),Z5710,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z7168 u44 44) u74 74) u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z657,(R (R (R Z4755 u20 20) u76 76) u84 84),Z657,Z657⟩,⟨Z1765,(R Z5218 u117 117),Z1765,Z1765⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5812 u117 117),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3528,(R (R Z7373 u44 44) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z825 1),(R Z4874 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1928,(R Z5440 u120 120),Z1928,Z1928⟩,⟨Z2659,Z6752,Z2659,Z2659⟩,⟨Z3780,(R (R Z7719 u44 44) u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4146 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1210,Z5027,Z1210,Z1210⟩,⟨(R u57 Z2099 57),Z5636,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2946 57),Z7021,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4573 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1652,(R (R Z5141 u20 20) u84 84),Z1652,Z1652⟩,⟨(R u62 Z2364 62),(R Z5734 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3351,Z7220,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),(R Z4775 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1813,Z5250,Z1813,Z1813⟩,⟨(R Z2505 u108 108),(R Z5839 u117 117),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3616,Z7456,Z3616,Z3616⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z4899 u76 76) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1961,(R Z5470 u120 120),Z1961,Z1961⟩,⟨Z2680,Z6828,Z2680,Z2680⟩,⟨Z3830,(R (R Z7793 u44 44) u108 108),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,Z7802,(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R (R Z4909 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1968,Z5476,Z1968,Z1968⟩,⟨Z2706,Z6856,Z2706,Z2706⟩⟩,⟨⟨Z270,(R (R Z4154 u20 20) u84 84),Z270,Z270⟩,⟨(R Z1232 u120 120),Z5034,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2117 121),(R Z5644 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),Z7029,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z462,Z4581,Z462,Z462⟩,⟨(R u1 Z1672 1),(R (R Z5146 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2377 126),Z5741,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3359,(R (R Z7244 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4781 u76 76) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,Z5258,Z1818,Z1818⟩,⟨(R u57 Z2518 57),(R (R Z5847 u117 117) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,(R (R Z7464 u44 44) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R (R Z7839 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1090,Z4929,Z1090,Z1090⟩,⟨(R u7 Z1995 7),Z5497,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2781 62),Z6882,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4179 u20 20) u84 84) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u92 Z1377 92),(R (R Z5064 u20 20) u84 84),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),(R Z5669 u120 120),(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,⟨(R u121 Z3046 121),(R Z7071 u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4639 u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1724,(R (R Z5165 u20 20) u84 84),Z1724,Z1724⟩,⟨Z2408,(R Z5765 u120 120),Z2408,Z2408⟩,⟨Z3422,Z7270,Z3422,Z3422⟩⟩,⟨⟨Z762,(R Z4836 u76 76),Z762,Z762⟩,⟨Z1854,Z5277,Z1854,Z1854⟩,⟨(R u82 Z2593 82),(R (R Z6333 u44 44) u108 108),(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3707,(R (R Z7574 u44 44) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u7 Z1132 7),Z4986,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,(R Z5605 u120 120),Z2041,Z2041⟩,⟨(R u63 Z2836 63),Z6919,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4358 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1553,(R (R Z5097 u20 20) u84 84),Z1553,Z1553⟩,⟨(R Z2238 u108 108),Z5693,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u62 Z3191 62),(R (R (R Z7148 u44 44) u74 74) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4741 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1754,(R (R (R Z5184 u20 20) u84 84) u120 120),Z1754,Z1754⟩,⟨(R Z2448 u127 127),Z5791,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3470,Z7292,Z3470,Z3470⟩⟩,⟨⟨Z799,(R (R Z4856 u76 76) u120 120),Z799,Z799⟩,⟨Z1899,(R Z5300 u120 120),Z1899,Z1899⟩,⟨Z2644,(R Z6733 u74 74),Z2644,Z2644⟩,⟨Z3754,Z7677,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4109 u120 120),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1182,(R Z5008 u117 117),Z1182,Z1182⟩,⟨(R Z2077 u120 120),Z5623,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z2899 u64 64),(R (R Z6978 u44 44) u108 108),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4498 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5128 u20 20) u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2344 u125 125),Z5715,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7179,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z675,(R (R (R Z4760 u20 20) u76 76) u84 84),Z675,Z675⟩,⟨Z1788,Z5238,Z1788,Z1788⟩,⟨Z2482,(R Z5820 u120 120),Z2482,Z2482⟩,⟨Z3547,(R (R Z7392 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4881 u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1945,Z5452,Z1945,Z1945⟩,⟨Z2664,Z6763,Z2664,Z2664⟩,⟨Z3801,(R (R Z7728 u44 44) u108 108),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,Z7811,(R u1 Z17 1)⟩,⟨Z1027,(R (R Z4913 u20 20) u84 84),Z1027,Z1027⟩,⟨Z1973,Z5481,Z1973,Z1973⟩,⟨(R (R Z2717 u84 84) u120 120),Z6861,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z289,(R (R Z4160 u20 20) u84 84),Z289,Z289⟩,⟨(R (R Z1256 u26 26) u29 29),(R Z5039 u120 120),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨(R u121 Z2125 121),Z5653,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7033 u44 44) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z500,Z4598,Z500,Z500⟩,⟨(R u65 Z1695 65),(R (R Z5151 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2386 126),(R Z5748 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3376,Z7258,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z733 71),(R Z4805 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1824,Z5262,Z1824,Z1824⟩,⟨(R u121 Z2542 121),(R Z5854 u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,(R (R Z7470 u44 44) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R (R Z7845 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R Z1102 u18 18),Z4935,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u71 Z2010 71),Z5588,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2789 62),(R Z6894 u74 74),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4183 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z5068 u20 20) u84 84),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2207,Z5674,Z2207,Z2207⟩,⟨(R u121 Z3059 121),(R Z7077 u74 74),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z551,(R Z4679 u117 117),Z551,Z551⟩,⟨Z1734,(R (R (R Z5169 u20 20) u84 84) u120 120),Z1734,Z1734⟩,⟨(R u63 Z2415 63),(R Z5771 u120 120),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3428,Z7276,Z3428,Z3428⟩⟩,⟨⟨Z774,(R Z4841 u76 76),Z774,Z774⟩,⟨Z1863,(R Z5282 u120 120),Z1863,Z1863⟩,⟨(R u82 Z2602 82),Z6685,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3713,(R (R Z7619 u44 44) u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4010 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),Z4991,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2048,Z5610,Z2048,Z2048⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6926,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4438,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u63 Z1572 63),(R (R Z5115 u20 20) u84 84),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2295,(R Z5698 u117 117),Z2295,Z2295⟩,⟨(R u126 Z3201 126),(R Z7155 u74 74),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4745 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1758,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1758,Z1758⟩,⟨(R Z2452 u127 127),(R Z5798 u117 117),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3498,(R (R Z7303 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4864 u76 76) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1920 u117 117),(R (R Z5307 u117 117) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2649,(R Z6740 u74 74),Z2649,Z2649⟩,⟨Z3760,(R (R Z7701 u44 44) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4130 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1197,Z5014,Z1197,Z1197⟩,⟨(R Z2081 u120 120),(R Z5628 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2933 57),Z6991,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z387,Z4523,Z387,Z387⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5132 u20 20) u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2348,(R Z5721 u117 117),Z2348,Z2348⟩,⟨Z3323,Z7193,Z3323,Z3323⟩⟩,⟨⟨Z682,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z682,Z682⟩,⟨Z1792,Z5242,Z1792,Z1792⟩,⟨Z2490,(R Z5825 u120 120),Z2490,Z2490⟩,⟨Z3575,(R (R Z7419 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z4886 u76 76) u120 120),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1952,(R Z5460 u117 117),Z1952,Z1952⟩,⟨Z2668,Z6791,Z2668,Z2668⟩,⟨Z3808,(R (R Z7772 u44 44) u108 108),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,Z7822,(R u65 Z21 65)⟩,⟨(R Z1047 u29 29),(R (R (R Z4917 u20 20) u84 84) u117 117),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1977,(R Z5485 u120 120),Z1977,Z1977⟩,⟨(R Z2741 u61 61),Z6868,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z293,(R (R Z4167 u20 20) u84 84),Z293,Z293⟩,⟨Z1358,(R (R Z5051 u117 117) u120 120),Z1358,Z1358⟩,⟨Z2136,(R Z5659 u117 117),Z2136,Z2136⟩,⟨(R u57 Z3021 57),(R Z7048 u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z518,Z4613,Z518,Z518⟩,⟨(R u65 Z1703 65),(R (R Z5155 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2393 126),Z5756,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3385,Z7262,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),(R Z4828 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1831,Z5268,Z1831,Z1831⟩,⟨Z2560,(R Z5860 u120 120),Z2560,Z2560⟩,⟨Z3663,Z7481,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3895 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1109 82),(R Z4962 u117 117),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u71 Z2018 71),Z5592,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2816 126),Z6902,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4223,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R Z5089 u20 20) u84 84),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2226,Z5678,Z2226,Z2226⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R (R Z7103 u44 44) u74 74) u108 108),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4722 u120 120),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1743,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1743,Z1743⟩,⟨Z2423,Z5777,Z2423,Z2423⟩,⟨Z3443,Z7281,Z3443,Z3443⟩⟩,⟨⟨Z780,(R (R Z4845 u76 76) u117 117),Z780,Z780⟩,⟨(R Z1868 u108 108),Z5287,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2619,Z6715,Z2619,Z2619⟩,⟨Z3719,(R (R Z7628 u44 44) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4030 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),Z4995,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2055,(R Z5614 u120 120),Z2055,Z2055⟩,⟨(R (R Z2876 u120 120) u127 127),Z6939,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4455 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 Z1582 93),(R (R Z5119 u20 20) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2316 u61 61),(R Z5703 u117 117),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u63 Z3231 63),(R (R (R Z7163 u44 44) u74 74) u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z653,(R Z4749 u76 76),Z653,Z653⟩,⟨Z1762,Z5214,Z1762,Z1762⟩,⟨Z2458,(R Z5804 u120 120),Z2458,Z2458⟩,⟨Z3519,(R (R Z7349 u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R Z810 u76 76),(R Z4869 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1924,Z5434,Z1924,Z1924⟩,⟨Z2656,(R (R (R Z6744 u44 44) u74 74) u108 108),Z2656,Z2656⟩,⟨Z3775,Z7713,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4139 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1205 u20 20),Z5022,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2089 57),Z5633,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2940 57),Z7016,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4542 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u92 Z1649 92),(R (R Z5136 u20 20) u84 84),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u62 Z2358 62),(R Z5728 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3335,Z7199,Z3335,Z3335⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4772 u76 76),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1799,Z5247,Z1799,Z1799⟩,⟨(R Z2502 u108 108),(R (R Z5832 u117 117) u120 120),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3613,Z7441,Z3613,Z3613⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z4892 u76 76),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1956,Z5467,Z1956,Z1956⟩,⟨Z2674,Z6822,Z2674,Z2674⟩,⟨Z3827,(R (R Z7787 u44 44) u108 108),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R (R Z7828 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R Z1072 u117 117),Z4924,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1987 7),(R Z5491 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2772,Z6876,Z2772,Z2772⟩⟩,⟨⟨Z297,(R (R (R Z4174 u20 20) u84 84) u117 117),Z297,Z297⟩,⟨(R u92 Z1372 92),(R (R Z5060 u20 20) u84 84),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R Z2162 u44 44),Z5665,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7059 u74 74),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z538,Z4626,Z538,Z538⟩,⟨Z1715,(R (R Z5160 u20 20) u84 84),Z1715,Z1715⟩,⟨Z2402,Z5761,Z2402,Z2402⟩,⟨Z3412,Z7266,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z749 71),(R Z4832 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1845,Z5272,Z1845,Z1845⟩,⟨(R Z2585 u18 18),(R (R Z5869 u117 117) u120 120),(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3675,(R (R Z7485 u44 44) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z3974 u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1118,Z4982,Z1118,Z1118⟩,⟨(R u71 Z2023 71),Z5600,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2826,Z6912,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z331 71),(R Z4243 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1515 62),(R (R Z5093 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2233,Z5685,Z2233,Z2233⟩,⟨(R u92 Z3106 92),(R (R (R Z7141 u44 44) u74 74) u108 108),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4736 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1750,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1750,Z1750⟩,⟨Z2432,(R Z5784 u117 117),Z2432,Z2432⟩,⟨Z3452,(R (R Z7287 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z787,(R Z4850 u76 76),Z787,Z787⟩,⟨Z1879,(R Z5294 u117 117),Z1879,Z1879⟩,⟨Z2633,Z6726,Z2633,Z2633⟩,⟨Z3737,Z7667,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4050 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1171 71),Z5004,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2067,Z5619,Z2067,Z2067⟩,⟨Z2888,Z6944,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z363 71),Z4478,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1606,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1606,Z1606⟩,⟨(R Z2321 u61 61),Z5711,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7169 u44 44) u74 74) u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z658,(R (R (R Z4756 u20 20) u76 76) u84 84),Z658,Z658⟩,⟨Z1770,(R Z5219 u120 120),Z1770,Z1770⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5814 u120 120),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3530,Z7377,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z827 1),(R Z4876 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1929,Z5441,Z1929,Z1929⟩,⟨Z2660,Z6753,Z2660,Z2660⟩,⟨Z3782,Z7722,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4149 u20 20) u84 84),Z247,Z247⟩,⟨Z1222,Z5029,Z1222,Z1222⟩,⟨(R u57 Z2100 57),(R Z5639 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2947 57),(R (R Z7023 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z436 u74 74) u89 89),(R Z4575 u117 117),(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,⟨(R Z1656 u94 94),(R (R Z5142 u20 20) u84 84),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u62 Z2365 62),(R Z5735 u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3352,(R (R Z7223 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),(R Z4776 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1814,Z5251,Z1814,Z1814⟩,⟨(R Z2506 u108 108),(R Z5840 u120 120),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3617,(R (R Z7457 u44 44) u108 108),Z3617,Z3617⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4901 u76 76) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1962,Z5471,Z1962,Z1962⟩,⟨Z2683,(R (R Z6835 u44 44) u108 108),Z2683,Z2683⟩,⟨Z3832,Z7798,Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,Z7807,(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R (R Z4910 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1969,(R Z5477 u117 117),Z1969,Z1969⟩,⟨(R (R Z2714 u84 84) u120 120),Z6857,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z271,(R (R Z4157 u20 20) u84 84),Z271,Z271⟩,⟨(R (R Z1233 u84 84) u120 120),Z5036,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),(R (R Z5647 u117 117) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7030,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z464 u26 26),Z4590,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u65 Z1689 65),(R (R Z5148 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2380 126),(R Z5743 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3372,Z7245,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R Z4782 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,Z5259,Z1819,Z1819⟩,⟨(R u57 Z2525 57),(R Z5848 u117 117),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3642,Z7466,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,Z7841,(R u65 Z31 65)⟩,⟨(R Z1098 u18 18),Z4930,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u7 Z1996 7),(R Z5504 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2783 62),(R Z6888 u74 74),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1384,(R (R Z5065 u20 20) u84 84),Z1384,Z1384⟩,⟨(R (R Z2187 u74 74) u122 122),Z5670,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u121 Z3047 121),(R Z7073 u74 74),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z545,(R Z4658 u117 117),Z545,Z545⟩,⟨Z1726,(R (R Z5166 u20 20) u84 84),Z1726,Z1726⟩,⟨(R u63 Z2409 63),Z5766,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3424,Z7273,Z3424,Z3424⟩⟩,⟨⟨Z765,(R Z4838 u76 76),Z765,Z765⟩,⟨Z1856,Z5278,Z1856,Z1856⟩,⟨(R u82 Z2596 82),Z6337,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3708,(R (R Z7601 u44 44) u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z88,(R Z3982 u76 76),Z88,Z88⟩,⟨(R u7 Z1135 7),(R Z4987 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2042,Z5606,Z2042,Z2042⟩,⟨(R u63 Z2839 63),Z6920,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4359 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u63 Z1560 63),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2239 u108 108),(R Z5694 u117 117),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u62 Z3192 62),(R Z7152 u74 74),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z632,(R Z4742 u76 76),Z632,Z632⟩,⟨Z1755,(R (R Z5185 u20 20) u84 84),Z1755,Z1755⟩,⟨Z2449,(R Z5792 u117 117),Z2449,Z2449⟩,⟨Z3471,Z7294,Z3471,Z3471⟩⟩,⟨⟨Z800,(R Z4857 u76 76),Z800,Z800⟩,⟨Z1902,Z5301,Z1902,Z1902⟩,⟨Z2646,(R Z6735 u74 74),Z2646,Z2646⟩,⟨Z3756,(R (R Z7683 u44 44) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4111 u120 120),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1184,(R Z5009 u120 120),Z1184,Z1184⟩,⟨Z2078,Z5625,Z2078,Z2078⟩,⟨(R Z2900 u64 64),Z6987,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4499 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5129 u20 20) u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2345 u125 125),Z5717,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3318,Z7181,Z3318,Z3318⟩⟩,⟨⟨Z676,(R (R (R Z4761 u20 20) u76 76) u84 84),Z676,Z676⟩,⟨Z1789,Z5239,Z1789,Z1789⟩,⟨Z2484,Z5821,Z2484,Z2484⟩,⟨Z3550,(R (R Z7393 u44 44) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z4883 u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1948,Z5457,Z1948,Z1948⟩,⟨Z2665,Z6764,Z2665,Z2665⟩,⟨Z3803,(R (R Z7729 u44 44) u108 108),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R (R Z7812 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z1030,(R (R Z4914 u20 20) u84 84),Z1030,Z1030⟩,⟨Z1974,Z5482,Z1974,Z1974⟩,⟨(R (R Z2718 u84 84) u120 120),Z6864,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z290,(R (R Z4162 u20 20) u84 84),Z290,Z290⟩,⟨Z1341,Z5040,Z1341,Z1341⟩,⟨(R u121 Z2126 121),Z5655,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3018,Z7035,Z3018,Z3018⟩⟩,⟨⟨Z503,(R Z4607 u117 117),Z503,Z503⟩,⟨(R u65 Z1698 65),(R (R Z5152 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2388 126),(R Z5750 u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3378,Z7259,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4809 u76 76) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1825,(R Z5264 u117 117),Z1825,Z1825⟩,⟨(R u121 Z2547 121),Z5855,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,Z7473,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R (R Z7849 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u82 Z1103 82),Z4953,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u71 Z2012 71),Z5589,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2790 62),(R Z6895 u74 74),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4214,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R Z2210 u44 44),Z5675,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3060 121),(R (R (R Z7078 u44 44) u74 74) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z557,(R Z4683 u120 120),Z557,Z557⟩,⟨Z1739,(R (R Z5170 u20 20) u84 84),Z1739,Z1739⟩,⟨(R u63 Z2417 63),Z5772,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3430,Z7278,Z3430,Z3430⟩⟩,⟨⟨Z776,(R Z4842 u76 76),Z776,Z776⟩,⟨(R Z1865 u108 108),Z5283,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u82 Z2605 82),(R (R Z6689 u44 44) u108 108),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3715,Z7622,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4014 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),Z4992,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2050,Z5611,Z2050,Z2050⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6928 u44 44) u108 108),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4439,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1574 u29 29),(R (R Z5116 u20 20) u84 84),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2297,(R Z5699 u120 120),Z2297,Z2297⟩,⟨(R u126 Z3202 126),(R Z7157 u74 74),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4746 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1759,Z5211,Z1759,Z1759⟩,⟨(R Z2453 u127 127),(R Z5799 u120 120),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3501,Z7325,Z3501,Z3501⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4865 u76 76) u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1921 u117 117),(R Z5308 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2651,(R Z6741 u74 74),Z2651,Z2651⟩,⟨Z3762,Z7702,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4131 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1198,Z5016,Z1198,Z1198⟩,⟨(R Z2082 u120 120),(R Z5629 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2936 57),Z7003,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4527,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u92 Z1637 92),(R (R Z5133 u20 20) u84 84),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u62 Z2351 62),Z5723,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3326,Z7195,Z3326,Z3326⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1793,(R Z5243 u117 117),Z1793,Z1793⟩,⟨Z2495,Z5826,Z2495,Z2495⟩,⟨Z3603,Z7437,Z3603,Z3603⟩⟩,⟨⟨(R u82 Z897 82),(R Z4887 u76 76),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1953,Z5462,Z1953,Z1953⟩,⟨Z2669,Z6806,Z2669,Z2669⟩,⟨Z3823,Z7776,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R (R Z7823 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u93 Z1051 93),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1981 7),Z5486,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2743 u61 61),Z6869,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z294,(R (R Z4168 u20 20) u84 84),Z294,Z294⟩,⟨(R Z1362 u28 28),(R Z5052 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2157 u44 44),Z5661,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z3022 57),(R (R (R Z7049 u44 44) u74 74) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z519,Z4614,Z519,Z519⟩,⟨(R u65 Z1704 65),(R (R Z5157 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2394 126),(R Z5757 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3386,Z7263,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),(R Z4829 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1834,Z5269,Z1834,Z1834⟩,⟨Z2581,(R (R Z5863 u117 117) u120 120),Z2581,Z2581⟩,⟨Z3670,Z7482,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3939,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,(R Z4963 u120 120),Z1112,Z1112⟩,⟨(R u71 Z2019 71),(R Z5594 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2818 126),Z6906,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4230,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z5090 u20 20) u84 84),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2228,Z5680,Z2228,Z2228⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R (R Z7114 u44 44) u74 74) u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z599,(R Z4724 u120 120),Z599,Z599⟩,⟨Z1744,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1744,Z1744⟩,⟨Z2428,(R Z5779 u117 117),Z2428,Z2428⟩,⟨Z3446,(R (R Z7283 u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z782,(R (R Z4846 u76 76) u120 120),Z782,Z782⟩,⟨(R Z1869 u108 108),(R Z5288 u117 117),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2620,Z6716,Z2620,Z2620⟩,⟨Z3722,(R (R Z7629 u44 44) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4038 u76 76) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),(R Z4999 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2057,Z5615,Z2057,Z2057⟩,⟨(R (R Z2877 u117 117) u127 127),Z6940,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4459 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1590 93),(R (R Z5120 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2318 u61 61),(R Z5705 u120 120),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7165 u74 74),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z654,(R (R (R Z4751 u20 20) u76 76) u84 84),Z654,Z654⟩,⟨Z1763,Z5215,Z1763,Z1763⟩,⟨Z2463,Z5805,Z2463,Z2463⟩,⟨Z3524,(R (R Z7366 u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z811,(R (R Z4872 u76 76) u117 117),Z811,Z811⟩,⟨Z1925,Z5436,Z1925,Z1925⟩,⟨Z2657,(R Z6747 u74 74),Z2657,Z2657⟩,⟨Z3776,(R (R Z7714 u44 44) u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4142 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1206,(R Z5025 u117 117),Z1206,Z1206⟩,⟨(R u57 Z2091 57),(R Z5634 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2941 57),Z7017,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4543 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 Z1650 92),(R (R Z5138 u20 20) u84 84),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u62 Z2360 62),(R Z5729 u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3337,Z7200,Z3337,Z3337⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4773 u76 76),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1805,Z5248,Z1805,Z1805⟩,⟨(R Z2503 u108 108),(R Z5833 u117 117),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3614,Z7442,Z3614,Z3614⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R Z4895 u76 76) u120 120),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1957,Z5468,Z1957,Z1957⟩,⟨Z2677,Z6824,Z2677,Z2677⟩,⟨Z3828,(R (R Z7791 u44 44) u108 108),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3876,(R (R Z7829 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z1076,Z4926,Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z5494,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2774 62),(R (R Z6878 u44 44) u108 108),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z298,(R (R (R Z4175 u20 20) u84 84) u117 117),Z298,Z298⟩,⟨(R u92 Z1373 92),(R (R Z5061 u20 20) u84 84),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2167,Z5666,Z2167,Z2167⟩,⟨(R u57 Z3032 57),(R Z7061 u74 74),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4627,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1717,(R (R (R Z5161 u20 20) u84 84) u117 117),Z1717,Z1717⟩,⟨(R u63 Z2404 63),Z5762,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3413,Z7267,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z751 71),(R Z4833 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1848,(R Z5273 u117 117),Z1848,Z1848⟩,⟨(R Z2586 u18 18),(R (R Z6013 u44 44) u108 108),(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3689,Z7486,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z3977 u20 20) u76 76) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1121 82),Z4983,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2030,Z5601,Z2030,Z2030⟩,⟨(R u63 Z2827 63),(R (R Z6913 u44 44) u108 108),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4342,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1516 62),(R (R Z5094 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2235,(R Z5689 u117 117),Z2235,Z2235⟩,⟨(R u92 Z3115 92),(R Z7143 u74 74),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z626,(R Z4738 u76 76),Z626,Z626⟩,⟨Z1751,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1751,Z1751⟩,⟨Z2434,(R Z5786 u120 120),Z2434,Z2434⟩,⟨Z3456,(R (R Z7288 u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z788,(R Z4852 u76 76),Z788,Z788⟩,⟨Z1885,(R Z5295 u120 120),Z1885,Z1885⟩,⟨Z2635,(R (R Z6727 u44 44) u108 108),Z2635,Z2635⟩,⟨Z3738,Z7668,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4051 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),Z5005,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2069,Z5620,Z2069,Z2069⟩,⟨Z2890,(R (R Z6967 u44 44) u108 108),Z2890,Z2890⟩⟩,⟨⟨(R u71 Z364 71),Z4482,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1608,(R (R (R Z5124 u20 20) u84 84) u120 120),Z1608,Z1608⟩,⟨Z2334,Z5712,Z2334,Z2334⟩,⟨(R u126 Z3302 126),(R Z7171 u74 74),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z663,(R (R (R Z4757 u20 20) u76 76) u84 84),Z663,Z663⟩,⟨Z1771,Z5220,Z1771,Z1771⟩,⟨(R Z2478 u64 64),Z5817,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3531,Z7378,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z828 1),(R Z4877 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1931,Z5443,Z1931,Z1931⟩,⟨Z2661,Z6759,Z2661,Z2661⟩,⟨Z3783,(R (R Z7723 u44 44) u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4150 u20 20) u84 84),Z267,Z267⟩,⟨(R Z1229 u84 84),Z5030,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2102 57),(R Z5640 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7024,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z444,(R Z4576 u117 117),Z444,Z444⟩,⟨Z1659,(R (R Z5143 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u62 Z2367 62),Z5736,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3353,(R (R Z7234 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),(R Z4777 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1815,(R Z5254 u117 117),Z1815,Z1815⟩,⟨Z2507,Z5841,Z2507,Z2507⟩,⟨Z3618,Z7459,Z3618,Z3618⟩⟩,⟨⟨(R Z942 u20 20),(R (R Z4904 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1963,Z5473,Z1963,Z1963⟩,⟨Z2694,Z6837,Z2694,Z2694⟩,⟨Z3833,(R (R Z7799 u44 44) u108 108),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R (R Z7808 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R Z967 u84 84),(R (R Z4911 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1971,(R Z5478 u120 120),Z1971,Z1971⟩,⟨(R (R Z2715 u84 84) u120 120),Z6858,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z287,(R (R Z4158 u20 20) u84 84),Z287,Z287⟩,⟨(R (R Z1234 u84 84) u120 120),Z5037,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2121 121),(R Z5648 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7031 u44 44) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z466 u26 26),Z4594,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u65 Z1692 65),(R (R Z5149 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2382 126),(R Z5744 u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3373,Z7246,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R Z4801 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1821,Z5260,Z1821,Z1821⟩,⟨(R u121 Z2535 121),(R Z5850 u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,Z7467,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R (R Z7843 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z1100,Z4932,Z1100,Z1100⟩,⟨(R u7 Z1997 7),(R Z5506 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2786 62),(R Z6892 u74 74),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4181 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1393 u89 89),(R (R Z5066 u20 20) u84 84),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),Z5672,(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,⟨(R u121 Z3048 121),(R Z7075 u74 74),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z547,(R Z4659 u117 117),Z547,Z547⟩,⟨Z1729,(R (R Z5167 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u63 Z2411 63),Z5768,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3425,(R (R Z7274 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨Z770,(R Z4839 u76 76),Z770,Z770⟩,⟨Z1857,Z5279,Z1857,Z1857⟩,⟨Z2598,Z6661,Z2598,Z2598⟩,⟨Z3710,Z7613,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3998 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R Z4988 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2044,Z5608,Z2044,Z2044⟩,⟨(R u63 Z2842 63),Z6923,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z337 7),Z4434,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u63 Z1563 63),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2240 u108 108),(R Z5695 u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u62 Z3193 62),(R Z7153 u74 74),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4743 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1756,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z1756,Z1756⟩,⟨(R Z2450 u127 127),(R Z5793 u120 120),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3472,Z7298,Z3472,Z3472⟩⟩,⟨⟨Z804,(R Z4860 u76 76),Z804,Z804⟩,⟨Z1908,(R Z5303 u117 117),Z1908,Z1908⟩,⟨Z2647,(R Z6736 u74 74),Z2647,Z2647⟩,⟨Z3758,(R (R Z7684 u44 44) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4121 u20 20) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1186,Z5010,Z1186,Z1186⟩,⟨(R Z2079 u120 120),Z5626,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z2902 u64 64),(R (R Z6988 u44 44) u108 108),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4505,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1630 u64 64),(R (R Z5130 u20 20) u84 84),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2346 u125 125),Z5718,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3319,(R (R Z7184 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z677,(R (R (R Z4762 u20 20) u76 76) u84 84),Z677,Z677⟩,⟨Z1790,Z5240,Z1790,Z1790⟩,⟨Z2488,Z5823,Z2488,Z2488⟩,⟨Z3559,(R (R Z7394 u44 44) u108 108),Z3559,Z3559⟩⟩,⟨⟨(R u65 Z849 65),(R Z4884 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1949,Z5458,Z1949,Z1949⟩,⟨Z2666,Z6788,Z2666,Z2666⟩,⟨Z3805,Z7731,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R (R Z7813 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R Z1044 u29 29),(R (R Z4915 u20 20) u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1975,Z5483,Z1975,Z1975⟩,⟨Z2735,(R (R Z6865 u44 44) u108 108),Z2735,Z2735⟩⟩,⟨⟨Z291,(R (R Z4165 u20 20) u84 84),Z291,Z291⟩,⟨Z1352,(R Z5043 u117 117),Z1352,Z1352⟩,⟨(R u121 Z2128 121),Z5656,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7036,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z514,(R Z4610 u120 120),Z514,Z514⟩,⟨(R u65 Z1700 65),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2390 126),Z5753,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3382,Z7260,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z739 71),(R Z4811 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1828,(R Z5265 u120 120),Z1828,Z1828⟩,⟨(R u121 Z2548 121),(R (R Z5857 u117 117) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3658,(R (R Z7475 u44 44) u108 108),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R (R Z7850 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z1105,Z4954,Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z5590,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2792 62),(R Z6896 u74 74),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4218,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,⟨(R Z2212 u44 44),(R Z5676 u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3069 u127 127),(R Z7080 u74 74),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4701,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1740,(R (R Z5172 u20 20) u84 84),Z1740,Z1740⟩,⟨(R u63 Z2418 63),(R Z5775 u117 117),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3437,(R (R Z7279 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨Z777,(R Z4843 u76 76),Z777,Z777⟩,⟨(R Z1866 u108 108),Z5285,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2607 u122 122),(R (R Z6693 u44 44) u108 108),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3716,(R (R Z7623 u44 44) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4022 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1149 7),Z4993,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2052,Z5612,Z2052,Z2052⟩,⟨(R (R Z2874 u117 117) u120 120),Z6933,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4443,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u93 Z1580 93),(R (R Z5117 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2304,Z5700,Z2304,Z2304⟩,⟨(R u126 Z3207 126),(R Z7158 u74 74),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z647,(R (R Z4747 u76 76) u117 117),Z647,Z647⟩,⟨Z1760,Z5212,Z1760,Z1760⟩,⟨Z2454,Z5800,Z2454,Z2454⟩,⟨Z3505,(R (R Z7339 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z808,(R Z4866 u76 76),Z808,Z808⟩,⟨(R Z1922 u117 117),(R Z5310 u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2652,(R Z6742 u74 74),Z2652,Z2652⟩,⟨Z3763,Z7705,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4137 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1202,(R Z5017 u117 117),Z1202,Z1202⟩,⟨Z2083,Z5630,Z2083,Z2083⟩,⟨(R u57 Z2937 57),Z7004,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4539 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u92 Z1638 92),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u62 Z2354 62),Z5725,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3328,Z7197,Z3328,Z3328⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R (R Z4766 u20 20) u76 76) u84 84),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1794,(R Z5244 u120 120),Z1794,Z1794⟩,⟨Z2500,(R Z5828 u117 117),Z2500,Z2500⟩,⟨Z3609,Z7439,Z3609,Z3609⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z4890 u76 76) u117 117),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1954,Z5465,Z1954,Z1954⟩,⟨Z2671,(R (R Z6814 u44 44) u108 108),Z2671,Z2671⟩,⟨Z3825,Z7777,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,Z7825,(R u65 Z23 65)⟩,⟨(R u93 Z1054 93),(R (R Z4919 u20 20) u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1984 7),Z5488,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2744 u61 61),(R (R Z6870 u44 44) u108 108),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z295,(R (R Z4170 u20 20) u84 84),Z295,Z295⟩,⟨(R Z1364 u28 28),(R Z5054 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2159 u44 44),Z5663,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7052 u74 74),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z532,Z4623,Z532,Z532⟩,⟨Z1706,(R (R Z5158 u20 20) u84 84),Z1706,Z1706⟩,⟨Z2396,(R Z5758 u120 120),Z2396,Z2396⟩,⟨Z3388,Z7264,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),(R Z4830 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1837,Z5270,Z1837,Z1837⟩,⟨(R Z2582 u18 18),(R Z5864 u117 117),(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3671,(R (R Z7483 u44 44) u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3947,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1114 82),Z4964,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u71 Z2021 71),(R Z5595 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6909,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4231,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5091 u20 20) u84 84),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2230,(R Z5683 u117 117),Z2230,Z2230⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z7124 u44 44) u74 74) u108 108),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1746,(R (R Z5176 u20 20) u84 84),Z1746,Z1746⟩,⟨Z2429,(R Z5780 u120 120),Z2429,Z2429⟩,⟨Z3447,Z7285,Z3447,Z3447⟩⟩,⟨⟨Z783,(R Z4847 u76 76),Z783,Z783⟩,⟨(R Z1870 u108 108),(R Z5289 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2623,Z6723,Z2623,Z2623⟩,⟨Z3733,Z7636,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4039 u76 76) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1167 71),Z5000,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,Z5617,Z2058,Z2058⟩,⟨Z2884,Z6941,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z361 71),Z4470,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1591 93),(R (R Z5121 u20 20) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2319 u61 61),Z5709,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7167 u44 44) u74 74) u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z655,(R (R (R Z4753 u20 20) u76 76) u84 84),Z655,Z655⟩,⟨Z1764,Z5216,Z1764,Z1764⟩,⟨Z2469,(R (R Z5811 u117 117) u120 120),Z2469,Z2469⟩,⟨Z3527,Z7370,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4873 u76 76) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1926,(R Z5439 u117 117),Z1926,Z1926⟩,⟨Z2658,Z6751,Z2658,Z2658⟩,⟨Z3778,Z7715,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4145 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1207 u20 20),(R Z5026 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2095 57),(R Z5635 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),(R (R Z7018 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4554,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 Z1651 92),(R (R Z5140 u20 20) u84 84),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u62 Z2362 62),Z5730,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3341,Z7201,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z707 7),(R Z4774 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1808,Z5249,Z1808,Z1808⟩,⟨Z2504,(R Z5835 u120 120),Z2504,Z2504⟩,⟨Z3615,Z7443,Z3615,Z3615⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R (R Z4898 u76 76) u117 117) u120 120),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1960,(R Z5469 u117 117),Z1960,Z1960⟩,⟨Z2678,(R (R Z6825 u44 44) u108 108),Z2678,Z2678⟩,⟨Z3829,(R (R Z7792 u44 44) u108 108),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,(R (R Z7837 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z1078,Z4927,Z1078,Z1078⟩,⟨(R u7 Z1992 7),(R Z5495 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2777 62),(R (R Z6879 u44 44) u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4177 u20 20) u84 84) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u92 Z1374 92),(R (R Z5062 u20 20) u84 84),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5667,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u57 Z3033 57),(R (R (R Z7064 u44 44) u74 74) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4635 u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1720,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1720,Z1720⟩,⟨Z2406,Z5763,Z2406,Z2406⟩,⟨Z3415,(R (R Z7268 u44 44) u108 108),Z3415,Z3415⟩⟩,⟨⟨Z754,(R (R Z4834 u76 76) u117 117),Z754,Z754⟩,⟨Z1850,(R Z5274 u120 120),Z1850,Z1850⟩,⟨Z2587,Z6089,Z2587,Z2587⟩,⟨Z3690,Z7487,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1126 u94 94),Z4984,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2035,Z5602,Z2035,Z2035⟩,⟨(R u63 Z2830 63),Z6914,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z333 71),Z4343,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u62 Z1520 62),(R (R Z5095 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2236 u108 108),(R Z5690 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7146 u74 74),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4739 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1752,(R (R Z5181 u20 20) u84 84),Z1752,Z1752⟩,⟨Z2438,Z5789,Z2438,Z2438⟩,⟨Z3458,(R (R Z7289 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z794,(R Z4853 u76 76),Z794,Z794⟩,⟨Z1893,Z5296,Z1893,Z1893⟩,⟨Z2642,Z6730,Z2642,Z2642⟩,⟨Z3739,(R (R Z7669 u44 44) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4052 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1174 71),Z5006,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2071,(R Z5621 u117 117),Z2071,Z2071⟩,⟨Z2891,Z6968,Z2891,Z2891⟩⟩,⟨⟨(R u71 Z365 71),Z4486,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1614,(R (R Z5125 u20 20) u84 84),Z1614,Z1614⟩,⟨Z2336,(R Z5713 u117 117),Z2336,Z2336⟩,⟨(R u126 Z3303 126),(R Z7172 u74 74),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z664,(R (R (R Z4758 u20 20) u76 76) u84 84),Z664,Z664⟩,⟨Z1773,Z5236,Z1773,Z1773⟩,⟨(R (R Z2479 u44 44) u64 64),Z5818,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3534,(R (R Z7384 u44 44) u108 108),Z3534,Z3534⟩⟩,⟨⟨(R Z833 u18 18),(R (R Z4879 u76 76) u117 117),(R Z833 u18 18),(R Z833 u18 18)⟩,⟨Z1936,Z5446,Z1936,Z1936⟩,⟨Z2662,(R (R Z6760 u44 44) u108 108),Z2662,Z2662⟩,⟨Z3784,Z7726,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4151 u20 20) u84 84),Z268,Z268⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5032 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2112 121),Z5641,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2955 121),Z7026,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z453,(R Z4578 u120 120),Z453,Z453⟩,⟨(R u1 Z1663 1),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2368 62),(R Z5739 u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3355,Z7239,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R Z4778 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1816,(R Z5255 u120 120),Z1816,Z1816⟩,⟨(R u57 Z2509 57),(R Z5843 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,Z7461,Z3619,Z3619⟩⟩,⟨⟨Z958,(R (R Z4906 u20 20) u84 84),Z958,Z958⟩,⟨Z1965,Z5474,Z1965,Z1965⟩,⟨Z2695,(R (R Z6852 u44 44) u108 108),Z2695,Z2695⟩,⟨Z3835,Z7800,Z3835,Z3835⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33326 ok33326)
