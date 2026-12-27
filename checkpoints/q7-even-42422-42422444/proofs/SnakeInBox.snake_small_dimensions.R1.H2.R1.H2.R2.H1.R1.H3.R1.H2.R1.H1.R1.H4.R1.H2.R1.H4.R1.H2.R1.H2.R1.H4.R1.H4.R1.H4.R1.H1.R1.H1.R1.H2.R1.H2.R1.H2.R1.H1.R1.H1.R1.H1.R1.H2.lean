import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s20997 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112163608911944) (lf 155653) (lf 155653)) (node (lf 90068884532267569981440010) (lf 1117018059967332392) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750412361) (lf 7453115184498247565320) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007675) (lf 12752191550) (lf 1007675) (lf 1007675))) (node (node (lf 1400971) (lf 1026915279751708696) (lf 1400971) (lf 1400971)) (node (lf 132503030833297) (lf 918836590779252790) (lf 132503030833297) (lf 132503030833297)) (node (lf 104576584825608357357961242) (lf 130851011411976) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3309863)) (node (node (lf 945853788618670227) (lf 954863187030343734) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12819243169) (lf 8855392020763685584954) (lf 12819243169) (lf 12819243169)) (node (lf 15369789603) (lf 14898937876) (lf 15369789603) (lf 15369789603)) (lf 3359079)) (node (node (lf 14966579351) (lf 1080989265364385892) (lf 14966579351) (lf 14966579351)) (node (lf 1477224663142154308) (lf 1080992567120494698) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16175194347) (lf 12349341728) (lf 16175194347) (lf 16175194347)) (lf 109961632899144))) (node (node (node (lf 1335443) (lf 116557292945492) (lf 1335443) (lf 1335443)) (node (lf 33538124898317) (lf 918836590108164140) (lf 33538124898317) (lf 33538124898317)) (node (lf 132506252353737) (lf 7305586267904576503816) (lf 132506252353737) (lf 132506252353737)) (node (lf 16510730430) (lf 111063425695806) (lf 16510730430) (lf 16510730430))) (node (node (lf 385041) (lf 126457528238104) (lf 385041) (lf 385041)) (node (lf 1499191) (lf 1080976072969682998) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 91268860657676) (lf 15101305051) (lf 15101305051)) (lf 3424567)) (node (node (lf 18143619768341) (lf 1053944577855930426) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161600707) (lf 9150593969139103825978) (lf 14161600707) (lf 14161600707)) (node (lf 129757741613220) (lf 8191102048734865047574) (lf 129757741613220) (lf 129757741613220)) (lf 3424627)) (node (node (lf 2885984291) (lf 1116987273641295912) (lf 2885984291) (lf 2885984291)) (node (lf 129206509478091) (lf 8486529211176512684116) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657386792662171696) (lf 96768029491236) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 136349911965816))) (node (node (node (lf 13221568645) (lf 1117015862219309152) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907596) (lf 954857684774584364) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916739) (lf 6125039683181291503624) (lf 14295916739) (lf 14295916739)) (lf 3293449)) (node (node (lf 7600842271574581133446) (lf 1053968763756265496) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1515703) (lf 8412697182392592056374) (lf 1515703) (lf 1515703)) (node (lf 15101321435) (lf 792716001010696212) (lf 15101321435) (lf 15101321435)) (lf 3162443)) (node (node (lf 120409073901723) (lf 125358017052772) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377215173) (lf 116561923457108) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407546245323) (lf 8191237156723686408214) (lf 131407546245323) (lf 131407546245323)) (lf 3416479)) (node (node (lf 11611185315) (lf 1116994970222805032) (lf 11611185315) (lf 11611185315)) (node (lf 130306155323589) (lf 1117018059967332438) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 12349390886) (lf 2023651) (lf 2023651)) (lf 837764098019508268))) (node (node (node (lf 79790579942186610048679940) (lf 10469687320) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040452267) (lf 8634058105779951190060) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248672326) (lf 93467615510536) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3293463)) (node (node (lf 10805715081) (lf 136349911810088) (lf 10805715081) (lf 10805715081)) (node (lf 102816283967642) (lf 8633977048683239768122) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101305041) (lf 10737680404) (lf 15101305041) (lf 15101305041)) (lf 3359067)) (node (node (lf 4228128799) (lf 128653330301014) (lf 4228128799) (lf 4228128799)) (node (lf 56630687899719) (lf 1026940575498928218) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693613) (lf 909828290133966874) (lf 7315693613) (lf 7315693613)) (lf 9060401176)) (node (node (lf 1035923583015338118) (lf 1053958868151468072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 8486529217773582450784) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 7453376411968333201450) (lf 7986667575) (lf 7986667575)) (lf 1035927979182309430)))) (node (node (node (node (lf 1106053) (lf 1053952273028038728) (lf 1106053) (lf 1106053)) (node (lf 129204361715875) (lf 1117021358502264872) (lf 129204361715875) (lf 129204361715875)) (node (lf 12396716465226540187664) (lf 792708304429285384) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 958525) (lf 13289062470) (lf 958525) (lf 958525))) (node (node (lf 1206973497100812292) (lf 100061329932312) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3959873587) (lf 8855274924974350483510) (lf 3959873587) (lf 3959873587)) (node (lf 121510733373595) (lf 7231799293808627335180) (lf 121510733373595) (lf 121510733373595)) (lf 3162411)) (node (node (lf 1243039678052057092) (lf 1026920781068402742) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12752126112) (lf 1053944574500323386) (lf 12752126112) (lf 12752126112)) (node (lf 15772442819) (lf 8191048005539336503318) (lf 15772442819) (lf 15772442819)) (lf 3359083)) (node (node (lf 10625756950164884619280) (lf 1117019161895043174) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 114912455614601) (lf 1026937269984608340) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192058063) (lf 7674755349754201849888) (lf 132507192058063) (lf 132507192058063)) (lf 116558702665812))) (node (node (node (lf 1089541) (lf 1117009264881107028) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 8412553061706957799468) (lf 97318390292645) (lf 97318390292645)) (node (lf 8265082710607389065360) (lf 82472499068936) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3187075) (lf 7674755370644922777670) (lf 3187075) (lf 3187075))) (node (node (lf 1302673) (lf 1026937269984591896) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 8412670160794827784246) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305045) (lf 7010555458514021908492) (lf 15101305045) (lf 15101305045)) (lf 3391803)) (node (node (lf 1269787) (lf 109961632464968) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 8634112156672061128762) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219110) (lf 93468555034646) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3252619)) (node (node (lf 12013838499) (lf 981884780365135912) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 8634112170965712289876) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507057660081) (lf 7453340379872779288612) (lf 132507057660081) (lf 132507057660081)) (lf 13691314216))) (node (node (node (lf 1105927) (lf 1080990363735162982) (lf 1105927) (lf 1105927)) (node (lf 3288719399) (lf 8486457131592242069548) (lf 3288719399) (lf 3288719399)) (node (lf 981901281160872082) (lf 8191075019440519381000) (lf 981901281160872082) (lf 981901281160872082)) (lf 3293453)) (node (node (lf 3288473613) (lf 94568469332008) (lf 3288473613) (lf 3288473613)) (node (lf 34638710399003) (lf 8486529194683838267446) (lf 34638710399003) (lf 34638710399003)) (node (lf 14967070927) (lf 909809593067159572) (lf 14967070927) (lf 14967070927)) (lf 3211601)) (node (node (lf 8043618172539944263818) (lf 136353133330552) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111747289221) (lf 1035944476218802260) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407411765419) (lf 114359276273686) (lf 131407411765419) (lf 131407411765419)) (lf 3539325)) (node (node (lf 15369281669) (lf 119860458373160) (lf 15369281669) (lf 15369281669)) (node (lf 130305886822541) (lf 1117024657037197398) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 111061815083046) (lf 1859763) (lf 1859763)) (lf 112161729896492))) (node (node (node (lf 79791760605869320014209030) (lf 128653330300952) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1450033) (lf 8634085127377715462188) (lf 1450033) (lf 1450033)) (node (lf 16711950537) (lf 1071957875511640072) (lf 16711950537) (lf 16711950537)) (lf 3277083)) (node (node (lf 14027071633) (lf 954857689472204844) (lf 14027071633) (lf 14027071633)) (node (lf 1432179320012783646) (lf 1008918479200059450) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1013431976714698912) (lf 909820588183601172) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162463)) (node (node (lf 6375596059) (lf 1026940572277702746) (lf 6375596059) (lf 6375596059)) (node (lf 127007083520195) (lf 1117012568046501978) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906726061) (lf 111061009776666) (lf 15906726061) (lf 15906726061)) (lf 125353386082328)) (node (node (lf 26940786663461) (lf 125351037157416) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 9150621013826612281444) (lf 7449862223) (lf 7449862223)) (node (lf 2023655) (lf 111062083518506) (lf 2023655) (lf 2023655)) (lf 1080963975456096310)))) (node (node (node (node (lf 1597573) (lf 116561923858516) (lf 1597573) (lf 1597573)) (node (lf 8633913990596238000266) (lf 7822239236948668891180) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709085573321) (lf 936823494652624904) (lf 123709085573321) (lf 123709085573321)) (node (lf 14020074998952721350716) (lf 13557497930) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 112710479126669) (lf 1026922976333217816) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466515) (lf 8633977046484216512566) (lf 1466515) (lf 1466515)) (node (lf 999920078253867210) (lf 7453178237092054122508) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309867)) (node (node (lf 47832447000599) (lf 900822190525055034) (lf 47832447000599) (lf 47832447000599)) (node (lf 5033730115) (lf 8412697184591615311930) (lf 5033730115) (lf 5033730115)) (node (lf 13134604257418382426148) (lf 7453205264187376533526) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3211631)) (node (node (lf 123705863954589) (lf 819749693805658152) (lf 123705863954589) (lf 123705863954589)) (node (lf 13490495625) (lf 8412697198885266473044) (lf 13490495625) (lf 13490495625)) (node (lf 16040943823) (lf 7305658340891777351716) (lf 16040943823) (lf 16040943823)) (lf 119857237549146))) (node (node (node (lf 1409392645) (lf 136348502523990) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125925) (lf 112161729462316) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 828747002958528520) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 122059079008326) (lf 3252619) (lf 3252619))) (node (node (lf 1433739) (lf 1026940568519524376) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 981884780365398070) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803997) (lf 12349177868) (lf 14832803997) (lf 14832803997)) (lf 3277119)) (node (node (lf 10404369013426501148682) (lf 1035937875927810120) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 11953868501719538221060) (lf 9150639005135377612858) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108012517094375590) (lf 96767089967126) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3449251)) (node (node (lf 15235080355) (lf 1080963973643681832) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 1035947767908483158) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507124760752) (lf 7453250308979743342630) (lf 132507124760752) (lf 132507124760752)) (lf 123154362794024))) (node (node (node (lf 581639) (lf 1117021359777448042) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 1008900880974135340) (lf 4228243495) (lf 4228243495)) (node (lf 12544308438262509879316) (lf 7453223270889304653832) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3244303)) (node (node (lf 5435957257) (lf 13691486248) (lf 5435957257) (lf 5435957257)) (node (lf 94905178115550791936065562) (lf 8634112154473037873206) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1585320401457348688) (lf 891797393312530452) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391829)) (node (node (lf 121506840682637) (lf 1026937273742819412) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412670170696942895236) (lf 119860458373206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1062978719843958954) (lf 7453223280784909303834) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 10470088728)) (node (node (lf 30239321546787) (lf 128656551526440) (lf 30239321546787) (lf 30239321546787)) (node (lf 8707854109071898132620) (lf 8486529214475047567450) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958565) (lf 828759099868315690) (lf 958565) (lf 958565)) (lf 900819990092513334))) (node (node (node (lf 109960357789828) (lf 13690535960) (lf 109960357789828) (lf 109960357789828)) (node (lf 11215841098488869093392) (lf 8855464070661142249516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16644833480) (lf 7453376393276635529224) (lf 16644833480) (lf 16644833480)) (lf 3244321)) (node (node (lf 1543675923) (lf 1026915283510263852) (lf 1543675923) (lf 1543675923)) (node (lf 1564859) (lf 1080976073238118458) (lf 1564859) (lf 1564859)) (node (lf 6778806339) (lf 909831583300042772) (lf 6778806339) (lf 6778806339)) (lf 3490145)) (node (node (lf 10805829787) (lf 1117012564825276506) (lf 10805829787) (lf 10805829787)) (node (lf 1035937878814244998) (lf 1080987069562355808) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676941) (lf 90170691190816) (lf 15906676941) (lf 15906676941)) (lf 10470088744)) (node (node (lf 1333091880732508196) (lf 1026940568519524392) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040730831) (lf 9150639029324633423974) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161204) (lf 909828291610361904) (lf 206716307161204) (lf 206716307161204)) (lf 954865384912748602)))) (node (node (node (node (lf 1597575) (lf 125358016913508) (lf 1597575) (lf 1597575)) (node (lf 33538393350187) (lf 8412535047308448284716) (lf 33538393350187) (lf 33538393350187)) (node (lf 132505178579145) (lf 6272568599774962565128) (lf 132505178579145) (lf 132505178579145)) (node (lf 16577847487) (lf 7453376422963449479230) (lf 16577847487) (lf 16577847487))) (node (node (lf 7527046280383705464964) (lf 1116994970222805016) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12349489316) (lf 1008918478931623990) (lf 12349489316) (lf 12349489316)) (node (lf 1810525) (lf 7453223273088327909388) (lf 1810525) (lf 1810525)) (lf 3178801)) (node (node (lf 86871553228934) (lf 981886983817871418) (lf 86871553228934) (lf 86871553228934)) (node (lf 13624713411) (lf 8412724206189379584058) (lf 13624713411) (lf 13624713411)) (node (lf 129757741859012) (lf 6493992586751244533782) (lf 129757741859012) (lf 129757741859012)) (lf 3457393)) (node (node (lf 15100813469) (lf 94563771711528) (lf 15100813469) (lf 15100813469)) (node (lf 12175256455500754599946) (lf 8412724220483030745172) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8855513644349823500462) (lf 7010528450110397169700) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 128653330538602))) (node (node (node (lf 4630683653) (lf 1035951068658057312) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577741) (lf 1035940076024807468) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151123) (lf 7674539163777948139528) (lf 5839151123) (lf 5839151123)) (lf 3547567)) (node (node (lf 1695879) (lf 1080987063388209176) (lf 1695879) (lf 1695879)) (node (lf 105015642841239) (lf 1053942375477067830) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 7674755338759085572108) (lf 53332690034775) (lf 53332690034775)) (lf 3178821)) (node (node (lf 120407194837147) (lf 116561924030548) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747289283) (lf 8486484168583169130568) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076604459) (lf 999900282413105174) (lf 61030076604459) (lf 61030076604459)) (lf 3187075)) (node (node (lf 55528088969251) (lf 102260353220648) (lf 55528088969251) (lf 55528088969251)) (node (lf 130305886871749) (lf 1026943867054456918) (lf 130305886871749) (lf 130305886871749)) (node (lf 1007715) (lf 7453277330577507614758) (lf 1007715) (lf 1007715)) (lf 131950724382760))) (node (node (node (lf 1630343) (lf 102265050841112) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 1116987273641639980) (lf 12819243183) (lf 12819243183)) (node (lf 47834326425623) (lf 7453232278088559411208) (lf 47834326425623) (lf 47834326425623)) (lf 3162391)) (node (node (lf 9731940489) (lf 123155772080168) (lf 9731940489) (lf 9731940489)) (node (lf 102816351084699) (lf 9150639002936354357302) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025212065) (lf 10334978068) (lf 123710025212065) (lf 123710025212065)) (lf 3359063)) (node (node (lf 120956816408716) (lf 119857237147734) (lf 120956816408716) (lf 120956816408716)) (node (lf 47833655337027) (lf 128656551526486) (lf 47833655337027) (lf 47833655337027)) (node (lf 7315742821) (lf 828755800259641370) (lf 7315742821) (lf 7315742821)) (lf 109960223064088)) (node (node (lf 88858040197222780681601030) (lf 981901273039798312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465227) (lf 8634112174264247173210) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 936849888971980842) (lf 8121147479) (lf 8121147479)) (lf 100064618528822))) (node (node (node (lf 352267) (lf 136347495235608) (lf 352267) (lf 352267)) (node (lf 132503030849709) (lf 9150620983040286703660) (lf 132503030849709) (lf 132503030849709)) (node (lf 51133398278219) (lf 111059801817096) (lf 51133398278219) (lf 51133398278219)) (lf 3162407)) (node (node (lf 10403111059) (lf 1116987276057837612) (lf 10403111059) (lf 10403111059)) (node (lf 12819325103) (lf 8265096210403906191418) (lf 12819325103) (lf 12819325103)) (node (lf 6913024035) (lf 13288128532) (lf 6913024035) (lf 6913024035)) (lf 3424613)) (node (node (lf 10671579287) (lf 1080987066341130336) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 1080989268585611364) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 7453250305681208459296) (lf 1957999) (lf 1957999)) (lf 100066028216374)) (node (node (lf 32438747504683) (lf 1026943867054456872) (lf 32438747504683) (lf 32438747504683)) (node (lf 14966972615) (lf 101165405528090) (lf 14966972615) (lf 14966972615)) (node (lf 16712130745) (lf 108863462883376) (lf 16712130745) (lf 16712130745)) (lf 1026922978950807610))))) (node (node (node (node (node (lf 286725) (lf 1008916276754251848) (lf 286725) (lf 286725)) (node (lf 102816082665643) (lf 1053968763756265512) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192783) (lf 76974940848136) (lf 62128917192783) (lf 62128917192783)) (node (lf 1007725) (lf 13154844740) (lf 1007725) (lf 1007725))) (node (node (lf 1663115) (lf 1053936877918584856) (lf 1663115) (lf 1663115)) (node (lf 16174686353) (lf 7822257256844736544822) (lf 16174686353) (lf 16174686353)) (node (lf 104576584816600607743361050) (lf 909804095509004300) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3408169)) (node (node (lf 46730922074131) (lf 100066027814966) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416589985) (lf 9150539925943575281722) (lf 12416589985) (lf 12416589985)) (node (lf 15772475619) (lf 6272586621870053474326) (lf 15772475619) (lf 15772475619)) (lf 3408231)) (node (node (lf 14966841503) (lf 1117018062383415396) (lf 14966841503) (lf 14966841503)) (node (lf 114912455614661) (lf 1117021364139524202) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507192090831) (lf 7453340377673756033056) (lf 132507192090831) (lf 132507192090831)) (lf 13691486343))) (node (node (node (lf 1597587) (lf 116557561380948) (lf 1597587) (lf 1597587)) (node (lf 33538393350181) (lf 7822257251347178405932) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709085524113) (lf 7453160220494521352200) (lf 123709085524113) (lf 123709085524113)) (node (lf 16510599358) (lf 108864805060676) (lf 16510599358) (lf 16510599358))) (node (node (lf 81605370723245044590002182) (lf 131955086458904) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307680279) (lf 1117004869988712502) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832853205) (lf 7453250294686092181516) (lf 14832853205) (lf 14832853205)) (lf 3473719)) (node (node (lf 13745439023113) (lf 1080966175620202554) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161633475) (lf 8486529196882861523002) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 91269531746326) (lf 1892455) (lf 1892455)) (lf 3473779)) (node (node (lf 2886000675) (lf 837769590141796392) (lf 2886000675) (lf 2886000675)) (node (lf 129206375243971) (lf 8634103163766457532500) (lf 129206375243971) (lf 129206375243971)) (node (lf 1657386792527724592) (lf 882806693040783396) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 100064886702120))) (node (node (node (lf 11074117765) (lf 1035953267949748324) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 8043735273822407524396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 6493974564656153624584) (lf 14295916691) (lf 14295916691)) (lf 3178765)) (node (node (lf 1187857) (lf 1117019159478976536) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 8634058111277509328950) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195679) (lf 101165136265236) (lf 123710025195679) (lf 123710025195679)) (lf 3195211)) (node (node (lf 120409073868947) (lf 126457528680550) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111478853765) (lf 981901280690258004) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407546245291) (lf 107762206408726) (lf 131407546245291) (lf 131407546245291)) (lf 3441021)) (node (node (lf 15369281699) (lf 981894675969933352) (lf 15369281699) (lf 15369281699)) (node (lf 114912724033677) (lf 1053968763756265558) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 7453340380972290916390) (lf 2023635) (lf 2023635)) (lf 900814492534374444))) (node (node (node (lf 79791760533807327459983364) (lf 119857237147672) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819226791) (lf 8855419034664868462636) (lf 12819226791) (lf 12819226791)) (node (lf 12618104422856248672278) (lf 96766150443016) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162395)) (node (node (lf 11879456905) (lf 819749700650844204) (lf 11879456905) (lf 11879456905)) (node (lf 4094124077) (lf 954875283671515194) (lf 4094124077) (lf 4094124077)) (node (lf 15101304993) (lf 909817289648668692) (lf 15101304993) (lf 15101304993)) (lf 3391835)) (node (node (lf 6375612447) (lf 131951865233494) (lf 6375612447) (lf 6375612447)) (node (lf 56630151012419) (lf 1035947774753685594) (lf 56630151012419) (lf 56630151012419)) (node (lf 16175177963) (lf 7453340374375221149722) (lf 16175177963) (lf 16175177963)) (lf 119855827861528)) (node (node (lf 1035927981061849222) (lf 1080980466318344232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 9150612004428334268512) (lf 6375989323) (lf 6375989323)) (node (lf 2040055) (lf 108863060230186) (lf 2040055) (lf 2040055)) (lf 1053942377423388726)))) (node (node (node (node (lf 1138821) (lf 1080973870792310856) (lf 1138821) (lf 1138821)) (node (lf 6862972516324592599178) (lf 1117024657037197352) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396716473473078771728) (lf 101164196724744) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 893021) (lf 1071965575314260038) (lf 893021) (lf 893021))) (node (node (lf 9887652990688889487364) (lf 1053942375476805656) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1499315) (lf 9150422830154240180278) (lf 1499315) (lf 1499315)) (node (lf 122610245066955) (lf 7453160222693544607756) (lf 122610245066955) (lf 122610245066955)) (lf 3195179)) (node (node (lf 1243039678253408260) (lf 1053942378832674870) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12349472928) (lf 1080966172667199546) (lf 12349472928) (lf 12349472928)) (node (lf 8634112179769926238370) (lf 6272613643467817746454) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391851)) (node (node (lf 1297089471455674384) (lf 1080992563899269226) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 13490512009) (lf 1053958868151484500) (lf 13490512009) (lf 13490512009)) (node (lf 16175194319) (lf 111061412429856) (lf 16175194319) (lf 16175194319)) (lf 10470088790))) (node (node (node (lf 872488965) (lf 1117009265149542484) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 8633913990591875072044) (lf 97318390292621) (lf 97318390292621)) (node (lf 8855378520966094717072) (lf 8781325793804024987656) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3195139) (lf 8191264204709729747014) (lf 3195139) (lf 3195139))) (node (node (lf 1433745) (lf 1053958868151468056) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578646) (lf 8486457137089800208438) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305037) (lf 7674638245168773726220) (lf 15101305037) (lf 15101305037)) (lf 3440955)) (node (node (lf 50031738740763) (lf 981894680399265864) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042021443) (lf 8855473085556978401338) (lf 55531042021443) (lf 55531042021443)) (node (lf 1108016365720846534) (lf 828759098526138390) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3375481)) (node (node (lf 15235063971) (lf 1008906378532012072) (lf 15235063971) (lf 15235063971)) (node (lf 8634004080183119200394) (lf 9150621005030519259220) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507124990160) (lf 114360215797796) (lf 132507124990160) (lf 132507124990160)) (lf 116557292929064))) (node (node (node (lf 73735) (lf 1117019160754192486) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 8855392013067104190508) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 87970057289736) (lf 1744981) (lf 1744981)) (lf 3326221)) (node (node (lf 5435957261) (lf 100066027552808) (lf 5435957261) (lf 5435957261)) (node (lf 34638576050203) (lf 8634103147273783115830) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926708908190) (lf 936831191234035732) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3293521)) (node (node (lf 8043618171440365453450) (lf 116558702231636) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125908377182341) (lf 1053958874728317012) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071986469458690250) (lf 7453205266386399789082) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3383707)) (node (node (lf 1026915284114751620) (lf 123158993305640) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132676) (lf 8412724223781565628506) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1728691) (lf 114360350015526) (lf 1728691) (lf 1728691)) (lf 1008900883591462956))) (node (node (node (lf 79174032212100) (lf 131951865233432) (lf 79174032212100) (lf 79174032212100)) (node (lf 62125695688745) (lf 9150593961442522431532) (lf 62125695688745) (lf 62125695688745)) (node (lf 15034122440) (lf 7453340364479616499720) (lf 15034122440) (lf 15034122440)) (lf 3293467)) (node (node (lf 14027202705) (lf 94568469676076) (lf 14027202705) (lf 14027202705)) (node (lf 1432179319744348190) (lf 1026932877709574202) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1859683) (lf 909823886718533652) (lf 1859683) (lf 1859683)) (lf 3318163)) (node (node (lf 4228112407) (lf 1035947771532460122) (lf 4228112407) (lf 4228112407)) (node (lf 127007486189767) (lf 1026943874033811552) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175177957) (lf 114359544709146) (lf 16175177957) (lf 16175177957)) (lf 126452897726488)) (node (node (lf 22542605918217) (lf 131948912230440) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448523) (lf 8855491123045232099428) (lf 14027448523) (lf 14027448523)) (node (lf 2023607) (lf 8781559999676346351658) (lf 2023607) (lf 2023607)) (lf 1116992772206690358)))) (node (node (node (node (lf 1138823) (lf 13691314262) (lf 1138823) (lf 1138823)) (node (lf 8633913991695749628042) (lf 819749695953223724) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132505178595529) (lf 999873890375335944) (lf 132505178595529) (lf 132505178595529)) (node (lf 1941725) (lf 13960151120) (lf 1941725) (lf 1941725))) (node (node (lf 112710479093893) (lf 1035930175722176536) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550824099) (lf 954875283403079734) (lf 12550824099) (lf 12550824099)) (node (lf 999920078253867162) (lf 7305631306099873546252) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391789)) (node (node (lf 84022336846697872777953286) (lf 112162669559866) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5570601027) (lf 8634058113476532584506) (lf 5570601027) (lf 5570601027)) (node (lf 13134604257418382180388) (lf 8191075027137100775446) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3285391)) (node (node (lf 15100813471) (lf 837764092583575592) (lf 15100813471) (lf 15100813471)) (node (lf 14027399305) (lf 8486484175180238897236) (lf 14027399305) (lf 14027399305)) (node (lf 16040943791) (lf 7453232293481722200100) (lf 16040943791) (lf 16040943791)) (lf 123155772432480))) (node (node (node (lf 2483134469) (lf 1117012563415990362) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 981896880496263212) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839167571) (lf 7010456377123196321800) (lf 5839167571) (lf 5839167571)) (node (lf 3318163) (lf 130855172161606) (lf 3318163) (lf 3318163))) (node (node (lf 1695883) (lf 1035947767908483096) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 1008906378532274230) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832738461) (lf 7453340366678639755276) (lf 14832738461) (lf 14832738461)) (lf 3309887)) (node (node (lf 85232590957989897410068490) (lf 1053952274437324872) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11953940559313576148996) (lf 9150666026733141884986) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108016365720617126) (lf 882806692101259286) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473785)) (node (node (lf 12013887651) (lf 1116992771199516712) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301387) (lf 1053962166686400598) (lf 121510062301387) (lf 121510062301387)) (node (lf 132506990543024) (lf 93469628776486) (lf 132506990543024) (lf 132506990543024)) (lf 125353654517800))) (node (node (node (lf 1122439) (lf 1117024658312331376) (lf 1122439) (lf 1122439)) (node (lf 7449600047) (lf 1026915279752052780) (lf 7449600047) (lf 7449600047)) (node (lf 14295916741) (lf 90169080578056) (lf 14295916741) (lf 14295916741)) (lf 3260687)) (node (node (lf 3288604689) (lf 116558702215208) (lf 3288604689) (lf 3288604689)) (node (lf 105015911276715) (lf 8855473083357955145782) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401457348640) (lf 909811792090447892) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3424597)) (node (node (lf 87971467575436) (lf 1035944472997576788) (lf 87971467575436) (lf 87971467575436)) (node (lf 8412670172895966150788) (lf 123158993305686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071985919098699946) (lf 6272640667264605274138) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 10470121496)) (node (node (lf 30239724216359) (lf 131955086458920) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854107422429315212) (lf 8634103167064992415834) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958549) (lf 7453277332776530870314) (lf 958549) (lf 958549)) (lf 112162400952374))) (node (node (node (lf 109960827576454) (lf 123151745089560) (lf 109960827576454) (lf 109960827576454)) (node (lf 11216124826914795126800) (lf 9150611975841031946284) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136354475966664) (lf 108860778528776) (lf 136354475966664) (lf 136354475966664)) (lf 3277089)) (node (node (lf 1812111379) (lf 1035922482765021228) (lf 1812111379) (lf 1812111379)) (node (lf 1564855) (lf 1117004870257147962) (lf 1564855) (lf 1564855)) (node (lf 6778806307) (lf 13153894420) (lf 6778806307) (lf 6778806307)) (lf 3514795)) (node (node (lf 10805829783) (lf 1026943870812586080) (lf 10805829783) (lf 10805829783)) (node (lf 1035941177416278150) (lf 1117015866581385312) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906676909) (lf 6494001599448057430048) (lf 15906676909) (lf 15906676909)) (lf 10470121512)) (node (node (lf 1333088032240467976) (lf 1035947767908483112) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 13893198023) (lf 9150666050922397696102) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161204) (lf 12349472816) (lf 206716307161204) (lf 206716307161204)) (lf 981886982677020730)))) (node (node (node (node (lf 1204363) (lf 128656551796842) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 8633895976193365557292) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353741) (lf 6493929528659879837704) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577716415) (lf 108864402407486) (lf 16577716415) (lf 16577716415))) (node (node (lf 7527046286980775231620) (lf 116561923440664) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1507506) (lf 1026932877441138742) (lf 1507506) (lf 1507506)) (node (lf 6510321755) (lf 90169349013516) (lf 6510321755) (lf 6510321755)) (lf 3309873)) (node (node (lf 100065692762246) (lf 1008908581582143546) (lf 100065692762246) (lf 100065692762246)) (node (lf 14161584323) (lf 8486511182484352008250) (lf 14161584323) (lf 14161584323)) (node (lf 129757741858980) (lf 90170020102166) (lf 129757741858980) (lf 129757741858980)) (lf 3482023)) (node (node (lf 15100813457) (lf 981879282806915112) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 8486511196778003169364) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 7453250307880231714852) (lf 1974385) (lf 1974385)) (lf 128653330571370))) (node (node (node (lf 4630814725) (lf 1053965467167572064) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 1053954474534322220) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586627) (lf 8191047997842755108872) (lf 6107586627) (lf 6107586627)) (lf 3178761)) (node (node (lf 1433759) (lf 1035953265466703896) (lf 1433759) (lf 1433759)) (node (lf 7010591510958326464662) (lf 1080963973643943990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034767) (lf 111060070252556) (lf 53332690034767) (lf 53332690034767)) (lf 3227973)) (node (node (lf 102814874558611) (lf 13691486294) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377182403) (lf 8634058121173113978952) (lf 125908377182403) (lf 125908377182403)) (node (lf 109412288176133265261609034) (lf 12349259798) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3219847)) (node (node (lf 55528357437477) (lf 981886979388424232) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713566560397) (lf 1035953265466703958) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007667) (lf 96768163708966) (lf 1007667) (lf 1007667)) (lf 136348502523944))) (node (node (node (lf 22541666230281) (lf 109961632350232) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040468655) (lf 8265123224305089069100) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 91268592222216) (lf 52232641372183) (lf 52232641372183)) (lf 3211543)) (node (node (lf 10805715085) (lf 125354795368488) (lf 10805715085) (lf 10805715085)) (node (lf 104466155454634) (lf 9150666024534118629430) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101321425) (lf 101165807435796) (lf 15101321425) (lf 15101321425)) (lf 3408215)) (node (node (lf 120957017759884) (lf 123155772080214) (lf 120957017759884) (lf 120957017759884)) (node (lf 56629748359235) (lf 131955086458966) (lf 56629748359235) (lf 56629748359235)) (node (lf 7315742765) (lf 7010528444612839030810) (lf 7315742765) (lf 7315742765)) (lf 13691314200)) (node (node (lf 88859811084653856798556166) (lf 1008922871206674472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465223) (lf 9150621008329054142554) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 12349423658) (lf 8121147447) (lf 8121147447)) (lf 1008906381149601846))) (node (node (node (lf 614411) (lf 837764092583575576) (lf 614411) (lf 614411)) (node (lf 16174686383) (lf 8855491092258906521644) (lf 16174686383) (lf 16174686383)) (node (lf 51133398212635) (lf 8781559980984648679432) (lf 51133398212635) (lf 51133398212635)) (lf 3211559)) (node (node (lf 12013723795) (lf 837769596718497846) (lf 12013723795) (lf 12013723795)) (node (lf 12819325087) (lf 8412670162993851039802) (lf 12819325087) (lf 12819325087)) (node (lf 15504023779) (lf 936859778536783892) (lf 15504023779) (lf 15504023779)) (lf 3457381)) (node (node (lf 12819095707) (lf 1117015863360159840) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 1117018065604640868) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929895) (lf 96767761055776) (lf 62129856929895) (lf 62129856929895)) (lf 100066028249142)) (node (node (lf 58827831877675) (lf 1035953265466703912) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 792724802137096230) (lf 16040714439) (lf 16040714439)) (node (lf 16712122552) (lf 111062486171696) (lf 16712122552) (lf 16712122552)) (lf 1053944576715079738))))) (node (node (node (node (node (lf 286739) (lf 1026930675263766600) (lf 286739) (lf 286739)) (node (lf 102815948431523) (lf 1117019159478976552) (lf 102815948431523) (lf 102815948431523)) (node (lf 62128917192777) (lf 675614712372822024) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007709) (lf 1071964475802632260) (lf 1007709) (lf 1007709))) (node (node (lf 1155085) (lf 1116987273641295896) (lf 1155085) (lf 1155085)) (node (lf 1080961229026328720) (lf 8412553067204515938358) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610379350219) (lf 9395404812) (lf 122610379350219) (lf 122610379350219)) (lf 3457321)) (node (node (lf 1243006692703223812) (lf 981884784794615862) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12752191664) (lf 981886979388653626) (lf 12752191664) (lf 12752191664)) (node (lf 15504007363) (lf 7010456384819777716246) (lf 15504007363) (lf 15504007363)) (lf 3424615)) (node (node (lf 1318945) (lf 1053968767111741542) (lf 1318945) (lf 1318945)) (node (lf 13490512069) (lf 1117024662674407536) (lf 13490512069) (lf 13490512069)) (node (lf 132507192090799) (lf 107762877497376) (lf 132507192090799) (lf 132507192090799)) (lf 13691486347))) (node (node (node (lf 1597603) (lf 981901276059746388) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 8043618180232095678508) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178546321) (lf 7674521149379438624776) (lf 132505178546321) (lf 132505178546321)) (node (lf 15973728446) (lf 114362363281476) (lf 15973728446) (lf 15973728446))) (node (node (lf 1187979) (lf 136353133035544) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 8043735279319965663286) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853197) (lf 93467883945996) (lf 14832853197) (lf 14832853197)) (lf 3522871)) (node (node (lf 18143619768329) (lf 1116994972639232058) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235375299) (lf 8634103149472806371386) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365639) (lf 828755799991205910) (lf 61029808365639) (lf 61029808365639)) (lf 3506547)) (node (node (lf 11208532131) (lf 112162400288808) (lf 11208532131) (lf 11208532131)) (node (lf 129206509461699) (lf 8855464092651374805076) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192107185) (lf 909828290805055524) (lf 132507192107185) (lf 132507192107185)) (lf 102263909990440))) (node (node (node (lf 13221601413) (lf 1117018061242564708) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693858444) (lf 8265096202707324796972) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569923) (lf 828750301493461000) (lf 14698569923) (lf 14698569923)) (lf 3195149)) (node (node (lf 1140957193) (lf 1117021358502264856) (lf 1140957193) (lf 1140957193)) (node (lf 2039993) (lf 9150566945342316298294) (lf 2039993) (lf 2039993)) (node (lf 15101321423) (lf 882787994900283412) (lf 15101321423) (lf 15101321423)) (lf 3244363)) (node (node (lf 6862900449933387776138) (lf 128656551936106) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907571875973) (lf 1008922878454530132) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307900137643) (lf 108861718052886) (lf 130307900137643) (lf 130307900137643)) (lf 3473789)) (node (node (lf 11611185285) (lf 116561923440680) (lf 11611185285) (lf 11611185285)) (node (lf 130306155323533) (lf 1117019159478976598) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 104464745218086) (lf 2023603) (lf 2023603)) (lf 112161729118215))) (node (node (node (lf 79791760605864921497911300) (lf 123155772080152) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 9150566939844758159404) (lf 16040452263) (lf 16040452263)) (node (lf 15101239497) (lf 909828288926007304) (lf 15101239497) (lf 15101239497)) (lf 3195163)) (node (node (lf 14026940553) (lf 900814493943660588) (lf 14026940553) (lf 14026940553)) (node (lf 1564735) (lf 112162668986426) (lf 1564735) (lf 1564735)) (node (lf 123709890896033) (lf 909818389160312852) (lf 123709890896033) (lf 123709890896033)) (lf 3440987)) (node (node (lf 2080595991) (lf 136349911810134) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 1053962173263200346) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726117) (lf 8191210137324945391642) (lf 15906726117) (lf 15906726117)) (lf 123154362794008)) (node (node (lf 1035927981531652230) (lf 1117009263874179112) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989319) (lf 9150639026026098540640) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 7674755355251759988778) (lf 16712130791) (lf 16712130791)) (lf 1053942377691824182)))) (node (node (node (node (lf 1204357) (lf 1117002667811340360) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 6863008545114027376684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085573325) (lf 891787497707831304) (lf 123709085573325) (lf 123709085573325)) (node (lf 892989) (lf 936859785516154954) (lf 892989) (lf 892989))) (node (node (lf 1206988890464952330) (lf 112162668757016) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 1532083) (lf 900819986804178998) (lf 1532083) (lf 1532083)) (node (lf 122610245066907) (lf 6051225687487578062860) (lf 122610245066907) (lf 122610245066907)) (lf 3244331)) (node (node (lf 30238247673875) (lf 1080963976596946998) (lf 30238247673875) (lf 30238247673875)) (node (lf 1597507) (lf 1116994970223034426) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 828750302432985110) (lf 1876069) (lf 1876069)) (lf 3441003)) (node (node (lf 1297089471455625232) (lf 1117021360918298730) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14027399365) (lf 1117009263874195540) (lf 14027399365) (lf 14027399365)) (node (lf 16175194287) (lf 114359947362336) (lf 16175194287) (lf 16175194287)) (lf 10470121558))) (node (node (node (lf 1409359877) (lf 119855827861590) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577771) (lf 9150422824656682041388) (lf 130304007577771) (lf 130304007577771)) (node (lf 8855446076609906966672) (lf 6125012661583527231496) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3219847) (lf 111063962566726) (lf 3219847) (lf 3219847))) (node (node (lf 1695889) (lf 1117009263874179096) (lf 1695889) (lf 1695889)) (node (lf 11437512780695877238806) (lf 8634031089679745056822) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101304989) (lf 96766418878476) (lf 15101304989) (lf 15101304989)) (lf 3522875)) (node (node (lf 10404224882845061103626) (lf 1008916278163537992) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 55531042054213) (lf 9150620990736868098106) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846502) (lf 7453277321781414592534) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408249)) (node (node (lf 11476983971) (lf 1026920777309929512) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478226456714) (lf 9150639019429028773972) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507124990128) (lf 122056797306916) (lf 132507124990128) (lf 132507124990128)) (lf 9060401192))) (node (node (node (lf 188423) (lf 1117021358502264839) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 9150539918246993887276) (lf 3154468903) (lf 3154468903)) (node (lf 51132995625029) (lf 6272631650169745866760) (lf 51132995625029) (lf 51132995625029)) (lf 3162383)) (node (node (lf 2214731785) (lf 102265050841128) (lf 2214731785) (lf 2214731785)) (node (lf 94905178124558541550665770) (lf 8855464076158700388406) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843297) (lf 999881586956746772) (lf 1843297) (lf 1843297)) (lf 3342673)) (node (node (lf 8043618172539877081226) (lf 981901277469032532) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 7822338331541218279556) (lf 1080980472492589140) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1071986469458690218) (lf 6272631660065350516762) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 9059893259)) (node (node (lf 1368103) (lf 125358016593960) (lf 1368103) (lf 1368103)) (node (lf 8117504253868195217548) (lf 8634085152666482901082) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 135255098540210) (lf 122056931524646) (lf 135255098540210) (lf 135255098540210)) (lf 1116987274916986924))) (node (node (node (lf 900799099506311300) (lf 136349911810072) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62125695672361) (lf 8486529189186280128556) (lf 62125695672361) (lf 62125695672361)) (node (lf 16644833492) (lf 104462731952136) (lf 16644833492) (lf 16644833492)) (lf 3178785)) (node (node (lf 7674638256168252833928) (lf 981879287236476972) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11732412989545260630046) (lf 1035940076964331578) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040483) (lf 11811553300) (lf 6913040483) (lf 6913040483)) (lf 3408225)) (node (node (lf 6375596055) (lf 1053962170041974874) (lf 6375596055) (lf 6375596055)) (node (lf 927851487757353094) (lf 1035951073288568928) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16175177933) (lf 6125057710773940551712) (lf 16175177933) (lf 16175177933)) (lf 131950455947288)) (node (node (lf 26940786663433) (lf 136347495612456) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448519) (lf 9150639028225121796196) (lf 14027448519) (lf 14027448519)) (node (lf 16577781943) (lf 114360618450986) (lf 16577781943) (lf 16577781943)) (lf 1116992772475125814)))) (node (node (node (node (lf 1204359) (lf 123158993625184) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 8043600165833586163756) (lf 1417261) (lf 1417261)) (node (lf 132506252353743) (lf 9126969352) (lf 132506252353743) (lf 132506252353743)) (node (lf 1933532) (lf 15973417070) (lf 1933532) (lf 1933532))) (node (node (lf 6346382602072256233604) (lf 1053944574500093976) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824083) (lf 112162400550966) (lf 12550824083) (lf 12550824083)) (node (lf 999920078253801626) (lf 7453205258689818394636) (lf 999920078253801626) (lf 999920078253801626)) (lf 3457325)) (node (node (lf 84023517438318590189256710) (lf 954865386053599290) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033746499) (lf 8855419042361449857082) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 87970996813846) (lf 125909316706469) (lf 125909316706469)) (lf 3408241)) (node (node (lf 10805813393) (lf 112161729118248) (lf 10805813393) (lf 10805813393)) (node (lf 936859236700815496) (lf 8634058127770183745620) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911055) (lf 91270471270436) (lf 16040911055) (lf 16040911055)) (lf 125354795655268))) (node (node (node (lf 4630618117) (lf 1117012563684425818) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 1008918478260535340) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 7305604282303086018568) (lf 6107603027) (lf 6107603027)) (node (lf 3482023) (lf 8191291228506517274698) (lf 3482023) (lf 3482023))) (node (node (lf 1302663) (lf 1026943867054456856) (lf 1302663) (lf 1302663)) (node (lf 101717107859607) (lf 1026920777310191670) (lf 101717107859607) (lf 101717107859607)) (node (lf 8265136760400524181660) (lf 7453367388276404027404) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3350935)) (node (node (lf 87421711769747) (lf 1080973872201597000) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111478853827) (lf 1026932878649098312) (lf 117111478853827) (lf 117111478853827)) (node (lf 9076870067985174806694) (lf 909828289865531414) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506553)) (node (node (lf 15235113123) (lf 112162668757032) (lf 15235113123) (lf 15235113123)) (node (lf 130306155323595) (lf 1080983764853276758) (lf 130306155323595) (lf 130306155323595)) (node (lf 1007735) (lf 828759099599880230) (lf 1007735) (lf 1007735)) (lf 126453166161960))) (node (node (node (lf 1237127) (lf 10469310488) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 1053936877918928940) (lf 11879702699) (lf 11879702699)) (node (lf 14832804037) (lf 6272640657369000624136) (lf 14832804037) (lf 14832804037)) (lf 3195157)) (node (node (lf 5436088337) (lf 10469687336) (lf 5436088337) (lf 5436088337)) (node (lf 105015911276699) (lf 9150620988537844842550) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401323032608) (lf 936833390257324052) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3473749)) (node (node (lf 120957017759898) (lf 1080980469271363668) (lf 120957017759898) (lf 120957017759898)) (node (lf 1630279) (lf 125358016594006) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 7453232287984164061210) (lf 1941613) (lf 1941613)) (lf 9060024344)) (node (node (lf 56628540153895) (lf 136353133035560) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707854109071898083468) (lf 8855464095949909688410) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023543) (lf 96768432144426) (lf 2023543) (lf 2023543)) (lf 112162400985142))) (node (node (node (lf 106507) (lf 125351036780568) (lf 106507) (lf 106507)) (node (lf 11216124826914795094032) (lf 8634112148975479734316) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1794139) (lf 7674755336560062316552) (lf 1794139) (lf 1794139)) (lf 3293473)) (node (node (lf 1812127763) (lf 1053936881274535980) (lf 1812127763) (lf 1812127763)) (node (lf 1564847) (lf 954865381355978810) (lf 1564847) (lf 1564847)) (node (lf 7181492323) (lf 909835981346619412) (lf 7181492323) (lf 7181492323)) (lf 3375461)) (node (node (lf 12819112095) (lf 1035951070067343456) (lf 12819112095) (lf 12819112095)) (node (lf 1035941177349128326) (lf 1035953272311824484) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906480301) (lf 7453232291282698944544) (lf 15906480301) (lf 15906480301)) (lf 94568470077484)) (node (node (lf 1333091880732491784) (lf 1053962166686400552) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14966972619) (lf 9150666053121420951658) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161204) (lf 7453340386469849055280) (lf 206716307161204) (lf 206716307161204)) (lf 1008908580172857402)))) (node (node (node (node (lf 1335435) (lf 131955086458891) (lf 1335435) (lf 1335435)) (node (lf 33538124898341) (lf 8855256905078282829868) (lf 33538124898341) (lf 33538124898341)) (node (lf 123709085556881) (lf 828744803935240200) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040845503) (lf 7674755366246876266558) (lf 16040845503) (lf 16040845503))) (node (node (lf 139275) (lf 123158993305624) (lf 139275) (lf 139275)) (node (lf 1458340) (lf 1035940076695896118) (lf 1458340) (lf 1458340)) (node (lf 6241869909) (lf 7010510422517748121612) (lf 6241869909) (lf 6241869909)) (lf 3359031)) (node (node (lf 100066162565254) (lf 1026922980091658298) (lf 100066162565254) (lf 100066162565254)) (node (lf 15235326147) (lf 8634085135074296856634) (lf 15235326147) (lf 15235326147)) (node (lf 125909249589412) (lf 6494001593950499291158) (lf 125909249589412) (lf 125909249589412)) (lf 3359091)) (node (node (lf 1008894837821505680) (lf 1035922479140667432) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 113813212455107) (lf 8634085149367948017748) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856716849) (lf 93469494558756) (lf 62129856716849) (lf 62129856716849)) (lf 131951865454704))) (node (node (node (lf 9463472261) (lf 1080987064931844192) (lf 9463472261) (lf 9463472261)) (node (lf 792728653582860428) (lf 1080976072298594348) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586579) (lf 84671522357256) (lf 6107586579) (lf 6107586579)) (lf 3211529)) (node (node (lf 1695903) (lf 1080989262411497496) (lf 1695903) (lf 1695903)) (node (lf 9076626847213796245654) (lf 1116992771199778870) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913153249393756454942) (lf 114358605185036) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162439)) (node (node (lf 120407060603027) (lf 119860458913882) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747322053) (lf 8855419050058031251528) (lf 117111747322053) (lf 117111747322053)) (node (lf 109412288176133265261609002) (lf 7453340372176197894166) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375485)) (node (node (lf 55528088969221) (lf 1008908577555300392) (lf 55528088969221) (lf 55528088969221)) (node (lf 130305886871693) (lf 1053967664244621398) (lf 130305886871693) (lf 130305886871693)) (node (lf 811059) (lf 909828290939273254) (lf 811059) (lf 811059)) (lf 136348770959400))) (node (node (node (lf 40134926016521) (lf 13691486232) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745452199) (lf 8412697176895033917484) (lf 11745452199) (lf 11745452199)) (node (lf 65427317907479) (lf 6494019600652427411464) (lf 65427317907479) (lf 65427317907479)) (lf 3227927)) (node (node (lf 11879456909) (lf 128653330300968) (lf 11879456909) (lf 11879456909)) (node (lf 104466155454618) (lf 918844287629197370) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101321377) (lf 909815090625380372) (lf 15101321377) (lf 15101321377)) (lf 3424599)) (node (node (lf 2214846491) (lf 125354795368534) (lf 2214846491) (lf 2214846491)) (node (lf 47834058006599) (lf 136353133035606) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584194661) (lf 7453250302382673575962) (lf 7584194661) (lf 7584194661)) (lf 116557292929048)) (node (node (lf 88859811120685952419553286) (lf 1026937269984591912) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6376005711) (lf 9150639022727563657306) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 7453340383171314171946) (lf 7986798679) (lf 7986798679)) (lf 1026920779659116598))) (node (node (node (lf 1155211) (lf 112161729118232) (lf 1155211) (lf 1155211)) (node (lf 11879686289) (lf 9150638997438796218412) (lf 11879686289) (lf 11879686289)) (node (lf 52232909840411) (lf 114358336749576) (lf 52232909840411) (lf 52232909840411)) (lf 3227943)) (node (node (lf 12013756563) (lf 900819991501799478) (lf 12013756563) (lf 12013756563)) (node (lf 12819308721) (lf 8486457139288823463994) (lf 12819308721) (lf 12819308721)) (node (lf 15772459235) (lf 13556596756) (lf 15772459235) (lf 15772459235)) (lf 3506533)) (node (node (lf 14966579355) (lf 1035953269090599012) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 1080990368097239142) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503516619794991923246) (lf 909828290536620064) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 102265051504698)) (node (node (lf 90068884478223274941366282) (lf 1053967664244621352) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 11141079078) (lf 16040845519) (lf 16040845519)) (node (lf 1007723) (lf 114361021104176) (lf 1007723) (lf 1007723)) (lf 1080966174479351866))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1035937874518523976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167038635) (lf 1080992560946429992) (lf 129205167038635) (lf 129205167038635)) (node (lf 12396644407632502259728) (lf 693629111150739464) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007677) (lf 909835988728627270) (lf 1007677) (lf 1007677))) (node (node (lf 9887652990688889487364) (lf 112162400288792) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 8633913996089433210934) (lf 1466419) (lf 1466419)) (node (lf 122610379350171) (lf 6493929530858903093260) (lf 122610379350171) (lf 122610379350171)) (lf 3522857)) (node (node (lf 10182981044251920580612) (lf 1008906382558887990) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12752191648) (lf 1026922976333447226) (lf 12752191648) (lf 12752191648)) (node (lf 15504007331) (lf 7453178242589612261398) (lf 15504007331) (lf 15504007331)) (lf 3457383)) (node (node (lf 1297054836638023696) (lf 1080990364876013670) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 110514274869385) (lf 1008922871206690900) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194343) (lf 108862389141536) (lf 16175194343) (lf 16175194343)) (lf 116558702633044))) (node (node (node (lf 7158066364012550996100) (lf 981901276328181844) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 8264979109117012951084) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353681) (lf 8191029983444245594120) (lf 132506252353681) (lf 132506252353681)) (node (lf 3162371) (lf 122058944790596) (lf 3162371) (lf 3162371))) (node (node (lf 1187975) (lf 1008922871206674456) (lf 1187975) (lf 1187975)) (node (lf 11437260579116744491030) (lf 8265096208204882935862) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14832853149) (lf 828759097855049740) (lf 14832853149) (lf 14832853149)) (lf 3359035)) (node (node (lf 18143619751945) (lf 112163609083976) (lf 18143619751945) (lf 18143619751945)) (node (lf 8338874188302428700867) (lf 9150611983537613340730) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219142) (lf 7453250300183650320406) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539315)) (node (node (lf 11476967587) (lf 954863182198259752) (lf 11476967587) (lf 11476967587)) (node (lf 129207314768067) (lf 9150611997831264501844) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507191877809) (lf 12349374500) (lf 132507191877809) (lf 132507191877809)) (lf 109960223064104))) (node (node (node (lf 13221798021) (lf 1053968765970890854) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 8412670155297269645356) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 7453205256490795139080) (lf 14698569875) (lf 14698569875)) (lf 3244301)) (node (node (lf 2214731789) (lf 1117024657037197336) (lf 2214731789) (lf 2214731789)) (node (lf 34638710399019) (lf 8412724203990356328502) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101321375) (lf 891795194289242132) (lf 15101321375) (lf 15101321375)) (lf 3178833)) (node (node (lf 8043492070650799079562) (lf 131955086819440) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377247941) (lf 1026937276964044884) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407411962027) (lf 111060741341206) (lf 131407411962027) (lf 131407411962027)) (lf 3506557)) (node (node (lf 15369347237) (lf 13690912808) (lf 15369347237) (lf 15369347237)) (node (lf 121509793800333) (lf 1117021358502264918) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 108862791794726) (lf 1859795) (lf 1859795)) (lf 112161729118219))) (node (node (node (lf 79791760605869319544422404) (lf 125354795368472) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040583343) (lf 8486511174787770613804) (lf 16040583343) (lf 16040583343)) (node (lf 16711950549) (lf 12349145096) (lf 16711950549) (lf 16711950549)) (lf 3244315)) (node (node (lf 11879587985) (lf 112161730035756) (lf 11879587985) (lf 11879587985)) (node (lf 11732412989545260630046) (lf 981896881435787322) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101206689) (lf 11140382740) (lf 15101206689) (lf 15101206689)) (lf 3490139)) (node (node (lf 4228112411) (lf 1008926173768187994) (lf 4228112411) (lf 4228112411)) (node (lf 113812943986883) (lf 1080983771027472474) (lf 113812943986883) (lf 113812943986883)) (node (lf 15906726093) (lf 108861986488346) (lf 15906726093) (lf 15906726093)) (lf 123154631229464)) (node (node (lf 8486322024707295297670) (lf 119852807929896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 8855473108646722584676) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 8191264189316566958122) (lf 16712130743) (lf 16712130743)) (lf 1080963975187660854)))) (node (node (node (node (lf 1335429) (lf 1117002668079775816) (lf 1335429) (lf 1335429)) (node (lf 8633913991695816810634) (lf 918834391084875820) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 132505178595533) (lf 909801896485748744) (lf 132505178595533) (lf 132505178595533)) (node (lf 761917) (lf 999910180299456586) (lf 761917) (lf 761917))) (node (node (lf 95118293082253) (lf 1008908577555300376) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466531) (lf 8043681236124437119030) (lf 1466531) (lf 1466531)) (node (lf 122610245001371) (lf 6493947545257412608012) (lf 122610245001371) (lf 122610245001371)) (lf 3260715)) (node (node (lf 30238650343447) (lf 1116992773615976502) (lf 30238650343447) (lf 30238650343447)) (node (lf 4765294659) (lf 8265123232001670463546) (lf 4765294659) (lf 4765294659)) (node (lf 13134604257418382426180) (lf 7231844335302459260950) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3457387)) (node (node (lf 10805829789) (lf 1117024659453182064) (lf 10805829789) (lf 10805829789)) (node (lf 114912455598217) (lf 8265123246295321624660) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943847) (lf 6272640672762163413028) (lf 16040943847) (lf 16040943847)) (lf 119857237516378))) (node (node (node (lf 4630585349) (lf 123154362794070) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 954875282731991084) (lf 95119232770189) (lf 95119232770189)) (node (lf 8855446076609906933904) (lf 6272586614173472079880) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3227907) (lf 114362497499206) (lf 3227907) (lf 3227907))) (node (node (lf 1302667) (lf 125351037157400) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503480342) (lf 9150539923744552026166) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832804045) (lf 909828289194442764) (lf 14832804045) (lf 14832804045)) (lf 3211583)) (node (node (lf 10404368998033136959498) (lf 1026930676673052744) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55531042021381) (lf 8855491099955487916090) (lf 55531042021381) (lf 55531042021381)) (node (lf 1071983720075411622) (lf 8191147084731138834454) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424633)) (node (node (lf 12013854883) (lf 1053942375476805672) (lf 12013854883) (lf 12013854883)) (node (lf 8634058124478159274122) (lf 1026940568519524438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1085498367919390896) (lf 6494019617145101828134) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 119855827861544))) (node (node (node (lf 319495) (lf 1117021358502264843) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 981879282807259180) (lf 4228243499) (lf 4228243499)) (node (lf 12544308438262509879364) (lf 6493992579054663139336) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3211535)) (node (node (lf 3288473609) (lf 109961632350248) (lf 3288473609) (lf 3288473609)) (node (lf 94905178124558541550665754) (lf 9150611981338590085174) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332689952801) (lf 10066509844) (lf 53332689952801) (lf 53332689952801)) (lf 3375445)) (node (node (lf 88521223397517) (lf 1008922875233304660) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412634141899923931268) (lf 1117009269511618644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071986469458493610) (lf 6493992588950267789338) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 123154362793995)) (node (node (lf 25841275035683) (lf 126457528238120) (lf 25841275035683) (lf 25841275035683)) (node (lf 8707800064226900869260) (lf 9150593986731289870426) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 991349) (lf 130853024677926) (lf 991349) (lf 991349)) (lf 837769595577647158))) (node (node (node (lf 900799099506311300) (lf 102258474024984) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62125695639569) (lf 8634103141776224976940) (lf 62125695639569) (lf 62125695639569)) (node (lf 16644735176) (lf 107761266884616) (lf 16644735176) (lf 16644735176)) (lf 3211553)) (node (node (lf 1204243) (lf 1008900885000749100) (lf 1204243) (lf 1204243)) (node (lf 12819325087) (lf 1053954475473846330) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 111063023042580) (lf 7181475939) (lf 7181475939)) (lf 3440993)) (node (node (lf 6375858207) (lf 1080983767806247002) (lf 6375858207) (lf 6375858207)) (node (lf 8486430125394151096454) (lf 1053965471798083680) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177901) (lf 6493992592248802672672) (lf 16175177901) (lf 16175177901)) (lf 136348502523928)) (node (node (lf 26940786647049) (lf 1008926169741606952) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966989007) (lf 9150666049822886068324) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 855785096081817648) (lf 2039929) (lf 2039929)) (lf 112162669420602)))) (node (node (node (node (lf 1335431) (lf 125358016880740) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 8264961094718503436332) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556937) (lf 5682272789415183171592) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577847519) (lf 7453367415764194721854) (lf 16577847519) (lf 16577847519))) (node (node (lf 7526974222789667537028) (lf 1080966172666970136) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416606373) (lf 981896881167351862) (lf 12416606373) (lf 12416606373)) (node (lf 990912328639266970) (lf 7010501415318493364236) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522861)) (node (node (lf 819742003734659206) (lf 102265051070522) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13356277955) (lf 9150566947541339553850) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 6272631657866327261206) (lf 130307497435301) (lf 130307497435301)) (lf 3441009)) (node (node (lf 123705863938193) (lf 954857684640038952) (lf 123705863938193) (lf 123705863938193)) (node (lf 1663051) (lf 9150566961834990714964) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 6494019616045590200356) (lf 16040911023) (lf 16040911023)) (lf 125354795688036))) (node (node (node (lf 2483200005) (lf 1026943869403299936) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577765) (lf 1026932876770050092) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 7453178234893030866952) (lf 6107619411) (lf 6107619411)) (node (lf 3514795) (lf 122059750096976) (lf 3514795) (lf 3514795))) (node (node (lf 1433735) (lf 1053965465221333016) (lf 1433735) (lf 1433735)) (node (lf 105015642841255) (lf 1035927976699150390) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 108861046964236) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 102815008792731) (lf 1117002669220626504) (lf 102815008792731) (lf 102815008792731)) (node (lf 125907571876035) (lf 1080976074177642568) (lf 125907571876035) (lf 125907571876035)) (node (lf 1925227) (lf 936849887629803542) (lf 1925227) (lf 1925227)) (lf 3539321)) (node (node (lf 1351717) (lf 954865381221548072) (lf 1351717) (lf 1351717)) (node (lf 121509793849541) (lf 1117012562409111638) (lf 121509793849541) (lf 121509793849541)) (node (lf 974899) (lf 7305703377987562766374) (lf 974899) (lf 974899)) (lf 128652189450280))) (node (node (node (lf 1368199) (lf 94568469331992) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 1080958476085805100) (lf 11879702695) (lf 11879702695)) (node (lf 120960574963908) (lf 7305658325498614562824) (lf 120960574963908) (lf 120960574963908)) (lf 3227925)) (node (node (lf 5436219409) (lf 119857237147688) (lf 5436219409) (lf 5436219409)) (node (lf 105015911211163) (lf 8855491097756464660534) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321437) (lf 999883785980035092) (lf 15101321437) (lf 15101321437)) (lf 3490133)) (node (node (lf 990879889489084556) (lf 1117009266290393172) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 43435608825923) (lf 126457528238166) (lf 43435608825923) (lf 43435608825923)) (node (lf 7584194667) (lf 6494019610548032061466) (lf 7584194667) (lf 7584194667)) (lf 100064618266648)) (node (node (lf 30239724199971) (lf 116554004594728) (lf 30239724199971) (lf 30239724199971)) (node (lf 1695823) (lf 9150612001129799385178) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 909828291207708714) (lf 8121147495) (lf 8121147495)) (lf 954863185621057590))) (node (node (node (lf 221195) (lf 128649974317080) (lf 221195) (lf 221195)) (node (lf 11879702701) (lf 8855473077860397006892) (lf 11879702701) (lf 11879702701)) (node (lf 52233044189259) (lf 8191264170624869285896) (lf 52233044189259) (lf 52233044189259)) (lf 3227941)) (node (node (lf 5570224147) (lf 1080958479038808108) (lf 5570224147) (lf 5570224147)) (node (lf 1564831) (lf 8043735281518988918842) (lf 1564831) (lf 1564831)) (node (lf 6913024067) (lf 999907975236206612) (lf 6913024067) (lf 6913024067)) (lf 3391845)) (node (node (lf 14966595743) (lf 1053965468576858208) (lf 14966595743) (lf 14966595743)) (node (lf 1646665) (lf 1053967670821339236) (lf 1646665) (lf 1646665)) (node (lf 8855504637150434525356) (lf 91270202834976) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 94568470110252)) (node (node (lf 1400875) (lf 1117012562409111592) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 101165137092630) (lf 16040714443) (lf 16040714443)) (node (lf 25233924212) (lf 104465416306736) (lf 25233924212) (lf 25233924212)) (lf 1008908580441292858)))) (node (node (node (node (lf 1597579) (lf 136353133191288) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 9150404810258172526636) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178579089) (lf 7010438362724686807048) (lf 132505178579089) (lf 132505178579089)) (node (lf 16510730462) (lf 8191264200311683235902) (lf 16510730462) (lf 16510730462))) (node (node (lf 253969) (lf 125358016593944) (lf 253969) (lf 253969)) (node (lf 1507492) (lf 1053954475205410870) (lf 1507492) (lf 1507492)) (node (lf 6510321749) (lf 7453232280287582666764) (lf 6510321749) (lf 6510321749)) (lf 3408183)) (node (node (lf 819742003734659206) (lf 1035930179346415674) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13624729795) (lf 8855446063959214129210) (lf 13624729795) (lf 13624729795)) (node (lf 1062975421309026468) (lf 7453232285785140805654) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3391859)) (node (node (lf 2617548835) (lf 1053936877918584872) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 9150593983432754987092) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657386792662171728) (lf 7010555471708161441828) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 136349911933048))) (node (node (node (lf 11074084997) (lf 1117015861950873696) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693907620) (lf 1117004869317623852) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698586323) (lf 6051252706886319079432) (lf 14698586323) (lf 14698586323)) (lf 3227913)) (node (node (lf 1695919) (lf 1117018059967332376) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651826838) (lf 8265123229802647207990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913153249393488019486) (lf 765694402843820052) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3490121)) (node (node (lf 120409073885339) (lf 123158993797216) (lf 120409073885339) (lf 120409073885339)) (node (lf 125907840344261) (lf 9150566955237920948296) (lf 125907840344261) (lf 125907840344261)) (node (lf 109412288167125515646877738) (lf 8191210135125922136086) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3391869)) (node (node (lf 10773096719422698307588) (lf 1053944574500093992) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 121510062301381) (lf 1080989262411497558) (lf 121510062301381) (lf 121510062301381)) (node (lf 111830139851395718072385586) (lf 936849888703545382) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 819749699241558060))) (node (node (node (lf 40134926082057) (lf 116558702215192) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226795) (lf 8486484153190006341676) (lf 12819226795) (lf 12819226795)) (node (lf 65426780905495) (lf 7453250292487068925960) (lf 65426780905495) (lf 65426780905495)) (lf 3277079)) (node (node (lf 14026940557) (lf 131951865233448) (lf 14026940557) (lf 14026940557)) (node (lf 104466155389082) (lf 8043681238323460374586) (lf 104466155389082) (lf 104466155389082)) (node (lf 123710025113761) (lf 999887084514967572) (lf 123710025113761) (lf 123710025113761)) (lf 3490135)) (node (node (lf 2214846487) (lf 126454307012694) (lf 2214846487) (lf 2214846487)) (node (lf 56630151028807) (lf 1008926176989413466) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584194605) (lf 7453277323980437848090) (lf 7584194605) (lf 7584194605)) (lf 116557561364504)) (node (node (lf 819750800901554310) (lf 1035944469373550632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449747535) (lf 9150666044325327929434) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 7453367404769078444074) (lf 7986798647) (lf 7986798647)) (lf 1026920779927552054))) (node (node (node (lf 1269899) (lf 1008900880973791256) (lf 1269899) (lf 1269899)) (node (lf 16174686381) (lf 9150666019036560490540) (lf 16174686381) (lf 16174686381)) (node (lf 104576584825608357357961290) (lf 122054918258696) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3260711)) (node (node (lf 14161240211) (lf 112162401124406) (lf 14161240211) (lf 14161240211)) (node (lf 12819308705) (lf 8634031091878768312378) (lf 12819308705) (lf 12819308705)) (node (lf 15369789635) (lf 13959299092) (lf 15369789635) (lf 15369789635)) (lf 3539301)) (node (node (lf 12819095703) (lf 1053967667600113764) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 1117019165116268646) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192090855) (lf 936849888300892192) (lf 132507192090855) (lf 132507192090855)) (lf 109961632866376)) (node (node (lf 90068884532267570048622602) (lf 1080989262411497512) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712209) (lf 101166479269930) (lf 1712209) (lf 1712209)) (node (lf 1007707) (lf 909831590682116158) (lf 1007707) (lf 1007707)) (lf 1116994971498381370))))))
set_option maxRecDepth 524288 in
private def p20997 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x324783406b80d6357c6dc8dd31a5a01dc0b382cb04a2068c1528f1280d7092c034836d009e0dd46ae8d27194601dc15280c90116366c01f8f011af201dc029806b00e203941c8838b1bca377c6f0803507b63b5a045c0c9009e067c0f4822500660764045868086eb092c03c81a306ea341c64581670596032410d820109bf1a4437586490cd6021c000812c86eb068c03c824b02d60a941ba8c91043607f4786868a86c70d8c1004375854a05ac0d1807904960b2c789436d849636c46aa8d1f193e01e40b382cb01ea086c0ff83638d221bac335812c8257137c7364069807a0364733402f8cc2370c6fa8d631bba31ac69e86670cc633c407a80cf034601dc0f68249009e00b476f863b0e72189c33c812b000e076c1eb830d06c6386402c804f005e0dd431d85230e723b42017c06100d200bc1bb836d1c2d198e3318667824633c2331c0f502ca033c03b8cf11dbe18ec39c8663025d04ce03b81328cc319846dc8db118b2355468f80790596059c07a8667025919a635782e88ccf03d416580790496199c33487290e26195c34782010006339409181048d671acc17646618cc20a946a3466184a23c3c61b8d5f1a0e033c0f6816b0cc23c560918cd29e1f094403b81671e2a059c1288dd31a4e3c3c62f4f1989c6185278bc05906e93c5616581a31e270804788c68b0e761abc1764f0f819e07b4330812319d104ce0998eef04013c3639d86af05d53c2e2c086249ddf3bbc334408b8dd6192404546b38dd61aca6f8cdf103da3192740c03f1d013c2639c86629e0f00cc0434f0581e204840894f03807a39a2780c03f1cd13bce0278ef29d5303ac1f780c0822f045c0068ea88d33093434c46c38e761b0a1d6c08307590a0614080c0875f020c1d74eff854a198277ec201000a04b2769c02b01153b0e76980868c9b1934051471f8e821c7c2df436d862e0db2330c04b0cbe1bac34081d9000a000c761465f80961904330865e8d631c4c3584ef381ea059403c82cb054a04b4779865d0ccd3b1600380a31d8a18aa77dc6eb0d213be602a818102311aee39486ba9da73b4c0514ef78c9e028a77ac65502093b8677081869d9b06947664ef381ea044a778c49b086e12e42404eaf80ae3aba354c7410d513bbe389868e9ddb1a4437586489dbb01f406e82351db93bae0db829c9dd3095c0ef45f38be61c46308872d0e821cfa342c71b0d0915f6388857c8c5b18b40c545f58b9e10d424e85f48c6f18dc36b4eaf84ae3aba371c7410dc51cbe398872e8da31d043684ee783320c2232ac6550e7618f2772c05502fe0acc08b46898e721a22771c0d900d519f6394867c9dc319c431fc7290c7d3b7e02781ed1dbd1a9e3a586a69dbf00b403046458e76191272bc5bf0c22395c38e412b8c9a1a24051812b04013aee2df8ebb0de93b7602180949db71cec3454ed983320c2a34dc04f0d353b5e0ae8ed581460224769c64d0e72190a328c65101453b4633c869b8346076a32fc0610002044a329c65301451976394865c8ca7194c32f81128c6718cc34d46598e721962314c04d0c513b3e0308eb381463acc31d4ecd84c6015c15881de9d971c4c3344ec98e7219e2763c73b0cc93b1639d864e8c630f5c0c3862d81463acc336414980fe0522314c0f50146193432786510c5218b4318866d0cca19740c4812f09720452761c11300c2196439c863a9d83041475fc66f1d7b1cec32a4ebb8e961c7275ac0811d693ae631986809d6f00f4035470b8e821c2a75ac25f041d053603f814c8d33068c0ec414d81f20532138c27101461a64759c7390c993ac602b82631d5f06940ef4ead80a601c238cc5a10c6b18d438c4eab808201b2754c0e100d53a9e03f814c8d4b161c31046398c721a920d8c1af03621732747c4b31d1d17d622886d70bea18de31b87349d4b175c2f84ea38bba0d842304ea185160a6a74fc1a9004d1a763a5869c9d3b129430a4e9b82220aaa390c7210b7d107e20f85ae8da71cc43694e998bc6188274bc0fd0b993a56074830a8dc31d2c37046d98e961b62749c2dd05be0a4c106427b850609ec060450b8042008c2854e91836a09841064e8f832a02440ab4e8d8bc204442314e8b84be082a21ec435087a0cc619880070d721ce431346ef8e5e1cc43774e898ba610cc2274e8785ba0b8404081a704be0832742c3f91cd53a0e17882dc9d03014c071806a9cc70c7c7314e7f87f206042654e7d815a02f40ce4e7b80b20db232fc7130cbd39e605980b9004d39de2e885131ceb184437c87310e8506a60d481ab0b9939ce02c83f306d939c61fe80c09cdf12ac1e84e6d87de39ae0bb84ca9cd30384733c05300d51ba639c86e89ccb15d430a46c780a6038c03746bd880e1af439c86c69cc7020c1f983a89cc3139430a44d982ee067426c8614871f020c18c8e6080db014c072838f00d939861d883eb0751397e0e481c3004d39762ba8e5b8966185272cc47f0c221b8472bc74b0e7939560d6820a9ca7173c2f985111ca31cb437bc7410ded1a5611386110d2a1c6c3a24e4f8aea393625586149c97126c2404e498822108c0604e478b9e17642fa4e4581fe051a721c5c70b8614c4295826503bd17de2e785f69c83173c71fc5db0be938f62208443004d079e0d6825d03cd38ee24d85ff097210dc23f4e3983aa07c22f8c5cf0be1) (ReplayFast.packedGroup 6 0xa6a0dfc5711cb500de01b81be8ccb1b7c3484641856610060bf811c86c7133423943578ce6061a18ec0870c8e195c082431b81be0f0c04c42ed88020622019c03303420bae0438eed03f90b9e159811c81d303a40ce4173863a0c6c2e64117808608ec1e4809881173bd403040658d1a19dc0df402f805e0a8433582eb1bd201943358249022e00bc15081a301161a3c35882e702e6358a173c66b005e0a840d18249022e022c34786b105ce3884064821b06c50b9e1738cb2811707f41ab821b19210196335808b00ca07a40f68d9b1e02317a032c02f0cd6022c6ae81171946377415082ed00ca317a0eec0e9085101c675984de80cb00ac064806500e219ea032c16704920a840ee802b019201dc124804f1daa00ac06480650c7a01c6322808880cb01c403242ed85da3c046cd42ed81920924019819f044a076433d8645010d022e3358249022e00bc15081a30116324410d81fd0d1a19f40ec81e903da35447808c368117068c12483570d1a1a3c33e86b103b207b4176808b18d50bb612482cb02ce0bb21abc20103fa0b2c10d8cb2822f19ac017811705420bae6fa8d5f02ce374c165824f03461aca08bc1171bd101c61eb852306ee0d7c0388de0822f19ac034802f022e0bac6358d630cca360a175c1a304920a8439181a304920a8433c867b0cfe3b6c3588201059605ce6a5816105d5045e0d180790492013c15080db022e31ac6b181ed019e19e433d8eb90cfa3b6c32081fd042a085c6d48cf1008603cc01684df013202543158065024612cc69e81730ca205a470f87251df105ce1bb830d07ae0d5c73d8e18822f068c12482a102e607b461b81170cbf03cc60741738cbe05cc06d81a3049219e433d8edb040207f41658215042e35440218099012a12cc08c872580420dd232fc1a30492197c391c1ed186e0b2c0b386b39e22080232fc1a3049219e433d8eb91db608041658c371a0e033c0b58f150cbd0afe079872085770aec2e282be8cd7370c6d8802f054233946aa80f302ce093c165812d0d6619aa314c1690c510d8e1278362887b01d4761443b887610f2390c24f022d1c6e0af8f048e27038c75b470f80ea3b4a032c04b00c90186025806080cf012c03340638096018a29fc5fd0a7d14f62fe853c8a7717f429d447f8bfe11fa096c0770259076602781d883fb01e40fe412f80ee04ba1b2c05106c9021e03a8086873701ec1cd413180ee04c20edc04f03b5077602781dc822b013408a4113809a044a1ccc07b0731022603a8088811b01d404644518ba61142100c07904010b3630082cc890717fc24144818bfe1202382c5ff1c950b4630082d0859f1804167444f8ba6113a289c5d10a25143e2e8850e8a23174428846f98e621c82379c7310e091b7639886dc8d431cc435046eb8e621be2360c7410dd51a4e3a08692800f1ca400346778e5219da32bc7290cad193639c864c8c4f1ce431346b78e721b02356c6b70d591a5e35b86968d0f1adc34346f18de61bc2373c6f30dcd1b7e37986de8daf1bcc36b46bf8de61afa384c71b0e1d1c1e38d87068df71c6c37d462f8e9618ba380c74b0e111b363a587008d6b1ad436646738e2619ca315c73b0c5518463a486108e3b1d1c30846eb8e7e1842363c73d0c211abe3a286108d331d0c30845bf8e4e16fa348c7250b7d1a2e39185be8c5f1c742df40078c5e001a315c62b000d189e313800686db0334025836c85cf0b2c0b3824f05cd1a0612f858105e2084a33cc04f0d3119a602b8ee88ccf17fc778464f81023a421d5c0811d150ea626e8e84870f020c1d4409b80fa026a04cc07d0131077e02b81de86e7020c1d541e380ae078a0f0c05703c1079602b81e484270204109420b8102082a106c0810419083e040820e86e3020472a4211810208421b7c05906dd047e02a811e80e7014c039409780fa025a04ac07d0129046602a811880df014c03741e780fe39120a3c07f028d051603f8144829701fc0a540a380b20dc2038c05906e501b618f8e7280d700fc363403580ae079a017c02f00d6370c6fa8d631bba013c124807703460e1c6c1815d01a601c4659821b03fa1a2c348873b0dd6193c32480a3010e00a4015803500da31aa038cdf5070e360c6b1807118d61996678838b82ba19921b6cee100c10ba6067802d01e60e2a035c36d00d600bc1748d5d1b62317c0b383871af21994674411b80aa046a330c0cf07173bd476f42e980d60e2c33082e9186e352c66981610ccb033c0938ee11dbd198e33881868cc301e41258d5502ce0b2c334873b0cca1a2c77e44df819e3b7a1c5c02f070f05cc08ec05502390dd60e585710c2901ae035836d9abe36e46e982510346045c0798cea80d700bc0358de91ad20ba6125807903460b2c100868b0e761abc0b382e886c701e416582010d221bac32481170002021a0ffc21b042e326208bc07902ce0b2c1b1406b849636c46aa807902ce0b2c0358d7501a601c464f821b09be07fa072c0790ce619bc389873b0d1e199477e4071807a0154771406b80aa05cc08b402f805e01ac6e18df51ac6377469e804f049201dc0b281a30116360c06980691966086c0fe868b0d221cec375864f0c92028c0438029006a01b670b805300e201b41c38e1d07b63862045cf031966022c7808da88117092403b81a3043607f434886eb0c92)) (q (ReplayFast.packedGroup 6 0x8d4068809d014237240178631060633bc079802d1bfe068c02782cb04021a3431f867d000e019c34d830d06ee0d6c2918e0707da0dba318c1a31c3a0afc67d42359ad2000401782350c620bf418086488cd719ac06380d5197119ae64a80cb1b11192665780c71af918c61ab80e4846b37240d18001005e197c11a835705db0bb407987211966031c6c142ed99ba031c64142359b921a84181802e83b319f40ec412d81ba08d2002c28b053100066f4802f000a0002045c2fd060235f2002c2fd1c21000e0158088800335a40028dc9005e000c07380eb1c4219ec12681a300f2013c16582010d1a1a3c76d863f1d9619cc77b812d000203cc0318cdd05da33ea001ce21005e3724002800303d6022c12681a3059608043478efb1d961924096800101e6022464143e9857e338a045c08b1b5237fc11acedd046a010c04c84b306060552045c24d03460b2c100868f1d9604b40798cfc80070014001808b19e107f62b38550811703cc016808a8077159c72d40059b9200bc002803b03f90f5e2c8861e85d315443cd41fd85fa358201dc03b01c603920c3c0f305d100ee01d80e585fa319201dc25907d20214180803b02fe01ac0a980e502ba35f2072c24d0066014c0d1804f1b4a00fc6be80e50cda061a072c0790d1219340fe83d7042a0304142801d0f36072c2b1807680d73b940068e6680770c0412682fd006603940c18d351b4a01ac6be824d00f200ea072c30105fa014c07283e78016399a072c0e504b20f9a314c563097716042a743e980d20bf465743e7849a01e402783e71af900ee707862907ba0f9401d43e78c620302072c15d02ca3442002cdc9049a068c01780e501c603740738c3718d6300433d82cb000a0ba2072cdc9049a00bc0728c3702630d5c64880331d023542072cdc9034600bc072813118d61c84002c005000219aa098c24d006604c47408da88263093401981a3057e3a0467140e59b9209340d18079009e00bc359867b07d231ac6008c4705963bcc03e80e50402308c0c4868f1db601542668ecb1dee04c41eb8475097631dc0c08e7f018231c412d83e718f50fa66e481a307d21ac2359cdc903461acc32fcc6b0cbe1c82359cdc903463c0c358ccb30e4203cc64146a19bfe068c39080f319dd19ee0b3815d1b0519de2d486148ceb08dc30a466b8c860222330c4af0c29000e002863b00c200040018720800b0b2c1278f090d1204b40028200825b0b2c0b3812c87d30d5c01743df8b920a6a1c4c25903063aa21b6c56d1cb502360c1808c86af014c38942eb83120b9e04486450cdd034e015836c811b099c738407789fa1542017c02f1c2100ee70683891c0d00be0178dfa8067087c019402f805e372403b803a80e3034c018807080ef37a412481a301a632ec10d81fd1df61924046407184360baa01dcdc9049200bc01d8d5d1922352c0d1821b019207f477d864900e21c3c61b40719e0200cc6a8403b807637a2017c02f1bf500de1f68e7a805f01a401780371b62317c6748d5d01e600b40388d79024e1982038c0711bca037c6ae80f3019e01dc124804f00fa05d41738d2702ca048c26f863b1e1219341ab8deb07d2379c359812a86af0f5c13380c100b218746f083e51bcd01c60678d5d00ee092402780711af2057409384df0c7619341ef83dd1bd618746f34071819e357403b8249009e01f406d835705ce349c0b2812300e10b9e0ba82e686af0d5c1ed80591bc10f2e11d8614871700941a742cf8ae20f2a01bcdc900d200dc0f68c7881af06a40e540379b9201a401782e5006e035c61b8cd30346091c093802d09be18ec31e8ec90d123af40ec869b03fa08042ef821905120b3c35581050d4203c415540d7806e372406b838b19f900de6e48069005e00dc61b8d4b02ea334c173802d1a0e048c078866086af0f741ab81831bcd0d5e1eb83df0182099c6f540d78076372406b802e84eb3b040c441ff8306132a06bc0d70152036406f8c0f18ea07fc090872483ff034c0ae804f048e01e40c3866d03fe19342ce83dd0ced07fe12386750c6609d206bc1850346091c06b835703fa085410b81fe86af068c123868d0cfa07641508069181e04842008c2281af068c12380d703fa085c10a818503ff01a462880430cf6025206bc0d302ba0d5c347403b9b92068c123802f006e035c01d81ed03d2068c12381ff03fa3bec324866b019232ea335c7231cd23c040148087193107fe10d81ff1e02300206bc1ed0d620bfc7818df080cb0a341704037806e00bc03280d70cd63372359c475025d19ae0918d110c8235f2174c12d1dde080206bc065006e37241748cdc80cb00dc6e4802f00ca0bfc67781231a6a05d406b82b90535019617f806481af19ac08f406585d233ba01bcdc90346091c39380370077325410d80c90d6500de01b80d70192300465c8eab196a068c1238f0103fe32640fe803b00c900de0d18247006e300410d81fd1df6192439140e1807e399a01bc0e10346091c78081ff03fa3bec3248e670052021c641803719311c9e358802f00d20bfc632472585ce308a359c1fd1df6192464a86b319b91c8e60086b3181d1b7e21085b28d6700c404346b180d2311a33fc4190b6500de0d18247042e00dc0fe467b813212cc0aa46798ace185233bcc770c3a31ea01bc1a30d1a19dc01b466b81f6) (q (ReplayFast.packedGroup 6 0xb2e1628cb305960ba43cec79d0eed20663008cea8f9315b4678479d997212cc3e442e985d230bc3bd42e990321e7440d8c2f05d215d43c242e98bb6020c03e8081048606dc2f8872d0dee1e5c2ae8511190613ac174481b80fa02042b98c988f3b3134181807d00fe054c3ce481980fa0204120823d0aaa15d42b48573036e20642ed87d4903317c439686f71036320c40c4c4d80fa020413f8cae985f01f4040807f02a6056418187738c260902165c2cb0ee61df23fcc07d00fe12c40ac47e180fa01fc671477380fa01fc0ac84b30fdd0f9e04180810ab615843fd80670ff10d5e2508ce485970b14659801b19220b2c1ab80af014a0f9c3b9819d0f4712ac3c2477381021dec3a9878d022232fc60c81271a150f9e05283e686af0b2c1628cb3192207ec30983570f351cbe2ed85d70fc10d5e10a872e8597006c1628cb3042a002c1ab830305fe39a4165877303f6323c67d8c8c8ee702c400e81df010201fc6818d531aae356c61782a50f450b2e0058e6905fe0c0c64880b1003a077c04082cb192e31343b98c5d18aa07bc6d74c5d83d607a462e4c4d816200740ef80811b1e365c66e8c4d0f4707b43d14c97859618540058303003a08540e5856b01021dcc3ce826d1ba90b2e17f8303042a01f40fd82cb195233ec64b4ca9843e085c6544cfb8106002c040801d03960dd4033881a991f01f403f821f042e323a64bcc970436367a678c08300fa106c1e84357858a32cc64883570c2933be2ed8ceb8b9e17ca1abc77b06ae1e6c2b3878486af0a242ed82e303f633ac172835699d7085405880a506120a142b6878499d31e44672c08300fe130424a435786ae0b32671c4ad0332055a648c07d00fe1a6425981588e5f020c0058081003a3242388c7111c7d1a6617186010b9e01f403f87d51c7e1cbc64a86990932056264ac0830102156c2b08c9499bb366468b82a51b1d32d6041807f094632d2669c5e11d3532ce3d08cb3197132ee21a8450997301f403f8158991b01f4040807f191a353410d8d4e996b10fc24b4cb38966207a657c56f04811c6638c86ae995706ec39d4c9f8e1214f264cc1c7048519ee33d853c98e318041718c70992b206c03388188e6f176c14487368977020c04084ba9923019c2a881cb1917172414e4c8389de144263dc5db0e6f0aac2f886390e6d31de04180810ab615843f280670fbd18de31b84508037006c057811e8d171a2c34c46d38da6113a2dcc6f70d8216e428841e184ba06b40f04c75808a0262638c55b03f61b1c35382cc836706cc0da85cc98d703ac2164c6589560ee430a4473871e124c22a84e108e5039e07381770181317e12a822918b3069c1054c518aba1cea623c4ef1ca530de2898c019ca217c240bc801065a205a3a5c5a10b6f18d439942af8aa6159c1c342a7854e16dc15747498102097c060474784c6077a3a2c3c5013215bc216474381fa3a9a3a0c5050bda173239fc17901f2047a39ec23901ba026239dc4ed0a211ce621984508e6312a430a4729867e1462393c2c506151c962b186148e1b1bac38647238ad616ca390c6af0c6a168a389c0df01311bbe2e4851e8da71b5c38e46b38936134a1f4c55907d11ac621f84568d57071c14e46a1851a0a7234dc4fd0a951a3e253813f09251a3637785f08d171b4c22846898e5a17c2280c50109fe009a33dc7010d8d19ce21f84908b1b128430a4281895619e213cc2790501065e2c680c08323065c0c880c08cd7155430a465f84fe0c22324c28d05b518fe13f85ae8c63098429fc1a704190fa603d807905d90f762f883d38e5e1c321c9c61b05b90dbe333835b861a1b921abc6ab061b1cbc2f842ed89de14fa15fc07d01b6030211ac4b31d1e030403e81568403129424b41a1862e0e1473d416f8a521c1c3454169808a025a0b3c16702ca05a20b3c1671a0a05b46b2416782d6059c0b78d0882d305a40b38d3e819f034406280cf1955061e281854a826312b40ad40e584b6169c1f88598813f15d41e9409d891a079a03bc16b054a044a035c1cb051e0a6a033c56500ed00ce0a2814901fe1242000c0011bd100be14280bf085500060178067000200cc066806b1afa068c6a58cdd057e0bf46c1406b860602746b04033800200bc04f8033186e352c02980c70e263242019c09f0002019c0178033034601ac0728393018601bc01e864881cb014c38982fd05d900ce04f8001005e19ac019835701aa31d2019cc4706ae19aa000c09f00660394000412d825a0f741f28e28825b38d41ed8e2a81cb33f40938d8a806700cc63c40a189621852045cf17072901ae072865e806700bc033824d02623a0412681a300d601a4019406b9d02014c389806b05fa022a019ccaf0066369204fc02f060635840178067013b0c0c18086a0811732cc0198da880d71c841f480f30066320a033c00100ce31640358d75024e3392035c02f060636f2033c02f00023a046c981a101c6355467280f300ce35d40908dbd1a3e1c840358dc280cf00bc7408d9319ca35540d082bf0602370a000cde91ad2000411a80c51976000411a802f00ce03340454067800208d40668dc90346027c05080671b0604b466e4067846a37240d18001013e0284017806703d602746ff8cef025b0b2c0c3409d813a03cc100812d1b5108060d18720813b04b467140678002) (ReplayFast.packedGroup 6 0xddc421c7b508e120d605c801910690e6618a83989083128c30a48358ada158c1b9482b88aa1852413c05318cd208e0298c14903f01540298c28903335140928d86901f15ac28c4405880a15b43ad47f380aa014c3f9479d83f63492086c10f021a3b122f3c37d18fd10163b284050ed90b0e2f382c30f391ffe02c805700a6315c6c881ef1b6d1ff63ed883903aa1ec23fdc4af0cf11fce3f887f31816015402987f7824230723f9c0550fe2014c62247f18fe204940938cc28fe3336c0918d0c8fdf30940908c108fdb15941b947e9824634da3efc0b9014e10bc2b684288fab01540298c271892048460947cf83d2318a3e6c05318951f260928127199d1f06092812719951ef602c80570b0e14ca3dcc79306a11ede1df86148f6b0b1423d47b383da37323c6c78d18951e9617883088f47129c30a47598ed61d641b087608f4315cc0e386ef05311e7602b805505160af23cdc5730a411e5e0f58c7c8f27016402b86c589f614c215dc05700aa0bcc15d411982f20462037c03d00dd1aee35d86c48f23140c2a9478d9af607b46bb47898bd618823bec48d1d4d1dde0d881de864b0c942e6406f81b201ba3a9c19b083a13a2397c1910a9d1ca639686f70a1d1c7627784f516e91bae2c386998bd2187a2ddc4ef0a1d153e25684e887cf17ac1798622866f184c0aa424389f61462110c291053908062bd84f50a7503d619b8345004d02ce022809a81633814634837b1c1500760888d3a80370b2c23d80b1003a077c0098c4d0596006c3f487b9015e212200dc013189a0b2c041807d010203d400d80b300ce15a42a887b30482090c2a784eb0aba09a40db85790b4204cc28840b38f6a02cc05887b70b3215ec70a401b8e5e004c62682cb016602c404180810036376c70885f10e5a1bdc1008599108e14e470a4201810601f404080670ad21544421824309d615740db8510803702c400e81df0026313416580b301060204057801b0b32019c100855d0fbd006e058801d03be02bc00d8e148403006c041807d0102019c2b487df0482090c13481b70b423144099c6eb0e2d006e04180810af215ec00d87e481eb02c400e81df0596212c3f687bd015f07546e0401b8ad2153a009c0130d321ffc05782cb0f9e176c00d871d05ca17c410085db0b9e1f041f3808100fe1cb4395869d04421b042ff85bb0bfa2ffc5fb8bf9055209340d1816501ea04ca110c7fd0f8202c4052807d01021e94142826d194e08846e8471d802602bc3fe82cb0f9e1f0400d80b1014a007439487a484031c7410087f68e5309b40ef82851a5636d41528dee815f0b2c00986990ffe173c3e787c107ce02bc3fb8e410e3a1cb439486c100fa02046ed822119611ca62fe84bb0ff502be00980af0fdd1c7624f849b0fe232d43f946cf8db2118a100c7e10ef9004e3ea82010fc2004c3bb82cb0fc2006c3c686cf0f3607ec040875302223492367c78d0106007c005808100ce1e5c23384690f121d4c3c0835102220cb469946a789ba188a009c20100261f843d0420180261a64100881f095e01f403f81590f41080600986990f9a0b8c42087d505121804165882b0ba6127c3d182010d4e214c2af86af0e121b3c42881fb18e20b9436a884b0bd218842bc853d09d613bc422857110a6210405980a50e3a1ca4217471d810601f404083cf0f220cfc202880e8dab177c27a8e568d9f020c04085670aa213ac2818e570bbe212a353c0130d321e8c42087d50596020c03e856d0d4e0f4425987a08d4f15b44158201093e1f3417182890106020420c879300ce21440fd871d0d9e1b5435384f5059a212c17286a58bd21a9238ec44f06520f7c28c46d583f6174c17182890c021b5436787090d4e18bc3ce82cd0baa1c723c9c7bd101e20ac3e6801f00160074422835103960cb43c9479d8af207ec2ad879d0a790806041807f086210d410088348f47004c34c881e8f3b13d42c3884a8f2706ec6d1479183f637623c2c4ed0ba2395a3bdc5990c3d034e0ae80d28bcb17942fd4699859611ee2f185fa85d3172c14d401385d2004c3bd40af89561f22009c79d00260ba434c8cb50f261e4439885db05961e1405782e30b9e1804041808100fe159c3cd81fb0be235646eb872d08f61b0234cc79d00260ba434c87930f121e8c24e8ce88f4702bc2ed875f85c62062388c5790c4912ee2b184ba8d33004c17487a30f250ba63fc82e88bdf1b5c22742e98fc217bc23642358ad61852009c79d0faa08d400940af810602040574235996a0b8c2e78601010602043fc8791093638fc39686c1015f156c2b0879b00ce1e5a009c7d50b9e020c03f87110026126424f849b0ebe209c71f8495092e1cac41184b708621b6474640138026061417185cf0c02020c03e82e90de213541ff8e410e5a1b042aa8c9509660f42009c0b3016202bc009807f046a1a62388c2cb0faa1e2424f82e90dae1bc462e8c77030a0a2417185cf0c02020c040830705ca31c43cd80670e221e5a63bc49f010601f403f84d509a60ffc25b84950f2210d42278329079a1e1262ec789093e0ba437886d718ba12943c24c5d8c261e2424f84cd010601f43c884b5086a113c19483cf07fe134425c878c8fab1dec65c84b30fa91c462b0871098ab1b0439685f6985f15e438ec2e50c410ba617185cf0c021cd438e8e4118ed)))) (q (q (ReplayFast.packedGroup 6 0xbaa22fc5e30c45091e5fa855d17d901c6123807083b30ffc0ec443d81be1d1208cc56d0cfd0226018808881f303e408c42018aae0802214c0c50e1d10162b2869a83af05f40eb409d82fa02721f0c5470c9d0dc612e837087a30ff413080c0877f0fe40d043b78b8a0b6a1d8c26906110dd60cc854e856317ec296852b04c60ac41fc81a10a3a0d7e0d281de86bb0bcc3c443598376158439d425784ae07921a8c1a503c50d362e48530862b13f42b2851a855f0abc2a64301851a0b72175c3f704c215242cc4275893a24f20edc1db04ea15745bb42759702076e2ab855916f107661be8c9083af03fc3be41d3834e072a0e8c4a1087e124a0e7c507004d00de18b8036833f159c28483a30a95018e1a7835306ee112c0318655021505ae2568c5680c3175c27687290be101260308055009209d41bb816b06f60df40cf81cf182235220e7c055039e0efc6a141cf80aa35220cfc37706fa015405c80a7085235220b6c4b302b5018602482750a660ddc030816b06f600b427084db09ce133402a861506be205c6878d4119120334093816305d505ae024881e822711f461140618092207c13a804900aa0df46a4404984ea044c1bd837d009238941bb8c9506ee01844214115895e115a030c5330226048c13a837b0092133426d8d85019a0182089c2750a660454090804906ee014c41183ff022504561bb8843009209d402988230ec2136c22d8c7e821f15c4726405d893a10d4227404980920ddc299805d021e048c089c05318fa3254625410f8f6a0ddc087405d86ee0174266884280bb14cc090805d04ea0ddc00c80090eca044c2fc84670f721d62089c3770a660484087c76f08de043c024827506ee016402b8761068e1d6422f87690a5e15e42f887330c6a1ef43b6855d0b3d043e13a8377003200241a78759019717a43c940498a660124090875b06ee14cc0248121108a1d9421e80d502be09d41be8053021e00c4175404984ea0df41bb804901961f3405a80a700a60064004819d02260d341a784550c2a15cc04c8c028227014c259810f8c2a0f2460140cb809209d40b5827506fa014c60181991091012613a837d0a6603c402e80310226045408787cd09ba012402985e708b6204a024c4dd0196021403a83db06fa0ffc05b805700a6012400b8e6f0aea159c1068c5b18f231842f38315049a31dc0b68ef6821f11541bb80190012005c0b583030c2a10140cf834f0aea0dd4065837d00ae014c024810e833f032c1be805700a6012428b810f98b6318c0878c5282d70df43e6411586ee045413a882b0225045605c801900120ee43f6834e821f067c12481e9108e076c323810f03b1044e1bb837d06a20064042811300120d641a6411386ee0d4400c8009069a0ffc05a80a7022639bc259819d0f99044e00c8009069a0d441e8406182be03c4089865d00c1044e6348e2680bb14cc02e87f300a609d41bb8055022630741bd837d1a661fa405c80a70fbe139c3db8428822701742998123104d0186338818880bb014c02e8c66800f00c403a80f102be022406386470c861974003864d03ae044a02ec06100ba1d52030c27506fa018470940778cea072a030c05910960ddc08a82750a6602e4053805900ae370426f8df300c238441d8842b0b4e14bc3ac406184ea045429980571b82137c6f980551a7603c40168061009201ec1f0831502d6196c03b8e010602360438d815f191a074c328416b80aa34ec02b8dc1009218ac0e881cf0ca6057c0b58d810602380208ac27506fa14cc0168377017202dc053805900ae015402480170c7618f435b86451096370469d8e13022a139c078842907620f0c7088cb107c20c541cd808718ee14dc10a820d1bb50d661db8614822b323c29980550e9a18ec32c863d04ea0df40168057009235fc69b8dbf0e36057c078811506b20d7433e862a991f0ddc40b86bf108531a60b6845b022919f60eb864c84eb016470483770a6631a413a8c950cf9212605a80a70012067404b84e3109119f61818c8f02460bfc647805900ae371c7178df91c36092406881ed0cf9325e0cc8750992b02e405a80a70fbe139c0ce8e5b08513246711837f1c5d09d613a80591b0d09d64228c690a66049c066802d191e03c40af8274908b13344224c8f80aa01646a24c8d8cba03c438d81d1000d0d7e270835e98ef01e40d1862a8113031c044443d80320024254843c90a71ccc2f8482398de0de463e435f8c2a02e405383c506be10aa299c53310451afe27086148a671afc2994847844a021a3efc4e70fbd1afe1bd8cf310a60ddc05c80a700aa14cc35f882306fa333c67f845b0852139c3b0812519c11afe35f8377108e33fa35fc53300a60df460a43818d7e0e02423c3bf0c2a205e05c80a70782211c215467d82d63bfa21ec4ab06990d7e0048c570e25076e124819f044a10f4043835f0c8e19f40ed4811902e2042634c05300b231ca62ec49d19750d4600c800906a215c41a64c578ade1852429c53306ee02e4053882306fa0dec67f8cf31a02136c4294c498be218bc3954c118fbe18525ffc4ef0ab214425fcc4fb0a351f3e3e78c5a8d7f1afc39a4bf789da143a429c4290fbe1eda299c05919f114be29985c10a5d21460158ece9097380c1bd8e0890930f2430a4847803200242b6856b069d1ef62f487bc908b) (ReplayFast.packedGroup 6 0x9a46c583088cd72a7c255866a9b3317a42cb86208b6f16dc2f8447f81ca1892196c21d0d490b3e6c886d10dc6365c27484b709822b0c24e805d08fe0ca41968397153e0b3c5654d9789562a7a6c9c19b1b15065e2c581969b2306644854d8f860a039e12d80e69b170bdc17a80c09b130bd4310825b1dcd360e0cd83089aff13042744d7d80823ab26bac54d06e214d21ccc47d0731036606c80989ac713fc19d85188da712743694c1b824e048460d4d5b833204c2622c34b1ab5302e21f84431d4d0a4e0b88ea68277009c09d82928fef07246b1474185161d022c2c5851aea16ba113c1fb044d1fc63f88c450fee302a6bcc33b0882115a28dc56b0a352e6e0418b9a9aeb095412d854c9ad309541054d65851a0a6a6a8c2e319d532be0bd8ea697370c6401349db93b607545cd424584fe0912096c3e302592e5e12f821286470c8c1c3413d894e111c09e8b97195e125a5cbc4a71aa2124c1b9813d1cf11f3669a87cd172d358e6ae829a9ac30c5c6ae45e79c62179c71b465b8512173c32d4d5f8aa216141054c8b9916146a6aec28f0522009a6adc33b1aad0c6e022831a8c7b173c31e4c6d9bee31b40f68dc49ab330a422d8c728f4f01243d34d5784420a7414780269aab319c6f981ed1b8104d609a81529aa7071c1224b0588662c126a8c4a70921353e0c880c1011e04c2363c435093a1b1a29fc53f0c911f0e02487c29a9b0c5c051453b89de14ea32ccc83095a0a3414e819902b6010c32c81ca9a970bc416d4d47886a10cc5da49e78866279a6a0c49d152d34fe24e8b648dc3176450946438ba2190a293c57b0a4d1b1e37086c68eb3127421985470eb134f625686149a773aec62842fb85f604dc16e4d37898a1892404c435101134d621a8437171934ce2bd821899070a346414abf893a2afa0e7c505039d24fe49f80269a5b04fc16e4d2b8bb61e22693c4b70c49349619c84569a3f011c1a7802503951e2627785590f111b3e367872a99070a747438137027e320a67dc559188d2ac62ec85db1561320e67d865985e2069c16d421d8b0e1bac2d683890b5508662b085d104321b0436386590e2a1c042d082171a11086610c87150dee1c2c641821d1a11345e0dd8d118bee39446414d0f8dee3bac64147598bc204443ac4d0d98020302552c1d51a451d663ac84808c1b117c67f84ca8a8f04a40aa41338c1a06ec64181330431088e276871e843313bc2d082190446151c6844a71954a155c2ad855914e1342e24f880c9a1313bc29e4d07893e126c5c84c9f8d5e13bc64f4d0589ea177c2bd8d0383aa14a267fce9907fa117a1cfc4c9073e12523acc75908c533f61fa84ca82e705cc1a7470f89da29d2386c5e11cad1b76386870e8ccf10dc25c86dd0ccd0996132877698ab173c62a436f8bb20dba67dc2f10c9233c410642b189f60ac2678c0bf04c233a6265862499cb17a43104ce3861a1c5c2cf45b78b6e168a370c6e1090133760e4829c99b7036c0228158998710dc25c8e8c997f09b471c4cbb8bbe10d40b74345868a1472659c1a50a6130761788c1c995f0fd41b94c238b16104c2d546b9834e308a313c6270d720cca5a2c4fb0a391dfe3bf8b448e0b10d438240db82aa056406d8098968b2d1424d8b429557176c2eb8aaa979f127c24e8bce9953126c5cb4ca78a2e185264cc3f507ee1d1264ac4f50af614f2648c05300b2029c05c842d0729323e0ba8154991b095406e828485270b7416f808105250a5603f808105bd0a4e1498295004d307616f82dd0102171460e4c89817e02b4142467d8cfa304263bc2f1060d31a624d8a96984709541064c1d85e23a4c16f82610c412ace2ec85db15650f8626583fd0c41062616d83e10b99041e0838ebf031130461788622954f2a9c2ad855714792e065c0855b0aae29fa600c19506112fae298852d179b0fec73d45fb8ae217ea369c5ff0da52e562bc85a097032fd42af8a7c9637127c24d8b94954f2a9c5c046dd8dca1b747464aa78abe28ea3acc6dd0dc9137e26f8758954b2a942af855d14dd2a965f5856114f5291624d8b649483126c4b6494f89362d8249fc5ed0a0f141c2e6484b92f6126c4b8484985c20b7412f820c908f2b1c24d8ac0908b15b433048278936235a411c32908ad207e251843f008e115a40bcaa509362a9a406ca4309362912404c437148118fe2b7863e8fdb253424d894e8fd3156460085ba8fbf158436045ef8b7617bc37e47cd88662eda003c04f000d1ee624e8b608f6f127424f8bcc8f27127424f89668da710d436947898376394a3bfc49d093e2d7a3bec4210b611d6617883b68d9b1b34395474d89da175c72946d38ba61b4a3a2c5e30c3d1ca6021809a864b0c8c192470d8ab21c3238dc4210b551c3e5bb856114751c362ad8a368d6f24e424f893e8d3715645bd468d85ca189233fc3eb07ee16ba33ec5c51d0519d61f58372876f0edc311465d886a10cc5d7465b886a18f232cc5fd09de156432ace750a21194e34684d2869312bc1a484568ca30124406464f809220222f9c5d90be5190e2ae8c5485db1564176463d8bfa13d42eb8c488c7717a427d853487bb17a429a42018bae0f7410045fb867e090a26fc2f109bd17e658f8c511635149e1b085268b4f106419f83948a8f1c3428845338aae2fba270c0490efd137e31286230bd2)) (q (ReplayFast.packedGroup 6 0x16740468c2a822700c406382e6806f114c23280030216031c02080851ab600c422584cd07e60634233818500ea12a4274803703a2309c61087f102c601441f2818b0cde19b476386450dd219340438113182e04bc1278c1905ae307c129824b18561a0c1f8867685af05ec16b8032849f093c10d8c1f05fa1a0a097c163071e11d425e4113984e04a409783cf0225074600180c7006213340e8815d05cd0746063804101f2000c0c68031099a112c61d8c3102c6062c3388657021203bc160811a8217031c001803108961334085418d8896133406380030062049c085c18d0ce2195c0854003830a031c02084a9099a000c274846508ce0efc0e8838100560b9c0ae815f0e9e03e43c98cca8703010460a41d1830a13a425b80851ab6216c4948937182a04942ec8185059e24ac21b850e8007136c001815d02c61f7c07c8cd68007031c02080851ab6000c0e8802b099a0b9e173818a83a3136c609846508ce114c01b8929181a116c60280f9180e07441e787e51255000e0638041010a356c266800301f2119c26d83810fbe062c1cc866d180a304c37483e508b612fa1ccc0f9073221840928cce873303e41bb80370fb50e0607c8377006e0ffc1948c0d198e33dc092886110da11741c0400386ee00dc06384cd19b205740c5866d0dd2000c26d81d119ee0e3c67a83e30fc5000e06384cd008233640ae818b0cde1b0c00184db03a2304c1c783e50732303a001c0c7099a33640ae818b0cde191400147e588fa303a3f1c47d09791f7e0b1815f19991f6e6678d0108b633e23eac1b3075519de30a83c10cee03ac2154383870600da3e5c5db0bb22a323d8c0a9017a10aa3c9c37d198d1d9600686fa8e9f334466a837d180d06060c0811c8d071a0c60d8c08808301042328eac8e132d740888aa287e703c41f946fb80460d3a1f9c15f024200c4083425d920e23640ea8974835b06b412e81de863f0fcc18f8f168cd7159433546d5809a013c156423f8ade08fa367c4a10982124a359c4b90d6519fe1fa83868b0719fc2c1854a87030e042f846c785823a82002c2c10009043627786fb0e12043428846bd808e2e6a347c5d1193d1a260d881e2841f35941d5412f81e6057409741b5841e082c0da854a8d07049c0928cc08cd713f42a646598b0216b231bc5810a9917b625b84d28b7b01543ea85bd19be049466645bd8246049c68943938b8a170c09f83930d1d16ee078843908c5169e05c80b70ad215bc2cc40f781ee03c4228459f817202dc2a085988a4b0a24154446188661182287c6cf1c8d13c641a805900a60e541da8c90890b0dec71244598682203a1b2c49f0ca50d76091812118950c3e143862e8197032c3d842c380aa333a065c0cb0b750af631b85f08547156437b870b0e7604362a781b703ee08fa065c10d1072175c34480491006032c15e827f05450af606586f70092200c086883900b2014c3e58359106e169c40a42a382322052137c56f04fe16b2135c1111a4504363de80cb8b7609bc3ed8049100620f406588370aba0a8c2bc805900a6176c2f887330c6a16842cf83ff072a0ca43b28c37021a09aa137c2c300ae015414585ed05820af2135c269036e07a43ff410d907a0a8c2bc855d0bb617c439986350b3e168413780490586148c3a783db021a0c3c35e8364821b09ac13785db0be21cac34e872d0dee157461b850f037206f40f485bd09e2043415640cb81960b0e22c883f00ae015416187db0ffa1d941ae8d2288b30a8c41c85d70be21ccc38385790b721ff4294872b0d3a1f6c2de82ad0eca1f6c1aec111105d0a8e2dd80570b9e196441c85d70be21cb4395869d06ba1f6c3fe866b05460aa414487f505e23712151c83d0af620ec1ae87db017202d4172862119d218942e0882f054615a430a84850a950a8e41e80b7014e016402b8055050a1f2c1368db71a3a2fec292845905461c7a335c35d0ffa015c6e7465980ae016429745bb8f6a20fa2dcc2c10575090e1a08242825b12dc096453b8ab214ea1cfc4a5073d153e2ac8d088a8f1e4c3f645058ab216ea031c02d00c50436026810c88e717f436a43cf871a11ca1e6c3cf0c260f32186c03f1d3d0ac62e887de84fb17442dc427784fa09dc06042678562183c6c8866b059e2b0c1338ad9121612b42a784b71572176421b830d0dca11a62a384808563365c48582b10c2a2a7c0df85750cb10ac66c8866b059e2b0c1338ad90fca1f8c1588aad095213a455c84b7098e131423285d9086e2a4454f890b0be21cac36c8ea315a217a46c480c1012204c2158cd910cd60b3c1588ac2859f12846bf42b1950e0ac425b826715b218042e78d91121612b40aa86150252155436342b18cd6364415842678cd6364413382b19b2e13a2133c66b04ce11a45488467155a2ae421982cf0db61a0c4458d910fca1f8c25b84c7098a3a8c0608ad1135e017c4d785e3058a0c1c185861d056209a413e8acb03ea06ec50d42678a0a165c5688267157213045618437096e19ac234846715222ab416786db1d4514161338ab909822b0c21b84b7017e178c3358e9904c611a42338a91155a0b3c36d8ea315a214bc29685051cf5099e2f1861f04ce117a335c66b153e107420687e50fc6362c26d845e8cd72a7c55c841b15ae107420683ff1b221f943f18ad91c8e1ccc31a866b0b46) (q (ReplayFast.packedGroup 6 0x1f621fbc2e311f10d366c586ba84c309841c383f7017e082c2a641d983b231f42428e2e84cb17242e285cb0a6209941a6406b808e01aa1bcc2e311c909862a5855104c200da0bfc25f02fd07660ec837918e5124e0c0840108bd03fe07f80da89171284254844887cf1a5c113407b89160fd419140798ba2174c5d3407580f201d403d8ca287a738f422b43d18bb2311a13ac939129224ec13a85f2878f0f1c0b4431d98c6167463e42d59ab231fa025c1230095020604083d081fb05ec16a80fc809f3a941e98488809b01340278d228437170c2e084930c2615320a9cded197a086c6fe40f381e60c72066c15302b6129c65740c5819a031464940e787ce0bcc16080e68fb717142e4852c830f15743c2401f8b1e061a005c00b003d1f3e27a81888f7b33841ae8d1483c308f40f0816083671d9422b417f8b8a172c0d940fb81f605fa3cbc58f055d12361ea849686e3140c1b8403b80761232113c55b044d05de03281768b07158c2c1413d804204f210ec21d0d49198e05d86628f2715d474e422b845632323a9c4af1a49062e281818a847f09fc11f459f906a167a31bc5630c6d09162b782448ce712ac3a94179894619ca0a6c17902990ad606f82b4861b014c18645f38ba617ca3c8c5631abd08662fe82188bdf15642f740078242001a09ec00d02791d9e2fe8d32843b1ef410e466385ea33c22c2c5630b0913962668d0a891f0c5c19084568777123c2724319808a0c641dd834e8c4f098c0f245bb895e399227cc56f0141123672e8c8286cb172c2e18c11091a3a0a159c4ed09f2189a0b1c5df02c5057e141856b0565041621985d9093e17c41b2872d0e561cd436886d90de21ce474484630b76134401c815f0242035608280d50cae198a3a7c28919a51a2e2e9868a8e971d2c2f84469886a11a23a4c4ed03111d0621f881f01ad012e03a804b018a21421b8c58f030e154c2b483708e330cfc407471383aa1bbe08882ac8dd3172c22084431cbe0a72361c5710cc11aee07386228d6b18d45ca468f85e2039c608441f8aca107a341c60105121c7a33bc27b061119c62d286148cdf13b42ee85be8cdb17a426285950c3d03e619f80f881cf0c1c18280e70c41129602c8d6087ab05140a5817d09210ebe1ea84a5075e0f32326c5e90c45192e1f583868c5b07ec244428b85161d0449f45fb8ade2102223c1c70c263114222c6ef053907be22384451cbd067e012820b042209840cf41eb8bf607bc62181eb1ae507be0f781e9188117ee6b78c3f03da35b22d9c021001a072a01fc03f1d5904be09786148aff15b472645498ab21a3a267c5491ae236b42678daa8a9315242bf81eb1aee133c6e6457f9896133c63f45498f2e372a292c2f119fd143e2c086208a0f15bc13f85b2868b13ec1a2421f838a1a8210bc21f195a326c10b8ca489cb05f467e44bf8ade15d421544bd85221aaa244c557192912062b9851e88eb15a42a5446b871a03b222ec00d01b510be40f86a08127071414e407d812601f471e833901d908965e78ca9173d087e1128dd5043e3682112c2250436367203ec07d012604ea205c4db08e10fee205842a84ab09541fd441f89fa147a109c61f0b82152a0d9c1b30425102e727842e87f708a414243ad87f63c5a0bfc17f023d0dce02980e301810bae13083f70a920bac1b983ad004a122462b820c880f023c0ad43fd8bfa17fc3008b1287e7369c6e081eb18cd0f96170817b05b5077627281dc808332b40208c0287b705f42438148879f33b460a81ed19cd03f607e814486f30df41bc8c6e878715ac3984083810602043c8434d8b8a1724295407f8b8a0d32032c08100fe019213cc5e90a0609e21dfc15d07290e862f485068737246424e89148733246424d891a871f29145b7438b8102020c0334381948225da1a9c5cf0e310cce2ae85a0865b313400942e78aba30da16cc63f19050b5e1648480856f09dc68642b5878605a2159c4250b6506262ef8d0282ef0b140c4417182ee05c433e418985e233fc22f82b31d31027616c809d03110ace6c78c7684a309a408641af84c63ac40ef81af0531093e0dd8bfe811b02344328e5b113907461788304811b22742ba887f0ace22dc12788b9011a074445a8873037609b45ff86ff0d2e089c4478c8310c9089e17182268363173429a81b104a109e62c7852a84a7003c1c5425184c60adc0ef424f8ece032c196856d113902360e888b50ece032c2aa85610ab2157443f889d116e22e4281858f011a18dc37586a50742060c3a48279083d074644e84fb0ae214641a385fb08d506362b981c717f1039e1fe80e6831717a42c7852c82c70754292416182c21f3c629416182c207b40f58da082c336540f78dba82bb0d4c232834e80a3012c02680511841041e078815f020d04be25084ad028d0366188839b0d760cca01ec03d01b1044e021871282170a2416640f98ae21482076c4b108ad02362bf81868113098410940859b16188a020c1ed1941007e00f834e806f06cc10540038006042c06380410062112c26683f3031a01d401b84db077e021407c81811df203bc044815d031619c432b8108811330d46188c3900a20f6c15982b5186630b40b082510c5902160638085030a13346128c210fe20f6c089816102ba307c60b82fd00fe03b460d80890c961ad4203840b0092) (ReplayFast.packedGroup 6 0x18542d48427082a362c77343b189da177469d4033806612521c6c005017a1ec4397438989de1a0a199c635061209a41994363800a17a43368084864715b474e42f9834e18da16ec5c50b920a3c28783ab0c6d0b0e2c0856d03d60ecc2d542bb8a0635d2048c0911ab509e63da846e836b06d45ff425f898a0dd2128c6350aba09442d04213806a31520dac3e70dfd050612f81b502821f52029c62900a618da0f5c0050ac616042d580770976084c2a583890b82143a073c0050bd6039a0bbc2890c79057613c818b1cc60dc20a0c5c3064601ec1eb412f9cc606c2078c3ff096e0dd2065c2e30bae33aa05cce990a860b7a05bc5430c4902d6260861e815f143c78585c50b820b741dd854a814f0be402cc5930c41014e284867e806b001402985fd0b6a180c2ff82f1052a016405384c1098e131459d80af167e00d4310850f0af2164c59e80c10e96066c1d8403580b2029c26085ff00a617142f585e91a962a3c59c8035138607545fe40af800a05dc02940a7800a014c0bb8470813f00140bb40778ac6196202cc0530bfe01641ff807700ae0dd4495407780a60bc422f847080b3014c178845f08e2014c17886250af2117c2fe85b50c0617fc02b8b3b167e3c2c6718b3c80af30442e182f10c9a18941db867d028605042508491025e137c2b682ea80a718042fe8ae10bfe2b7c02980558ace3a72029c60115b901262f68f0a803b163c34c40198526056a00bc5ff1cb1001600282c508f6001200ac4f50a4d00160028016801312fc1424005800a00243d384170f510026002805900a6002400a8017072a119419487ab0f5a10cc723872d0da2113c24c87710c2a1ea40cc83c902d9005e0048017000a11b419e87a8802f032c00a800508da1d543d68e470e6a1bc43b880ed096210fc00e86b30f5d005600287ba80131e9c002c0050ca2001402485b90fa2176c00a8017019613842568615001215a42ba85730c9e20443f48804802f00141b180158092001400a8009002d00560028049002a005e3308800802b01240028575100100262aa8049000a16e43e885db00b2015c3e180151016390413687330e961c1c2bc80090aca193c682863b100d002605b80a7050a015c0298009002e072c0b04015809215ac2b188051a56193a002c015000a0064257875a800b015404f8005019616e400a807708da12c4251878e80ef391c39586d9097210dc74681050ef212c43eb4055813e16e400a8005019602e405a805700aa014c3b787eb022201dc41984cb0972309c69c8d2103da34bc18185bc813f005400c84b10f1501de251846c802b005402b80531aaa0fcc004801700ee08d400a801906821e8405b80a700ae014c1428d54812f156c14e407f853a172c076401d816a02e421f84cb0b86032c0c285bd0fb205546088c0a802b0064002805700aa014c0048017058200540b081b7079e00740e58097042a01fc194809f0fc60f2c02080310192021c32386570fbe03c461481ed1a45027e3b787690eda1214173407f9cca324200ec6c3068208d4648401580b2014c004801706060bf430a801d072a0d0419e84530e7a056c3f680cb017202d402c805700a60054267829d0d42132c2e2807f0c42167c24640978012005c62b81ca803b02e405b80a700120e342d4843d09e20a1404f842c803311b4002c01d000a315c210863f04fe029c0048017095a12ac04b877309c61a0432f4005803a108402c805700a6006400a81eb0932128425484ad09c6135c245800502ba0e5419482bb0a2a1b1c3fa82c305361fcc03f876b015e1d5a161c2970b9a17542f8872d0da21e1c02e8e8910590aee02b80530a360fcc2e0826185fa188a002c019002a07ac255848b001212b42508613002e072c002829d0d4217142e482610f3e1dd43ca87791a561e620f5c01d0afe08d4210805900a6006400483be803b007416082bb003b00743bc82c3033207ac72e87d283d71f9c3ee80b7014e015c02a80530012005c14287bf039609b40dd81eb1a32313c0928756858712b405380090c2a15cc2b880991ab50076161801d0ede390439687330c6a1db423484b70f0602e405b8009002e0bfc27186230c9a189430a85c50b32169c14e8565039511a6371876108ca1d743f284690ec6128430a85550b4613a417f86230c9a18942e186968b47016402b805500a60ffc2d187b305a911a624e8751095a066423447e58dc6137426b84c10ec61274234875085870b0c25b846509ba135c3f285db1c821cb439586e30db213043fe8821105a1274234878a8ffb04442318437086620923f2c4b7106220a43cf8759098220ca161c01d05861f9420b88128fcb0dd43c542c38222016402b805500a6348c16a81ed1a620c0c68a87e505851fd61ba879e803b1fd402a801d00aa014c3f881990f151fd63fa8c970f071ff4274837509561e0a3fec4170eb51fd626e84d7016a00542608c771d4e05543a847ed846e072a391c28d1a950576029805908420e5400c800902321c8c0ae46b189461ac23f2c05500a604840938c288fc701540298c63024634c23efc46d08960422015c02b19091f663c584b90f1d1a5e2cf84908ab7172c22b45578bae155c2bd874a88e7156c239468f893a11a22f9c2e901d913de2ac8d0e856713dc159459d887e079a298c2f1052a1a3a242c5d90bb6))))) (q (q (q (ReplayFast.packedGroup 6 0x124e2eb84928a9f172414782910a7f03d4407452591e60b8c48f45158be60a6c285c343066a12fa272ca99093e2a4a12dc4bf0535064e0c9825a835f0bd4086c13f0b620bf413d81af02191326147829c898732cc21e449786d6132a249c5d90bb62ada16cc27f05b1077e05f81de8913070c23440fd898203f431144778ae23a72233ca1d05c62a2222fc6010bfa2cba177c0bb05de14fa216c4a109190fce17188c887af127456043d3800a0ece254847084271454109438d89ca203424e8a5a86f319ac0338591070d0c6e13b8d8285bf157c51c420184022db2150cb4d093e2dc214ac5731aa50a4e6358e950859096e26184e88427114c2e64201893e2d220eec0250022072a073c60101cd04e60c784a7027205520ebc4690b9906ce24e89c88323127c4e5416d832a05520a7ce87190616720a0c43f0b9904fe2098425018104ae24e849f161d045e30985ac821b16241b5852e80a718040294107893a25a2073c5fd164902e60908106813f1564086405385c60ac201ac03504f22114493803504f212c427c872500a6027c6414053806a09e4029836d058a17cc2298116807716042b1803b0a1d02be2c08563015d01f632f85811e1604ac31f4053806a09e4029807d08e2027e42282f1052a12a402b8725183a027c1418ee703ce06cc0a3409f85e2131c0b886250ce20c2203ec03500a609e42b7873105e2197c27c8c57108a39f40ee850680a711c402983f30069014e13c80350952315c2bf83b3033206440aa85c308860e3201dc14100a500d601d813f01ce00d424c82a10bc6027c1628493124e244473286790026167c75a885b1252239449981110f3900d605c85d1027e0b14073827908ce027c03e85e300761e04496885b125224442cf828905ca00d4495814f11ca31c449380551265053e3c98926806b17842e88035097210dc74686db0dc61b043418e3b06f213bc2768397126616f4498413f807624d4238814f02da039c15087cb0932185401d885b1252391c088872b0d3a1b640eb892b00ae1304488874f05ca193409f41d78f0210dc49384630ace12dc23b89330ce608041b1893081cf00ec3c080e711f905b601d8936829f053c01d893482b31c8c254861504621a820a7c07d007624dc0a7821282af1bd4380854e829f00ec05c8781126e039c47e85db0be21cb437b870b029e0bc439181f702ae17a431085790b1e153c499415783ee24c42448933040e0f4c467414f807609e448883790b76249a09fc289007624dc2ed8931119e07541568111125101f613c85550cc201f209bc4b70c99035e2f481cf0b9902e601d892e814f115c04b8443088207140e080268103099414d407d87ae2cd201dc0d705e209e4258861500fa149474c845f08ce00ec04087a5014e096c2bb8285017202a409f860c814f1e941788295029e055c09b8276810306540c78e6b010204fc16f407d81ae0bc414a8279014e00ec0cc807c814f035c13c84b10c2a075c2bb816d02b2029c3d241d781ae09e42588615029e05b60ad8159833211c20a7c2f1047208cc3d2814f05bd037e0eb816c81af09e406f85e302b20b1417480d682b3037c13c84b1022e10fc221815902aa075c657845e82b309e406f8117087e114c233818f0c1a0bfc2f9411789621854076811702b6011439e8726822f03b43b28467096232e40ca811702b20c6c2f1829309920b141a6431b8bc61d140428c990b2216540b6850b1d2d045e0c781950c2a0c6408b814f092e183417f829e81bf09e418d80de82db05b431142f385e6004c28d45eb898e101e2cc8624871b32bc75384c70c450c6e2588615063611c200cc01902b10c6e25881991ab605541e483c508ae075c1ba416d82f232ba06fc47104f205b406f41918332356c076831b18ea0dd416780ab015202b40c840df896218542bb8d5b01be170c2e280ed053a094c02281ca81bf1f846c480df098a130420340df8c3e0e342c880de880f131c0c8416d84f21f840cc84b10c2a356c0aa8407047608e4110807f06120c6428d8caf098a05e203ec28d0c920a740b681a700f9035e3fc8e5d06921d4c06b84aa8b7b15a400f45b5852e01aa0c8c4b10c2a32e42da81911816055206fc56d0322030406f81308b7305ec64745b58962115c26e813102aa0f2402286fb1d4d169e05e85988b07131c1418d83032d0a0e14185a68727051c2d986a085b30bc414a830918020b640c78393032e188216cc2f1052a0c24600818f032e0f8467486250b820fbc2c182d88b4f09ec0cb8d3687c30bc41f08c10814f08ac06e8d4b050a171405340578982015a1e9c93106b22392002c00507a502060028080869b00141a64531800a14c22d1c0050dd1167e00286ba888f001422341ef800a07ba2b6c0050e5d073e00281ce85170014145455b800a19da03ec00500f9149e00286bc856f001415b4501800a1402042c005010909de00282768a3700146c544f1800a364a0cbc005032d04ee002813a89c300145cd44cf800a1fda25fc0051ab912ee0028c44895700146ab4495800a353a07ac00501e90afe00282be832300140c8427b800a09ea245c0051cbd030600280c0890b00147244027800a009a234c0051c7910f60028e42843b15bc10e43f38afe249a1f3c70303110f5e2ae8b36877f129c39243b3800a129c260835706ea) (ReplayFast.packedGroup 6 0x7140e081c704f202940ba857500161d941a7846905160c5c040417584f21cc412040a5847e071c13c82710c260c141858175014a098618584e704c106761748456814b067405280a684e309e4398823f04830704120426186fe00d2120c4710e4e0c140bf8e7d02ea0afc1208d65172d08fe13c82370bca1cc423840d386f6361c6b380d3196d022611f808904dd0966334874706110936126899f09ea2672126c9a11332264c4c889970b9e124c31485f081d33984074423d8b521afa11dc72f039d05fe05580bb033903ae0ec8034805b139c185402b805a00aa028c047053d002613c87b508e212a4004805101d6025c11984a90c2a115c27384db0b86110422180a7091605fa119c2c100ca0b2a0bfc577083a10340bf41e18b8e170c261417f84c20bcc18440eb856a03ac0bf833b069612aa0bfc2c10442046c1c184a9016218541e0857702fe09942f4809282ff02fc0f084db05fa11fa05fc87913da26cc05f81111a8903ae2548ca7095202c430a83c10aee08dc27383091d9a2754001c78d0006010205fc9ed06c22812017c0eb005d014613c87b508e212a400480b1058201440ec80970147115c24785c30b8e028c73d8beb017e0d7a028c0511a9a0c5c3368e7a82d30c74640405189521854028833b0696145c2554051895202c422986150582014414e86a10b8a0a3c13282cb0d121aec2bb807502fe05a41198239015602b40b0859913da28141b08319060d05fe25484e902fe131c2628277047901d617f86a680a30a5c023805100ea393c0e08765001605ca03ac04708a60e840e54051808e0a5c25480b108a61854160835105aa0854727823b046e08c40e087650126138408d8723091a0f5402884e90c360c22028c05100ea0bfc26e81670bce04b412c80cf0096372c6fe8ded049a07b413842d585820d440238453095218542bb81cb0b66074c1e48c650352046c391848d07aa0b542748617060e0d241be8cbd000636321a4cc4b0006300a183ce331c5a14e46f142d585fe0c0c26e81670bce04b412c804b1a92054c717845b14b1096663c82d5187a11f45db404b86fa37e46e38cf9196e351470d824b03da012a058c03f1afa025a004c471095218541a480b107da139c185830701d6096400440b18eb612a430a85a509ce0c2c18380eb04b20a1411683fb1bb60fc41f58e110a7202c22d2c2b51962139c0018d8086931d6c3c5834906ff384c633837f1c050d266a683171cf62f3405f829b1d42169219cc339069112ae16084ab0d420b2a3c5cc671c260df47044787950a28341cc82188f0704444f64781971a0444557477988021c460c08622853307ec46441b18a6a06c475785cb05310626172871103111dde4608ad102222f0a3bacaad13c207545d447738f6a2632351c6850d4519862aa8661154d15b62b68b4c81bf110c06f477196c6126c5b6476f91ae12744694107820e25420ebc1d70d611db66a08a928ed71764187476998d22a623b1c5fd18a9127e5a5849f16dd192621a84f6888b0174194844489ef173c2f8872d09de17f438f828709ed182e30582748c631924683849d17950ede1db86310c4905fe2e2808902fe18823b0cd79012e0d2c25546ab838212aa223c4471036071c3cd86ab1af20d2c25f40f981f212d225ec81b0903071c25e86ab0b920a3c07a848086930d2414d4347868e0b4a3aec1c706821e6a267c5f30ff20cec267475b807e0a7a3abc2890e251d5621a86828ea710cc31e4515913e2d546618b6089772b345648acb002a2ad21a4c5cb069110f61ab843c832712840c942f385e20bca244c4bb05a503f62e280fc85a71fe424442b98ff2145209ec023027901e62e7807882ff0b4c0bf40fb857203ea3a8c4410ea519ee2fe867a8cdf127c675420f834e083a2a4c5fd0a91168e2e8866e87170e2c2d144479036111a00ac5dd0029133e267829e8e8b245417188e88e5f23d41718920861f13bc18744bb8ff212ea187c433061e13da38cce271c620dec63f438f871e14144a78b6a8e030ff43bf8c5481fb172c07e86ce839f0ff462a41738bd2073a049c09302e51bee1a183350955075e19e8470839f073c0eb46e9836e208c28946c1893625a235ec901093a241235dc5cb0ea60d221c6c4370d050c063db830086930d2425f412b871a1aec3db81fb02551aee18081fb15ee126c57c4697902e127c55f46499a0e2e62180cb1b173902762f486490602193404e86208d032e2c08888aa8cff18042fe89208cfb18042fe8aee8cef268c17189908cb321bc4d189bb198626e21f9c3f3119919464ec8cc313ad03fe30980ff0b9904de172813708c5193e48e82e311e118ee44082e3112118a621986830e59183662e8bae8c0b248c17188f68993070c2644191832227122b6c49d16cd122603f80ed0392122221ec4c10cda1a642cb856c86430094190843c8c07155433081da868b07241a245ed84ca0da425f42758c0a183c13a45e388fe0c222dec4110846146c1b184c71b3212121f7c3ef07e2187a2d6c5d90bb62aea2d2c5cb0b8a1ddc3ed44ff89ea25f21d7c5c301090cde17b818f066e05f418485a50c49046630085fd137d03e62b5841901f20cfc38c81191dba13fc1d7459d8f722d1a1ebc3d71551162613d85b08ae315c46754583892633aa2b8c5db0bae2a722b3c61d0b05)) (q (ReplayFast.packedGroup 6 0x255424e896e829717fc3008ae680ef158c2c080770b5635a4012864a8077160401d861e825713b4072411391d2127447640f389da1a0a05bc0b705b503ae45a88af06de22c2072c5cf086a3122071c69b1705034e05d820d07c9033e3a68770819b1afc20b8576812f142c04b40b3962e2c0c3ac8b0c808f02cc463400b8016011c60a40c7893a2562062c777149207ec57e40bf8b86170419340a58b82029205ccb27159e2fb41448b2718e229ca059cadb02222f22035c28d097e067c03540b18ba21952052c5630f22152a051c51b090a097a04dc34d07de0e741e6408987fa29c4016838119f62602028c509004a0d340288591074a11d2028c5310b3e0d341d58591074a0142042c4930103251c2f8805f0e5a181c2ff860104fa2c42039c5ff0c022c5a035c5c900d612fa038c5ff0c022c4202fc5f119d61cb437b805e80df217c24e886280d70e8c0fe405f8c9e314429240518a12154a025cb2505c629ba022c0450abe157451b404596f2158451e403f8c6204ac1768300806b17242e285910c3e0fd42a9402f87ee2492016c00f19d500a62458d630c2635e200ac88703aa2282006cdd503da36ca005c7c90f7900260048001007e3ab4039806f0d4200340ca80e3019a0c22004c7b50002002423881990fc212b476c846f0be6056c0288d3d06721cf2004c00108de002c1a3800108de08cc00586bb053a11c42588d5b058234f41e483c50011002e000846f08e212c4119800b05a61d8428b8d3c8017000423784b108e206640aa8d5b04660b0469e800b008a0c6439e8ee70b7200541e58d1e802b11bc238829d0d421d0c2608178801712c403f80a70226002605180ea800309e400582c500020ecc058400184f200040048455046a09e40048029000200b42838014805b09e4004845500160b1423880290002106c62b8d1e80530024000800b04660b0413c802f09521c9414e86a10b8a0a3c35d8089042200a40f180b3095200b417e86710c4100b60b080708053099418b81de801300040058233058209e4004802f09521c94051845703c2110411a8035005200b2023c35d185100be00582c508e1002613c8009012d00b60ec823d1cf60c0c1fc84e88053105421384e709b6024a00ac8451a3d003e3978cfb0c9d00260058279058a0eca003c2ef029d000e43c8783136500060148001018a070c01a400184f200a406281c30002094c257832900160b140d381a5038206dc160802102360a3c2388453014a0a040d4855507820ee41e480090baa17c439687330dee1a1438386e9000e003c25d8723091a052c00a8d4d04d2000a00ac1f103ea075402f88ba8007000c17f84dd18da059c2f3802d025a017c02581531101003e22983a0800f0e8400a400184f2002c06282c50052070c0d381a50356070416080210236003c2258471099a12a430a80a303b2139c000800703b2026c01783cf00821e3401880c7010a02e40408c28800309e4062800b05820b1401481c308e212a405181d909b61c64273845703c2185435881a703560704010811b017e124c2f88001000f0ed40fe806a800307640d381a5004a003c3d8809b0aee192c0f385370002039418883e3008e30546018c2918b6001c62540c5801600a4012800f0955024e28d85e2808f034c1bd8818805300a40628034805303140148175008e002c0e5821504f208cc2348297058a0ca4160847108aa02941e58555046e15d42b48765069e024c004811b0a4e0c5c2ea85f10e5a1ccc37b87070dd205cc1a880150976056402083cf00060f5401882ff09ce137463685e702ce00b409680cf00be012c0798d6a82e709e40ba800b046600a402380c5014a0a5c0e585750eca05ca0bac27900160b04110811b00520b140628329046611c4052829d0d760674008804503be35340f181a302c20c0c0ba41df8b9217141328beb03be06820cec233053a1aec160822102360ca416284a504ca078c0ce81a3817e039424985f0833b0584181873d02eb0d2402f885c81cb1cb437b8555139a2fdc4e740158e661c1c39686f7002a2fdc2828a02802b27ec4ff89e9002a27f2062c02904f2002c19d834b0956145c052c82b04f101c610b8994805b30a41528c5a8053002c162802904f211c425480968053002c162827904660f4c0e482c1001a046c0e280430052112c23884cd0952185405184570b8607841a8802d00d614dc140803503b2139c26d861f0a86164421580c3010a020462d8c151806318c6258c61034601c2042cd4319e602e46c2408186f603146a28cf90172361a035c00b04f20b1423884a908ae170c16080a30c2a08cc2bb803503b21074206840b010900b60058279058a11c425482c1014608cc1e981c5039200b4140802f01d500b600582fd058209e416284710952028c22b81e10b8608cc1e981c9006a07640728620801300243b9400b8eb60a7c13c86c702ea011c005819d014a01aa005c00b04f215a4398808080170a7c005823f04f2210c254802d046a01aa016c23f108609e401683c3006908f60ec8bcd0b6100b61bf823d005908fe0058279108605d402384a90d8e0a6c0ce84bf0672185419d8576833b0194009417584f2210c254819c809f07ec02740a58676096a005c29f04f2020400581c70e6208dc18582611a9a139c3c58034810311ec238400b847e) (q (ReplayFast.packedGroup 6 0x14403380e1154e1ac4027406780ce02ee01480090026153c5c281c3036e02ea033c0130052002423280fd00a2153c0334051838600a414b85c50026167c10780fb0522122c004854f0b9215940f080510cd618541cb83a70af212641198949092607f44a385f10e6618d42d082690616061410b41fd86b607f2119c19b06163a043f8885c838700a41488009051e004c07a85c90a39013e027860f046504060e181008437250410d88e68477061417f8d2709a5089e43f8a6714a2285c3ab8a26843717c439686f7041706ec1ac8bff1309003e47c8b7b13aa06ec00741498dba05220f7c1bb036b23bc42b88ed11c606a666188ea833f0bfc73e8e6b0c4905261fe83f31396209c67540f98c9e052462a40cf84ae079413180f8810b01140678084833b082c46c8193893627220bdca1f14f228b434187031a0902f60dd80bc8007000c4d089c103f634a20bac3fd14e21dbc0d589ff140e278c18789ea82b309b42bd85a10e2a1c5c38586f30c5a3414545404f87fa31544a388e7122625140278770828b11940044117833e274a080c5010a7d017e0a58cea805300a414d403384da1d2a014c01b0052002414e805f006611b426084a1084213a40c9819b05fe065c31240b58b1a11b203ac19704f6045a019c01b00520a7402f80750b6611b4260858d006602242bb8145073e19cc1d786ce806700cc26085450a8202d4312821b05ee0512019c4a1098210b401985c305ee188a03ac01b00520a7402f81ef00ea11b2070caa70d6e124c2f887330e0e19fc67589470a4a1cbc1f9857b09ea14a40ea80e10aad03e60bf830880eb11dc00484c10942163436784910a2e159418f8089028a008c33a82cf1e020e5202fc0090d6221041948341067a1d042ea8555036e25242f8872d0dee144c4a04029853a00a402f807508da15fc4a440a593ee2b145ed8b1714ca2f740ea81fb1b6501d603a81dd08da06dc2bf80a50926067203ac009036e15ac11a8c2300ea05d407c40758012057c2b58c230a36124c2bf86df0e3601dc13485670c4617c42e0872d0e66203c34283290da201d412681f1020201744744101942a075452f40758da21a4c03a805d11a6240471c895280eb25b4113891880bf00a42368029053a06dc02f8075050202ac3b9898f11c2260c47c80bd924a09b40da40ab892629c40ac4081931634444c0407585360a740db802900be16cc040811b03ba22945c28449036e02ac2ea830d00ea002a040c493008a182c040405f80520a740db810f00be019c5c280bb817602ac43640bb96fe17742ef8abc811302ec05e82f70bd5019e3058aa70465017e087829d0386159430a805f0af2164c62c837900ce0c9430c85d5036e0224452898f015723e44708965124a2624487826d0512075408881f10d460ab2044c493007617c4399872b0c6a1a74055808910d502ae2d0826909c60c22044c49312c6248c46f890d0eae261a02fc5650cd6316462f83ab0156189426c83088077239c2af894680530a6c004829d036e119401d805f108a00a4007c6dd019e003c4528b7b16e623844c680890dea2ffa044c69d01122b145ed8b17176e0a242ef871281131b645518cc316b9003e36e83fd0926003c2c140298386072422c846902f600a202fc03b0012119414e81b70cc20404361805f109606a44c7405f87fa124c2f880890e5a017c37b838117fe05263608972820300ec330800908ca0a740db8101019e021406783fd005e1dcc5bd84ef0161040601d811d0012119414e80050292040208ec40103020472080c1c3039211a40808028829305241ed80bb017a0bdc2034233928e06ae24985f10e661c1c1fe820b0b0608ec29285571a0a038613688e280770a740048465032a1fec07081ab0075038614e87fb001211940ca81b70466091c30981b7008a033c0ee8085005e01cc11f832904a60c7c3258387072a02b407042538aa213ac0588b7a848f011412380cf9292033c4a04247808a02140178073047e0ca422b843112ca2dfc5518af316f60a242f0878484830bfc7358622847f01cc01780451cee260a042c045010908ce14e87fb001211940ca838b000a13f4033866b093217341cb85790c3217544a485f10e5a1b8c1198185061209a40fe823d8e96251a119c5f10e5a1b8c0fe8947042f17c439a86f10e96082c13688ef09a628cc25c8a3084170fcc2c185ff0c0226ea0fec1fd16e22d9c71d8b5a83fb157c473419f8abe26520cac66318b105d62c081c309fa19ac0ca819f02e900160e181c9000a0d0423840a5807602942e082f8832b02940ca86370b0a31620f5ccb50d621bec23841e3959a22f40888bbe82fb091c2ac853282f717040be817b020107862a8854b0b2631620efc5d3169d07663e087ee83832dcc5518b5d0cce2da203bc1eb007601dc0d5c5c10c6d06a647c898d13121d9c4c1411d823a189405d85a6834b18042fe8b3083472f8c5eb8bc1117e199c567405984160eac02c417d8c821c420bdc14902f605f4311419f874a16442a5419d928233ec4a2415987fa00b40ac8106814b158c2c080a5007616bc2e08d690c6d06562c0841b081e05d431b85c10a1e07fc30f417598b20eac05d84cb1e15029601d864b014905ce39c860c82cf132c3bd41598be233ec39686f70e762f6424e8ba882a72d2424e8b62829f) (ReplayFast.packedGroup 6 0x15e402688e11306033c487404d8036000c0b78c5704fe01442bc81b50ade01340008493035605d40bd85f10e6602b4191806b0386242a035c4930be21cac34e87330e0e18042e782890292027c035895082930a24249818701fa1d240a440ad892602b20e1c09f121105ee249801b18ae09fc0288579036a15bc00481c3039205ec191891d013613da0e4cc57036a09fc2b78afb15062bf407a857904dd070e5928b29150e17c4577873308321c1c31f85790e9106d613f856f0012071c0af8295078e14820d5c00302de09fc2b786df001105ee54085f10e661c1c577809f0f9e2c8a0b7c1ab02f602d400140478512075427a816f0d0615ec34f8047055905ee026817b08d906ae026846c82f705ec00080031c9e23fc4a28943033a251a0c4c4f50312058a0cece410d9a34120c3c7750d020ab20bdc8e102eb000408c8009009a000c2e784930be21cb439588d10aea3a74466817511ba236c469830f11a905d62ba84930be21cb42e781c7067e232c28f828909d603ec341811d886a279a07dc9e113b2277c4eb84370c7902d67278948809b00040018447009a02d42b78845003609fc02889830af2238455180cf931a03d44c440b58002013400181450b76033c08e89d5154622945bf81d50e12348a038c1d516fd013600184470002124c00d85bb028a01342b785fb04fe01442bc8071016a02b605680fb1216027c42940fb8be21ccc383809f0e92261207ac4ef05460f9a056c49315360a242f8872b0d3a02b205ac8db0be21ccc04f89d080e3247447d8ae91c821ccc395809f0db22c4c5848cc3112901462b780090c7e0144212865f09b21892026c0030002111c0a280cf0b7600241bb84930b9e112c0ed811d009a01c405a88d1128e23fc4a28e4109de1fa439687331ca61a0c3858707037a06e418983e91a0a2d5c21c8330816b124c2f887330e0e25fc48488db12fa34144c040718b76244a028c045001100d62e785f1138e273c39684330445000600180010ad202d4000800300e203ec01a8051130601e449287cd0a8e003c039897111c225ec4b28989121e263c25c84ed05121a0c37c81870d3e1b9416b816280a3000c0008071006a03d407e84930b9e17c43968051029213b40b38683120e241405d890282cf10d42198958829325d44af80bb12d501464a68901129601444a940fd92a225a44b980bb12b903ee03880010006315c16184b481eb01c400080e1922a246448d8917017712e4082409b886a2c12038c28100e2252203ec8ad001e2eac5c689e50f02168c0ea8639055901c603882810002124c04d80bb11fe0a2430085f10e5a01f42f8872d0b9e24f44a18435044501f614486010b9e25344a5807d12a502ee1408940815b25f44ae871310cd029657385ff0b9e17c439680a5086a1c7c2768aec814b17fc57e807d15e9026e1408912812f1cb437b8afd1dd63142038c003006b071c18a4001800615a439880010b76210401a8073001e02944c14035806a0a44001811b0b9617143448569108216ec3988493015a01c447f80970be21cac34e86d9013501c62498a810be21cac36c8070815b241c432825d04d6256a055c1d504d500d600185691082000c00085690e6200d4039800f130616ec052caf312f6243c2e88b69051225944c4886d086e13b4042c665198500d60018569006a002400d804f0b7623fc2dd84930e62021404b85f10e561a7436c80710137026c42e8cc31275026e144886312d61c4c4ac407180e22b9a04bc5f10e561b644e4808b90aa330c46a4085892617c4396872b0dee1a74042828910ca0974377895a810b3bac2fc407d886e088a038c91719862162028c4ed071900d600180010ad21cc42dd80351211013e03e8581008b0bd417b813f0c7d00d62fb872b0db22dac5b0895d1986219a014cb11160e330c44840018eba0002007c00f157a177456a400f8bbe17845e240038052004c001800f0d7611b2007c00308da00a4007804f0115003e0228003006a013c0074035808a000c0098009009e00a42e2828f05ba016401a807100a1011604280448117004c0338008810b000c0098009009e00a423680678b8a1d042518096808b011402784930006086c0a440518526019a022c00300520b740278045033a02144a081bb0bee1cac36c81b48007002402780290b961714344828f01fa119402882810afe084404580a51a6a0a4408d898f13060a3c10880790ee613bc00180bd012b287c53c85df02f5022e02780510afe39342aa8281001200a4232807901fa0a1c055849307fa17dc396872b02ea022c0dd8113035629ec525830f14ad022e24983fd020e01ac0d58ba480a301444a4407185220a5c08d8983114a275403881bb147d01c63848d1a80a300a407e804f00a2124c004846500f20a1c46883fd0be21cb439586f700e2082c51988090c5e13bc387407187fa2d1c035c969086a18bc27f897e80a3124c004802908ca03f4027828705ba0142033c2910b8a172c14f85b503ba0c340454051808a01e4305805100ce017c2f886070e8a149439684ed0e9a1c7c0dd84350866293a033c0450c9e01c467540518c1601141f9805e809f00a4148828f0b8a0024009854f01ea070c14b81c90916167c17a82f7009e043c23b806b02ce02b404a809a809f02ec01480090026153c148828f01ea)))) (q (q (ReplayFast.packedGroup 6 0x16841368a2081e328842af8af081c312f400440d5936a180403b81170efe033e62a82e3132902b66a8899481031224258800480d700240008d3d0aca15ac232806b02a61db42b68081033a34fc5a5408183662712035c0010012119469e856507fa124c2b585730aaa01ac04080ad018f31541718a38817b29d405ac2e318a902b605a80ad04ce283c550857b006502b60ea80ad033a351c0bb40b595262d340ce8b4a815b0a247208ceb0e560b8c34e8a55055a044444140819a7a15542b285730ad601ac5768a8115de0674578407b8dc612b40cc8a2b165e2c4c13685b701e21a3a037caff16020674541406b87fa173c4da8067134a27144ca89d105120474171847280cf26741718582806f122426782d3052e084a017c2f51b31007e5158a2514521924511401788be33ba001c9d90cde27ba000c0010006005c2c3832d00a1005e001802f002e1e4c4a44017806e00bc0018001109601cc03387cd124a005c304897112f625944878957003e12e414485e1031a26344c184ef0bde1c7c348832f0db61bb436b86e708c6330c35984d108a21c1407b816501a9005e0008003005e00dc0338925031a01e44c1801f02fa263c3e6801f131a13bc039884b0bd225242ba806b0c221abc35682510af2187c31084b705ca005c4878539021501ae5db8ac505121c3200fc5e90ad2163c00f801d0c420fd40ff4067805e000c2dd8948806f00bc05a8002805f0004001818d005e01ac3c981db006e019c03788ff0bb6250403d8081127210cc49d407b95ca2b8c2f8872b0e5a181c2e7830f15dd01be35b806f0ec62a7a037c5db0cfa33aa035c0010006063401b8067005e03f40358907120a240c05d890080d70ff42e785db0be21cac36c80e1051201ec31784ef12ee21a44b08cc312d900be000802f000500de000800900d60d5c2de803680d7000c000806b031a019c727894100de01ec47f80818b9e176c2f8894507121cb203dc167129610dc4a6406f9c9e2b942ec85f10e5a1cac2ec83fd0b9e2bbc1878ae280d7393c2f485030ad2163c00e801f0b1a339403d812e80cf000c0008447028a019c0f5802f00ce06dc65a84a30c0602040db802f0b762504035890b07a2240a035c1b70bb60b9c19480a680cf00bc30185bb028a019c2d685f10e561b6447f897910d625bc661896280cf23444a088ff127617642f8872b0db2019c42e8cc31279019e2ec85f10e561b6434e87330c6a02344b38111086e118c25b86990c9a15e417285a10e9e0a9c58e81e919f50166277838c805f140c2b4858f0a9a06b40c540038002002400980030dd61a942c38183035d00b61a285ec800700b4001846c805b00040168013001216f401b802f00b223843b9898f130602f447c40598002004c00485bd006e00bc0878948806f1304167819b06c500be000802d000617a401780590c420b9401b876f0d7a041c089839b00de0a2463d8d2b0d0204440634037805a0ff400180370c9e1d141f9872f00ce17642ed890280cf173c2f887890e5a1cac18788ea806f00b401b4059805a00bc5388013000219b400185790b2e016401b864f07e61cbc302813300ce1874179867311cd019e336864d098e03042fb819b06661cca02cc76f0d7a044c0a785db006500de53881ce805f00b4000866d0026000c2f4810f154e00bc2bc859700b219343bc84c704ea030401b819b0c0a0c2413483730e96002c2ec85db11110166017800909f616f433685e90c3a13c42748613099214643a381a10d8900de009802f0b2e15e4336810f154e0ff42f4864d0ef2131c060819b061209a41b9800b06a6228a017c4fb0cda17a4310852d09e2132412c402d80060004010846c804b163c281806a804317a42c78621003a140c00980090cda13c42608021004a0da412c83dc8043140c2f4879700b2082401b80210891000e00080030dd61a942c38013030606bc0044003805a000c0d2802f00022e040a280090026019c04189831096238447c877300db13bc0dd80b0805b00042f48009002600b4352858705ee0bd409f85b105fa09ec1ef836b036100b600081450006002400980670bd201b404180cf0af2187c31082e505ee132c1b580f9015a17c439586d9005902b62ec8902805b02b408c802c81f3176c0678579015a29c42f8872d0e561bdc34e86d9005a0a2415481cd0a6a13ac2e48eeb0a2100b60568a7107320ff40f7802c819f02b406780f90232176455985ad1562284c55c8133093607ec2a441198be21cb408c88e30f120e0208cc05311c503e65448787150d033e2ed80ad0be21cb439586d9019e176c07c811909360e043c488ec8233014c42b81a911d903e638585db0b9e03e41c084ef0f1214ec341847914b503e602988ee819f0e642ed83fd14e200b40dd891710f623bc6618a24815b29c407380f8810717a43a081ea80db000400185e907e601b42bc862105ca233446585db051217c439686a9059a0a6446e406d919600040a280030012004c0338a7107e6046446d85db19de17c4468872d0e1623340eb838111b213bc29e849b03f6266a033c34104862d143098004800700040a285e90a06163c04180030012187c31082f700ce132c035c36b07ea0dc41ee406780ce0502026ce411359000e2b284050576090c03640018006000400d816f18ae15bc13f81b500a2) (q (ReplayFast.packedGroup 6 0x44027c02f009b0244060401180221a3c5ea8b11002f29745e8862d17a500465d08ba313ba06745d2400d801200340178011065a1a942c382f7021900460088001002e003401285cf001200741fe85f70e5a1cac026804f153e2a4c3b58a94809f17dc39586d90e5a0ff42ed804f00b201845ac864916a101862e7830f020a12e45b2405991362d046618b42809f176c1fe85cf15d2013c5a9830f16dd013e5c38b8f00b22e72026c5f70e561b6454d85150091009601785e900121fe425880a1057200742bb80a70df60d7c1e5815b070a09042ca852e803b17a42c7801d0c4200940ff40498bb602345dc8b19179617c408884370e561cdc36c8136806b01344fc88750e561b64030400d8002005c0358035001a004405284930012006c2f887350de21cac36c869d0e5a1bdc399877f0b9e028c02480970c020a2402980ad00ce15bc62b804f04fe061c5ff809f036e15e4122804502a2197a04bcae7111a330c57240498da2173c0148289016a05cc32e80970d0622bc5dd84f503aa058c5de82ad05ca048402440b591522e446618b888147026c57486010512028a04dc029011f0a24047406b806a005c0068011029601ac04d80a595322a4c54a80bb152d026e24985f10e5a1cac34e809b0512028c05280ad851202b45ab812b16a102b62e78433020a1a0c25c84ed16c5029644d8b410db21a740888cc3055a07545c940a381462db40958b5e8147229c5c389db0ddd026e2498a9b0512023c5a38b55012f041425c8bd10e2622c2047cbb917c21c4c45a407f89263154171863b044e01de52e8cc314a501ae24985f10e561b645788a8100522b9c0528ae5050e025c05d8ae8805300a458c40358022003400b814b136a269414489a5092617c439586d9139621c403080350ca101864f88cc313d100360088017000212c4050800d0ade0cdc01e80191d4e036c66d8043808601fa01ec5b30441003600482b9014215542588493003600f42b480a70652142c14e81b706a208dc11883cb0722056c2f882ff0e5a1bdc1c7851315d627340e78c6d058e0034630403d892617c4396872b0dee1a7436c803d00c201ac113809b141d01ae300849305c631543b8876903aa0d6414482ad113e253c0888bb880c318040678193139500f624985f10e561b6439686f7007a28845408061005232ac5764061963206ec2fc403d8cb226f2008c0170012000469e87e1028a004401785bd0cda0dd42638495004215dc2c385888023000469e84ad0332004401e816b13a6017e09883cb047201a40b086271dcd00f60008017028a004402f80090fc2124c2568d3d0332173c01e8421066e1c941ba84b7098a156c17285f10e5a1cac371869d00c201ac3478a970512058c15588b302222ec2035c6a90dee01ac0338a1080d70b8c0358267049e2aa2035c28902c60aac06282cc80c3271434789c8807b000400884ad0332356c0aa803d029a002c451405f892612b4578872515de17c439686f7136a2bac127801e802300043f08d3d033200242cd80110ad20224098808f04723b9c17a80a28023005c00081451a7a1554008860100be1db405a857080bf018424985cf1c821cb437b805f00ce28e451b8a3309da1d52033ca471486292440480f280bf0b8c02f815306b21672030c493132a0b8c4d285cf0be2017c39681530b3a13b40308683089a2712008ca810b3626d42bb8a210b361f842498555033209b401985b70af20ffc1ba8181098a131c6ad8069002236240f280c101ba36ec6988d7b02d207540928892802313142e0861b1dce08ac39e8011055d005e0048001002e17a40c684fb068a00dc009807502ba00b455383fd0b9a0c8401c80670bee1cac36c806b00ee176c233870080ef1dfc5538d51147901ae58a8a89163e225c6618b0a80cf002400b84fb000217a40c68345002600b42e68321007201ac2bc815d00ea2a9c01b806700ee02b438080b585c6283a056c5db1c8200cc39586d9146a026e519887d198628c203bca810bb600cc510406b8bd21a64310852b0306125a033c77f07fa26d405685db0cee1c0201cc5cd006e34f407f8448802f002400d8481007201ac000801b01021dfc0338075154e01dc04d8a7715a60b8c00b409b8bae026c171846714f6292c32d8a6281372a9c1fe877f19d501de00d807500ce2bc203ac00902be08d42b5854f1846322c66e8075020202640c7813480cf0ff43bf859b154e01dc03380c70b362a9c3bf809b141e067451d409b8bae1d7a033c067019626444cb899b0cb6267a03bc9b500df2bb4540819d15dd01760378afc807301ac000801b0102038402e800906ee01dc06a809b007218043bf80b51472283c5198a350bae3904337872d0e561b44371869d01e20b240b140f18aca13f421a8483088a0e5c0f040b58c0202d202ec00100120ddc035801b0102038403b80d5013600e4555877f0ebe28ba01cc77f01e203e45508b7d0512176c07881d51d4a1cb4395869d055a1b5436885db0efe173c5b3881d01ee10d462e805d0d0600e415940f98b9e157c16f85d7141e1f143e38a330512075472084350e5a1cac15e86d10d061a7422782ad007203dc15940f1969a157c517409b81aa01dc0788aed00ee1dfc571809b01f22c5458580bb163d03e6752872d0e661b4431a844f0652107c0ca866b0af2) (ReplayFast.packedGroup 6 0x32fc5ba4011811e2b1a007c0010006129c30a85650cfa0004009800d0102000c25386150aca01d42aa800f002200642728201093e067415040198032160c23382e3051229dc53d8a4b0ea6295a00cc00f092617c4395869d18aa0b8c00c8a0f18aa0b8c0ce8a388033124c50d8883017a1d5c52a4011892617c4395869d0e661c1c02e806f15122cac58f8b0b112e2cbc0ea87cf020a04442bc84b70d1a0a9a007c191136a160c171824c801b000c00084c1001a0022001c00300120004007836d096606fc72e86790026004400c803f0f9a01e411285e90a462e04039801b003e008401484ef005a007450f8a6b14ca221452c8289004900b64d989a105120b8c0fd8c71185e19ea014c225170223145048bdd109e213453e8be517ea10d417181bb04da0ac4369868b01621c8434a8715065e0cac08184f3080607e42d0862b0af9007e1128b33113227045908b03162e28b459881bb049e09b410c86fd0dfe15e436b86f10d0e1a6462e81f5096e049c269401b97022c9c5008a7301722fbc171826d05ca1abc35a8620803300bc006866d098e0132008c0030002003c72e84b30cf20db45c081bf00e600a403c8011044a006c00c8021005a13bc018803914fe2f7c56d8bf3003e093a01cc4ef00e600745328435012900c64d08a0b0ece2812016cb8117e22b645ee8a7d0512177c21a82e30f0900865c089e5149a2eb400ec2e300d900665c089c1003228b200dcb8114022fa45398bed02b22fba008c001001e397400984b30cf20db4004800d011213140088d8900990046000800f037e002472e800d098a105c72d85c51ab60f2403483951e2e077414e400f8002003c0088003003a038400d802100e62bcc0708079169e2a8c5b48b7316f62e0c4528289086a13bc5ae80258bc20212010c4f90049006e0008003001e004400e80e10012006c010801b13aa00b42b7827f16fe2a8c5bd8b8301ea15e4022863f0c4a197c2098e6a805b2754579807900e62dfc5518b69170a2d3c5c1871d0af607541448cba8043038c10a8009089612c405080a7114a0ca42858343066a275414e86ab16f606dc1a882370796009c1c88513079e010407786ff00621a1c08486570c8e021c02d80c903e900760078009003a000400885690142038403c800300e627545798b7f15462da45a78b7b114a13b414481d50bbe10d42df86390e120ab200fc5df051210d475d401996662cb40ac8b308023003c0008013002211b200bc73f08ba046a008c4b1010200f400c801101523a9c0b64011813231d4021400f8006002400087e1001e2754008802f0cda16f424a84c706e900460008d3d095a066402f400f80062a8c0008009001a131c26287e1001e159c13d877c801f00040018199095a00243f08145001a12dc00f80111a7a01cc00b857703be003c2f484fb068a00b42e683210071003e3e6800f169e0084023804909ea1a0c3818d05170901265e287591185011e4628759178d00860078bdb008e2f7200bc001000606642568009028a003425b801f051200443e68d3d00e615940108079002e01f44528049037629943ac8a5880931f345c280490eb22d72024cbb707622f6a00fc0b31131005e45f8bd7174e1d645e0401193ca21e44fb875913d900363f0819906ea16f421184210822024c1798ee70c4a164c142400380020034259867907fa06fc1b68e5d14e200240088003002e007c01f86970bee315439686f700920b8c50d8a15142210d437084f6809328341278a86807f000402c8028803f26c44d589a90cee126c321401789660664232841704ce0dd42fb8d11096e1cb437180170376269c34789a8802f28543478a1080070044000800d096619e41fe81bf06da39745388009002e012402c8003003e00fc27782890bb629c42e783770bee3444396872b037606f40dc86f70e161a0c34e850507d21b5421d8a43061e293a01fc5db060233ac2f882e30e5629a453088830db2330c52a401f8006176c538803f14e2345c00f403f86022bfc58e889516262cbc51585f10bea09b401981bb0e6615e4342869903ea12dc09386528007176c1fe8a710b9e17c4396804f0512018427786830006265c072899a80071c2c1fe82e300a6000c23c803e80c30c04029899e809f26dc4df864913750126000800d0052005c23640299cb639740df84b300121d4419e803d08ae00642e183c5077a01a406f839502aa0ea41d6861e802f00040068e5d0026002420b8375098a131c0278001001a12cc33c836d0012105c0cc84650bee1cac36c869d0e5a1b8c1ba84b70bb6004472d8e5d037e173c00b802900921a3c6ad83c900d20e541aa846117622ed40ce8bb280930a2437b8067049e061a014c6f714e2017400f824f00f5005e00b828901f61a3c08e89f30c7a27d200bc9b70d1e26ea008c001001a12cc33c83fd037e0db472e8a71001200445428a1905c6005c4238c54802f11941eb8c548023000400684b30cf206fc1b68e5d00260024008801700b218c42fb872b0db229c40148049039e18ec171807680b317a472d8e5d037e12cc00482b9067a00f422b8019077a037c0aa82ff04821654310403594da0b8c59140178bb60ff453880350bee1cb4395870b0d3a1b6404d802900fe126c00b8bd4802312cc0cc8465082e0dd42fb84b7098a131c39686e30e16))) (q (ReplayFast.packedGroup 5 0x4c32984d5025a102436486cb0c8a18cc00a81f503e6092413940158852321400a8123190d00560f6827304963272009cb6b013e2dba007c9c913960dbc4e340058c2a0a346a58203040e0bc47418065000a3c6425a8e7d06ca050c24380d7080d00160b88731108239f40cf83e10bd21662001c00500020a346a5801105e21ae400180af04aa02a40d38e83025211b400985651082003c00c4013839610bc1c9400f80020bc41468d4b0022001435c8003015e17dc39586d90e661a1404e849308da09540548c8918d614dc74082690e5206dc741873f00120ddc2868565068221042658ce909be15e4007801703e207d400a802b024e07640928cc907b2036466240038002015c1468d4b0022001435c82f10026000c26b8f0a8027000402b828d1a96004400286b904d23a0c12a8c8901520e4c0a381e709fa008c2e683870baa10142bc8949007608f2002c00105e20c240008011002639f40b8828d1d06352c032846d0036132c243842f000a074a00dc0010022004c23682f1051a352c0d3817f041a02bc0c28e830252304431284df0baa15e40bc800f00330704452400f8bee1cac39a86d90de2005c00c800f146a1acc518400f801e2dc43598b5a80332d9c0078a32802f272446c808b1195004e178828d09c6137430a80b7076d00463508000801f157c019400d82ae2ffa005c28d00162122001c28d046a1c940018e87034e002e069839280070a3417083e50725000600580030f260004001800b06da00340048477001e075c236400f898203341ba400d80160154001400b801e000400184a70016003409e800908da1fe40538343066a1aac013400f800600041ab800f087a16f4004400f80060d5c260800b001a0004004819906ea108c2088092801b000400185690f45002e00580030002003c0068003028a020a007c0010006002c2f48037001b11b41ab846f0b7a10f2005c011001e002c000800300260024006846d094e005c21f86b108d6142c1a1833507220a741a8801900e22a8a00ccdcb1a46339c62d80d10246018a008c00b13a9003e0008013001a0204236400b801a11b4000800300320efc2498139027a047c00784a70c2a15540098009001a0ae4358832919b6142c1c885f102520a7439687330e561cd40db874106a21bdc35487070d3a1bc428989cd0036004454d82890016183c1688a3703f62dda005c0e70b0618ec02580350016062430b823a80372a144488b0701562c8a00cc00f0002000c25386150aaa004c004800d08da124c2538017087e1ac428585f1053a1cb439981b706a21bdc34286e9139a00645f38acd03c62a9200cca371536) (q (ReplayFast.packedGroup 3 0xc17882fb1a96019477382830456356a001c0010006001472785bb08d900163508005051a352c0d3800708d9002e1dd84de800f043c14080570015001600487fb08ca002419e828d0d42001c08a400380020a346a582f100ca000c00881c5046208a40e8830902e20014028858b032e0c6c236800100ca000c00881c7038a0a346a58231045207441788309000a05c402881970186162c18d80e91d06002410e82eb0af2166c0c28615045e06dc103873f025206b40fb83770bf60f840a385d500460eb424c800f0346070400688c4801f17c439987350e0e1bc400780eb013e21dc48587491181003e3428215001e) (ReplayFast.packedGroup 2 0x3da86c700020a3403280091a960bc400182fb1a5a001410f8203040a0adc09d8367000e0f8416c828d1d06002400580bf066a11b2003cd3d045a3b9a002c001051a000c1788d2d05f6352c00283e10b8611b4004828d00ca020414e80ed0686074a002c001051a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20997 : (runProg 6 (evenMask 217) (s20997,get4 s20997 0) p20997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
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
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h74 h76 h84 h90 h94 h96 h107 h108 h116 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s20997 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4470 u38 38),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1049,(R Z5181 u84 84),Z1049,Z1049⟩,⟨Z2035,Z6725,Z2035,Z2035⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4778 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1224,(R Z5420 u38 38),Z1224,Z1224⟩,⟨Z2318,(R (R Z6883 u52 52) u116 116),Z2318,Z2318⟩,Z3505⟩,⟨⟨(R Z436 u74 74),(R Z4956 u14 14),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u96 Z1640 96),Z5548,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 Z2542 121),(R (R (R Z7170 u52 52) u74 74) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3784⟩,⟨⟨(R u71 Z749 71),(R Z5044 u14 14),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5747 u38 38),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u127 Z2853 127),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R Z4076 u14 14)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4554 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1084,(R Z5224 u38 38),Z1084,Z1084⟩,⟨Z2073,Z6757,Z2073,Z2073⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7785 u52 52) u116 116),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4854 u38 38) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1341,(R Z5461 u38 38),Z1341,Z1341⟩,⟨(R u126 Z2377 126),(R (R Z6969 u52 52) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3575⟩,⟨⟨Z547,(R Z4975 u14 14),Z547,Z547⟩,⟨(R u65 Z1700 65),Z5570,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7224,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3837⟩,⟨⟨(R u1 Z817 1),(R Z5071 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1900,Z5774,Z1900,Z1900⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z7520 u52 52) u116 116),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R Z4116 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4668,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1126 u94 94),(R Z5268 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2117 121),Z6780,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3357⟩,⟨⟨(R u71 Z333 71),(R Z4894 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5482,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u127 Z2430 127),(R Z7042 u74 74),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3661⟩,⟨⟨Z641,(R (R Z5006 u14 14) u38 38),Z641,Z641⟩,⟨Z1752,(R (R Z5708 u38 38) u107 107),Z1752,Z1752⟩,⟨Z2748,Z7269,Z2748,Z2748⟩,Z3875⟩,⟨⟨(R u90 Z895 90),(R Z5113 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1962,(R Z5805 u107 107),Z1962,Z1962⟩,⟨(R u121 Z2955 121),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4200⟩⟩,⟨⟨⟨Z162,(R (R (R Z4742 u14 14) u76 76) u107 107),Z162,Z162⟩,⟨(R u71 Z1171 71),Z5288,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2210 u44 44),(R (R Z6827 u52 52) u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3428⟩,⟨⟨(R u71 Z365 71),(R (R Z4919 u14 14) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5528,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 Z2491 108),(R (R (R Z7080 u52 52) u74 74) u116 116),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3733⟩,⟨⟨(R u7 Z713 7),(R (R Z5025 u14 14) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1773,(R Z5726 u38 38),Z1773,Z1773⟩,⟨(R u62 Z2790 62),(R Z7356 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R Z966 u84 84),(R Z5153 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),Z5838,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),Z7667,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4498,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1062,(R Z5188 u84 84),Z1062,Z1062⟩,⟨(R Z2053 u38 38),(R Z6737 u74 74),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u62 Z3190 62),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4804 u76 76) u107 107),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u57 Z1248 57),Z5428,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2330,Z6909,Z2330,Z2330⟩,Z3517⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R Z4960 u14 14),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5555 u107 107),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u121 Z2550 121),Z7185,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3801⟩,⟨⟨(R Z780 u14 14),(R Z5049 u14 14),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1851,(R Z5755 u107 107),Z1851,Z1851⟩,⟨Z2857,Z7474,Z2857,Z2857⟩,(R Z4084 u14 14)⟩⟩,⟨⟨⟨Z35,Z4582,Z35,Z35⟩,⟨Z1103,Z5229,Z1103,Z1103⟩,⟨Z2078,(R (R Z6762 u52 52) u116 116),Z2078,Z2078⟩,⟨Z3318,Z7818,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z320 71),(R Z4862 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),Z5467,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2386 126),Z6983,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3591⟩,⟨⟨Z599,(R (R Z4993 u14 14) u107 107),Z599,Z599⟩,⟨Z1712,Z5577,Z1712,Z1712⟩,⟨(R Z2635 u52 52),(R (R Z7236 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3854⟩,⟨⟨(R u65 Z845 65),(R Z5094 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,Z5779,Z1919,Z1919⟩,⟨Z2920,Z7533,Z2920,Z2920⟩,(R (R Z4146 u38 38) u84 84)⟩⟩,⟨⟨⟨Z88,Z4700,Z88,Z88⟩,⟨(R u7 Z1135 7),Z5272,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2131 u107 107),Z6790,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3378⟩,⟨⟨(R u7 Z337 7),(R (R Z4904 u14 14) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1450,Z5494,Z1450,Z1450⟩,⟨(R u127 Z2441 127),(R Z7047 u74 74),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3690⟩,⟨⟨Z649,(R (R Z5010 u14 14) u38 38),Z649,Z649⟩,⟨Z1756,(R Z5712 u38 38),Z1756,Z1756⟩,⟨Z2761,(R (R Z7285 u52 52) u116 116),Z2761,Z2761⟩,Z3879⟩,⟨⟨(R u90 Z910 90),(R (R Z5140 u38 38) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1969,(R Z5814 u107 107),Z1969,Z1969⟩,⟨(R u121 Z2962 121),(R (R Z7621 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4212 u38 38)⟩⟩,⟨⟨⟨Z166,(R (R Z4747 u14 14) u76 76),Z166,Z166⟩,⟨Z1182,Z5294,Z1182,Z1182⟩,⟨(R u108 Z2285 108),(R Z6847 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3446⟩,⟨⟨(R u71 Z369 71),(R Z4927 u14 14),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5535 u38 38),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R Z2504 u128 128),(R Z7112 u74 74),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3750⟩,⟨⟨(R u7 Z720 7),(R Z5030 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1794,(R Z5730 u38 38),Z1794,Z1794⟩,⟨(R u126 Z2807 126),(R (R Z7386 u52 52) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4026 u76 76)⟩,⟨⟨Z971,(R (R Z5159 u84 84) u107 107),Z971,Z971⟩,⟨(R u7 Z1997 7),Z5855,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7676 u52 52) u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4514 u38 38),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1074,Z5212,Z1074,Z1074⟩,⟨Z2061,(R Z6743 u74 74),Z2061,Z2061⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R (R Z7757 u28 28) u52 52) u116 116),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z288,(R Z4820 u76 76),Z288,Z288⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5450,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2342 u125 125),Z6926,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3524⟩,⟨⟨Z503,(R Z4967 u14 14),Z503,Z503⟩,⟨(R u1 Z1666 1),Z5560,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2582 u52 52),Z7196,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3820⟩,⟨⟨Z788,(R Z5058 u84 84),Z788,Z788⟩,⟨(R u108 Z1859 108),Z5762,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u127 Z2865 127),Z7494,(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4092 u14 14)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4614 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1109,(R (R Z5259 u38 38) u107 107),Z1109,Z1109⟩,⟨Z2083,(R Z6769 u28 28),Z2083,Z2083⟩,⟨Z3322,(R (R Z7830 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z325 71),(R Z4877 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,(R Z5473 u107 107),Z1372,Z1372⟩,⟨(R u126 Z2393 126),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3610⟩,⟨⟨(R Z623 u14 14),(R Z4997 u14 14),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1734 u38 38),Z5582,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2663 u116 116),(R (R Z7246 u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3861⟩,⟨⟨(R u65 Z853 65),(R Z5099 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,(R Z5791 u107 107),Z1951,Z1951⟩,⟨(R (R Z2929 u116 116) u128 128),Z7572,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4716,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5278 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2159 u44 44),Z6800,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3385⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4910 u14 14) u38 38) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1472,Z5499,Z1472,Z1472⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z7061 u74 74),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3708⟩,⟨⟨Z693,(R Z5015 u14 14),Z693,Z693⟩,⟨Z1762,(R (R Z5717 u38 38) u107 107),Z1762,Z1762⟩,⟨(R Z2770 u125 125),Z7314,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R (R Z3974 u14 14) u76 76)⟩,⟨⟨Z919,(R (R Z5144 u38 38) u84 84),Z919,Z919⟩,⟨Z1974,Z5823,Z1974,Z1974⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7633 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4322⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4757 u38 38) u76 76) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1203 u32 32),Z5300,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z6863,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,Z3471⟩,⟨⟨(R u1 Z389 1),(R Z4931 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u127 (R u96 Z1583 96) 127),(R Z5539 u38 38),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R u57 Z2515 57),(R Z7139 u74 74),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3762⟩,⟨⟨(R u71 Z733 71),(R Z5034 u14 14),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1815 u107 107),(R Z5735 u38 38),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2815 126),(R (R Z7409 u52 52) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4050 u14 14) u84 84)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5166 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2013 71),Z5864,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7691 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,Z4384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4532 u38 38),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1078,Z5216,Z1078,Z1078⟩,⟨Z2068,Z6752,Z2068,Z2068⟩,⟨(R u127 Z3255 127),Z7776,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z296,(R Z4824 u76 76),Z296,Z296⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5457 u38 38),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2348,Z6953,Z2348,Z2348⟩,Z3545⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4971 u14 14),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1692 65),Z5566,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7204,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3829⟩,⟨⟨(R u96 Z800 96),(R (R Z5064 u84 84) u107 107),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R Z1893 u38 38),Z5768,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2874,Z7503,Z2874,Z2874⟩,(R Z4106 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4654,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1118,(R Z5263 u38 38),Z1118,Z1118⟩,⟨(R u57 Z2099 57),Z6774,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3339⟩,⟨⟨(R u71 Z329 71),(R Z4886 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1379,(R Z5477 u107 107),Z1379,Z1379⟩,⟨Z2402,Z7022,Z2402,Z2402⟩,Z3632⟩,⟨⟨Z629,(R (R Z5002 u14 14) u38 38),Z629,Z629⟩,⟨Z1743,Z5682,Z1743,Z1743⟩,⟨Z2735,(R Z7254 u28 28),Z2735,Z2735⟩,Z3866⟩,⟨⟨Z868,(R (R Z5106 u84 84) u107 107),Z868,Z868⟩,⟨Z1956,(R Z5796 u107 107),Z1956,Z1956⟩,⟨(R u57 Z2942 57),Z7582,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4180 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4737 u14 14) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5283 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2204,Z6812,Z2204,Z2204⟩,Z3422⟩,⟨⟨(R u71 Z361 71),(R (R Z4914 u14 14) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1490,Z5504,Z1490,Z1490⟩,⟨Z2484,(R (R (R Z7066 u52 52) u74 74) u116 116),Z2484,Z2484⟩,Z3716⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z5021 u14 14) u107 107),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1767,(R (R Z5721 u38 38) u107 107),Z1767,Z1767⟩,⟨(R u62 Z2777 62),(R Z7333 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4002 u76 76)⟩,⟨⟨Z938,(R Z5149 u84 84),Z938,Z938⟩,⟨(R u7 Z1981 7),Z5828,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),(R Z7647 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4766 u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1212,Z5305,Z1212,Z1212⟩,⟨Z2300,(R (R Z6872 u52 52) u116 116),Z2300,Z2300⟩,Z3498⟩,⟨⟨(R u65 Z424 65),(R Z4935 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u127 Z1594 127),Z5544,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2522 57),(R (R (R Z7156 u52 52) u74 74) u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3778⟩,⟨⟨(R u71 Z742 71),(R Z5039 u14 14),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,(R Z5740 u38 38),Z1819,Z1819⟩,⟨Z2825,Z7428,Z2825,Z2825⟩,(R Z4062 u14 14)⟩,⟨⟨Z1025,(R Z5172 u84 84),Z1025,Z1025⟩,⟨(R u71 Z2021 71),(R Z6255 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u108 Z3107 108),(R (R Z7716 u52 52) u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4400⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4486,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1051,(R Z5183 u84 84),Z1051,Z1051⟩,⟨Z2038,(R (R Z6729 u52 52) u116 116),Z2038,Z2038⟩,⟨(R u62 Z3181 62),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4780 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 Z1228 96),Z5421,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2320,(R Z6895 u74 74),Z2320,Z2320⟩,Z3509⟩,⟨⟨Z444,(R (R Z4957 u14 14) u107 107),Z444,Z444⟩,⟨(R u96 Z1649 96),Z5549,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 Z2544 121),Z7176,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3786⟩,⟨⟨(R u71 Z751 71),(R Z5045 u14 14),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1845,(R Z5748 u38 38),Z1845,Z1845⟩,⟨Z2854,Z7455,Z2854,Z2854⟩,(R (R Z4078 u14 14) u38 38)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4556 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1087,Z5225,Z1087,Z1087⟩,⟨Z2074,Z6758,Z2074,Z2074⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7801 u52 52) u116 116),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4856 u38 38) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1353,(R Z5462 u38 38),Z1353,Z1353⟩,⟨(R u126 Z2380 126),Z6976,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3577⟩,⟨⟨Z548,(R Z4976 u14 14),Z548,Z548⟩,⟨(R u65 Z1703 65),Z5572,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R (R Z7225 u52 52) u116 116),Z2613,Z2613⟩,Z3839⟩,⟨⟨(R u1 Z823 1),(R Z5088 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1903,Z5775,Z1903,Z1903⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7523 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4676,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),Z5269,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2119 121),Z6782,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3372⟩,⟨⟨Z334,(R Z4896 u76 76),Z334,Z334⟩,⟨(R u90 Z1424 90),Z5484,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2431,(R (R Z7043 u28 28) u74 74),Z2431,Z2431⟩,Z3663⟩,⟨⟨Z644,(R (R Z5007 u14 14) u38 38),Z644,Z644⟩,⟨Z1753,(R Z5709 u38 38),Z1753,Z1753⟩,⟨Z2749,(R (R Z7270 u52 52) u116 116),Z2749,Z2749⟩,Z3876⟩,⟨⟨(R u90 Z899 90),(R Z5130 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1963,(R Z5807 u107 107),Z1963,Z1963⟩,⟨(R u121 Z2956 121),Z7599,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4206⟩⟩,⟨⟨⟨Z163,(R (R Z4743 u14 14) u76 76),Z163,Z163⟩,⟨(R u71 Z1172 71),Z5289,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2212 u44 44),(R (R Z6837 u52 52) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3441⟩,⟨⟨(R u71 Z366 71),(R Z4922 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1509 62),(R Z5532 u38 38),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u108 Z2493 108),(R Z7089 u74 74),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3735⟩,⟨⟨(R u7 Z714 7),(R (R Z5026 u14 14) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1777,(R Z5727 u38 38),Z1777,Z1777⟩,⟨(R u126 Z2800 126),Z7364,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4018 u76 76)⟩,⟨⟨(R Z967 u84 84),(R Z5154 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),Z5841,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7671 u52 52) u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4502,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1070,(R Z5190 u84 84),Z1070,Z1070⟩,⟨(R Z2054 u38 38),(R (R Z6738 u28 28) u74 74),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u62 Z3191 62),(R Z7753 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4809 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5429,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2332,Z6911,Z2332,Z2332⟩,Z3519⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R Z4962 u14 14),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5556 u107 107),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2556,Z7190,Z2556,Z2556⟩,Z3803⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z5051 u14 14),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u108 Z1853 108),(R Z5757 u107 107),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u127 Z2859 127),(R (R Z7477 u52 52) u116 116),(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R (R Z4086 u14 14) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4584,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,Z5231,Z1105,Z1105⟩,⟨Z2079,Z6763,Z2079,Z2079⟩,⟨Z3319,Z7820,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z321 71),(R Z4864 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),Z5468,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2388 126),Z6987,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3593⟩,⟨⟨Z615,(R Z4994 u14 14),Z615,Z615⟩,⟨Z1720,Z5578,Z1720,Z1720⟩,⟨(R Z2660 u116 116),(R Z7238 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3858⟩,⟨⟨(R u65 Z847 65),(R Z5095 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1920,Z5781,Z1920,Z1920⟩,⟨(R (R Z2925 u116 116) u128 128),(R (R Z7559 u52 52) u116 116),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4704,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),Z5274,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R (R Z6791 u52 52) u116 116),Z2136,Z2136⟩,Z3380⟩,⟨⟨(R u7 Z338 7),(R (R Z4906 u14 14) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1461,Z5495,Z1461,Z1461⟩,⟨(R Z2449 u107 107),(R Z7048 u74 74),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3694⟩,⟨⟨Z650,(R (R Z5012 u14 14) u107 107),Z650,Z650⟩,⟨Z1758,(R Z5713 u38 38),Z1758,Z1758⟩,⟨(R Z2766 u125 125),Z7301,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3881⟩,⟨⟨(R Z913 u84 84),(R (R Z5141 u38 38) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1971,Z5817,Z1971,Z1971⟩,⟨(R u121 Z2963 121),(R (R Z7625 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4226⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4748 u14 14) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1189,Z5296,Z1189,Z1189⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),Z6850,(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,Z3447⟩,⟨⟨(R u71 Z370 71),(R (R Z4928 u14 14) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5536 u38 38),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2507,(R Z7122 u74 74),Z2507,Z2507⟩,Z3756⟩,⟨⟨(R u7 Z722 7),(R Z5031 u14 14),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1797,(R Z5732 u38 38),Z1797,Z1797⟩,⟨(R u126 Z2809 126),(R (R Z7390 u52 52) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4030 u76 76)⟩,⟨⟨Z973,(R (R Z5162 u84 84) u107 107),Z973,Z973⟩,⟨(R u71 Z2007 71),Z5857,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7677,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4518 u38 38) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1075,(R Z5213 u107 107),Z1075,Z1075⟩,⟨Z2062,(R Z6745 u74 74),Z2062,Z2062⟩,⟨(R u126 Z3207 126),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z291,(R Z4821 u76 76),Z291,Z291⟩,⟨(R u121 Z1279 121),(R Z5454 u38 38),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2344 u125 125),Z6939,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3528⟩,⟨⟨Z514,(R (R Z4968 u14 14) u38 38),Z514,Z514⟩,⟨(R u1 Z1668 1),Z5562,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2586 u52 52),Z7199,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3823⟩,⟨⟨(R u96 Z794 96),(R Z5059 u84 84),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u108 Z1862 108),Z5763,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u127 Z2866 127),Z7495,(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4096 u14 14)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4642,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,(R Z5260 u38 38),Z1112,Z1112⟩,⟨(R u57 Z2086 57),Z6770,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3326,(R (R Z7832 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z326 71),(R Z4878 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,(R Z5474 u107 107),Z1373,Z1373⟩,⟨(R u126 Z2394 126),Z7003,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3611⟩,⟨⟨Z625,(R Z4998 u14 14),Z625,Z625⟩,⟨(R Z1735 u38 38),Z5584,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2664 u116 116),(R Z7249 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3862⟩,⟨⟨(R u65 Z854 65),(R Z5100 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1952,(R Z5792 u107 107),Z1952,Z1952⟩,⟨(R (R Z2930 u116 116) u128 128),(R (R Z7576 u52 52) u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4724,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5279 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2164 108),(R (R Z6804 u52 52) u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3386⟩,⟨⟨(R u7 Z342 7),(R (R Z4911 u14 14) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1484,Z5500,Z1484,Z1484⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7062 u74 74),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3710⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z5016 u14 14),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1763,(R (R Z5718 u38 38) u107 107),Z1763,Z1763⟩,⟨(R Z2771 u125 125),Z7320,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z3976 u14 14) u76 76)⟩,⟨⟨Z922,(R (R Z5145 u38 38) u84 84),Z922,Z922⟩,⟨Z1975,Z5824,Z1975,Z1975⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7637,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4326 u38 38)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4761 u76 76) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1206 u32 32),Z5301,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R (R Z6867 u52 52) u116 116),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3472⟩,⟨⟨(R u1 Z392 1),(R Z4932 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u127 (R u96 Z1586 96) 127),(R Z5540 u38 38),(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R u57 Z2516 57),(R (R (R Z7150 u52 52) u74 74) u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3763⟩,⟨⟨(R u71 Z736 71),(R Z5036 u14 14),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1816 u107 107),(R Z5736 u38 38),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2816 126),Z7412,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4052 u14 14) u84 84)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5167 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2016 71),Z5866,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z7695 u28 28) u52 52) u116 116),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4540 u38 38),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,Z5218,Z1079,Z1079⟩,⟨Z2070,Z6753,Z2070,Z2070⟩,⟨(R u127 Z3256 127),(R (R Z7780 u52 52) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z298,(R (R Z4849 u38 38) u76 76),Z298,Z298⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5458 u38 38),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u62 Z2351 62),(R (R Z6957 u52 52) u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3550⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4972 u14 14),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1694 65),Z5567,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z7213 u52 52) u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3830⟩,⟨⟨(R u96 Z804 96),(R Z5065 u84 84),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1894 u38 38),Z5769,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2878,Z7506,Z2878,Z2878⟩,(R Z4108 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4658,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1121,(R Z5264 u38 38),Z1121,Z1121⟩,⟨(R u57 Z2100 57),Z6776,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3351⟩,⟨⟨(R u71 Z330 71),(R Z4889 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1388,(R Z5478 u107 107),Z1388,Z1388⟩,⟨Z2403,(R (R Z7025 u52 52) u116 116),Z2403,Z2403⟩,Z3635⟩,⟨⟨Z631,(R (R (R Z5003 u14 14) u38 38) u107 107),Z631,Z631⟩,⟨Z1746,Z5683,Z1746,Z1746⟩,⟨Z2740,(R (R (R Z7255 u28 28) u52 52) u116 116),Z2740,Z2740⟩,Z3868⟩,⟨⟨Z877,(R Z5107 u84 84),Z877,Z877⟩,⟨Z1957,(R Z5802 u107 107),Z1957,Z1957⟩,⟨(R u57 Z2944 57),(R (R Z7586 u52 52) u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z158,(R (R Z4739 u14 14) u76 76),Z158,Z158⟩,⟨(R u71 Z1165 71),Z5285,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,(R (R Z6816 u52 52) u116 116),Z2207,Z2207⟩,Z3424⟩,⟨⟨(R u71 Z362 71),(R (R Z4915 u14 14) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5506,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 Z2485 108),(R (R Z7072 u28 28) u74 74),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3718⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z5022 u14 14) u107 107),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1768,(R (R Z5722 u38 38) u107 107),Z1768,Z1768⟩,⟨(R u62 Z2781 62),Z7334,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4006 u38 38) u76 76)⟩,⟨⟨Z940,(R Z5150 u84 84),Z940,Z940⟩,⟨(R u7 Z1984 7),Z5830,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4770 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u96 Z1217 96),Z5307,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2304,Z6873,Z2304,Z2304⟩,Z3500⟩,⟨⟨(R u65 Z427 65),(R Z4952 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u127 Z1595 127),Z5545,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2535 121),(R Z7158 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3780⟩,⟨⟨(R u71 Z745 71),(R Z5040 u14 14),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,(R Z5741 u38 38),Z1822,Z1822⟩,⟨Z2826,(R (R Z7442 u52 52) u116 116),Z2826,Z2826⟩,(R Z4064 u14 14)⟩,⟨⟨Z1032,(R Z5178 u84 84),Z1032,Z1032⟩,⟨(R u71 Z2022 71),Z6407,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z7721 u52 52) u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,Z4408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4490,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1054,(R Z5185 u84 84),Z1054,Z1054⟩,⟨Z2047,(R Z6731 u74 74),Z2047,Z2047⟩,⟨(R u62 Z3182 62),(R Z7747 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z247,(R Z4782 u76 76),Z247,Z247⟩,⟨(R Z1231 u84 84),Z5425,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2323,(R (R (R Z6899 u52 52) u74 74) u116 116),Z2323,Z2323⟩,Z3512⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4958 u14 14),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5551 u107 107),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u121 Z2547 121),Z7179,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3787⟩,⟨⟨Z758,(R Z5047 u14 14),Z758,Z758⟩,⟨(R u108 Z1846 108),(R Z5750 u38 38),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2855,(R (R Z7466 u52 52) u116 116),Z2855,Z2855⟩,(R (R Z4080 u14 14) u38 38)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4558,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z5227,Z1088,Z1088⟩,⟨Z2075,Z6759,Z2075,Z2075⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7810 u52 52) u116 116),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4857 u38 38) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,Z5465,Z1358,Z1358⟩,⟨(R u126 Z2382 126),(R (R Z6980 u52 52) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3579⟩,⟨⟨Z551,(R Z4977 u14 14),Z551,Z551⟩,⟨(R u65 Z1704 65),Z5573,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2625,(R Z7228 u28 28),Z2625,Z2625⟩,Z3840⟩,⟨⟨(R u65 Z840 65),(R (R Z5091 u38 38) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1909,Z5776,Z1909,Z1909⟩,⟨Z2908,(R Z7525 u28 28),Z2908,Z2908⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4688,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u94 94),Z5270,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2126 121),(R Z6783 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3373⟩,⟨⟨(R u7 Z335 7),(R Z4899 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5486,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u127 Z2435 127),(R Z7045 u74 74),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3665⟩,⟨⟨Z646,(R (R Z5008 u14 14) u38 38),Z646,Z646⟩,⟨Z1754,(R Z5710 u38 38),Z1754,Z1754⟩,⟨Z2755,(R (R Z7276 u52 52) u116 116),Z2755,Z2755⟩,Z3877⟩,⟨⟨(R u90 Z907 90),(R (R Z5138 u38 38) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1966,(R Z5809 u107 107),Z1966,Z1966⟩,⟨(R u121 Z2957 121),(R (R Z7603 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4209 u38 38)⟩⟩,⟨⟨⟨Z164,(R (R Z4744 u14 14) u76 76),Z164,Z164⟩,⟨(R u71 Z1174 71),Z5290,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2279 108),(R Z6842 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3443⟩,⟨⟨(R u71 Z367 71),(R Z4925 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1553,(R (R Z5533 u38 38) u107 107),Z1553,Z1553⟩,⟨Z2495,(R Z7101 u74 74),Z2495,Z2495⟩,Z3737⟩,⟨⟨(R u7 Z716 7),(R (R Z5027 u14 14) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,(R Z5728 u38 38),Z1788,Z1788⟩,⟨(R u126 Z2803 126),Z7367,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4022 u76 76)⟩,⟨⟨(R Z968 u84 84),(R Z5155 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1995 7),Z5848,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),Z7673,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4506,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1072,Z5208,Z1072,Z1072⟩,⟨Z2058,(R Z6741 u74 74),Z2058,Z2058⟩,⟨(R u62 Z3192 62),(R Z7754 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R (R Z4815 u38 38) u76 76),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5445 u107 107),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2334,Z6918,Z2334,Z2334⟩,Z3521⟩,⟨⟨Z496,(R Z4963 u14 14),Z496,Z496⟩,⟨Z1659,(R Z5557 u107 107),Z1659,Z1659⟩,⟨Z2560,(R Z7192 u28 28),Z2560,Z2560⟩,Z3805⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5052 u14 14),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u108 Z1855 108),(R Z5759 u107 107),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u127 Z2860 127),(R (R Z7481 u52 52) u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R (R Z4088 u14 14) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4590 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1106,Z5233,Z1106,Z1106⟩,⟨Z2080,Z6766,Z2080,Z2080⟩,⟨Z3320,(R (R Z7821 u52 52) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z322 71),(R Z4866 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1365 u28 28),Z5469,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2390 126),(R (R Z6990 u52 52) u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3596⟩,⟨⟨(R Z620 u14 14),(R Z4995 u14 14),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1726,Z5579,Z1726,Z1726⟩,⟨(R Z2661 u116 116),Z7242,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3859⟩,⟨⟨(R u65 Z849 65),(R Z5096 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1921,Z5784,Z1921,Z1921⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7564 u52 52) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4713,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),Z5275,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2141,Z6794,Z2141,Z2141⟩,Z3382⟩,⟨⟨(R u7 Z339 7),(R (R Z4907 u14 14) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1469,Z5496,Z1469,Z1469⟩,⟨Z2454,(R Z7050 u74 74),Z2454,Z2454⟩,Z3696⟩,⟨⟨Z651,(R Z5013 u14 14),Z651,Z651⟩,⟨Z1760,(R Z5714 u38 38),Z1760,Z1760⟩,⟨(R Z2767 u125 125),Z7308,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z3895 u76 76)⟩,⟨⟨Z917,(R (R Z5142 u38 38) u84 84),Z917,Z917⟩,⟨Z1972,Z5819,Z1972,Z1972⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7630 u52 52) u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4248⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4749 u14 14) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1195,Z5298,Z1195,Z1195⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R (R Z6854 u52 52) u116 116),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,Z3469⟩,⟨⟨Z386,(R Z4929 u14 14),Z386,Z386⟩,⟨(R Z1579 u63 63),(R Z5537 u38 38),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2509 57),(R (R (R Z7126 u52 52) u74 74) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3759⟩,⟨⟨(R u7 Z723 7),(R Z5032 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1813 u107 107),(R Z5733 u38 38),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2812 126),Z7398,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4038 u76 76)⟩,⟨⟨Z976,(R (R Z5163 u84 84) u107 107),Z976,Z976⟩,⟨(R u71 Z2010 71),Z5858,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3059 121),(R (R Z7680 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4526 u38 38),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,Z5214,Z1076,Z1076⟩,⟨Z2064,(R (R (R Z6746 u52 52) u74 74) u116 116),Z2064,Z2064⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R (R Z7768 u28 28) u52 52) u116 116),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z294,(R Z4822 u76 76),Z294,Z294⟩,⟨(R u121 Z1280 121),(R (R Z5455 u38 38) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2345 u125 125),Z6940,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3531⟩,⟨⟨Z515,(R Z4969 u14 14),Z515,Z515⟩,⟨(R u1 Z1672 1),Z5563,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,(R (R Z7200 u52 52) u116 116),Z2596,Z2596⟩,Z3827⟩,⟨⟨(R u96 Z798 96),(R (R Z5062 u38 38) u84 84),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R Z1867 u116 116),Z5764,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u127 Z2868 127),(R (R Z7499 u52 52) u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4098 u14 14)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R Z5261 u38 38),Z1114,Z1114⟩,⟨(R u57 Z2089 57),Z6772,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3335,Z7834,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z327 71),(R Z4883 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1375,(R Z5475 u107 107),Z1375,Z1375⟩,⟨Z2396,Z7010,Z2396,Z2396⟩,Z3613⟩,⟨⟨Z626,(R Z4999 u14 14),Z626,Z626⟩,⟨Z1740,(R Z5657 u38 38),Z1740,Z1740⟩,⟨Z2665,(R Z7251 u28 28),Z2665,Z2665⟩,Z3863⟩,⟨⟨(R u65 Z856 65),(R (R Z5104 u38 38) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1953,(R Z5793 u107 107),Z1953,Z1953⟩,⟨(R u57 Z2938 57),(R Z7578 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5281 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2173 108),Z6806,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3413⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4912 u14 14) u84 84) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1485,Z5501,Z1485,Z1485⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7063 u74 74),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3712⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z5018 u14 14),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1765,(R (R Z5719 u38 38) u107 107),Z1765,Z1765⟩,⟨Z2772,Z7326,Z2772,Z2772⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z926,(R (R Z5146 u38 38) u84 84),Z926,Z926⟩,⟨Z1976,Z5825,Z1976,Z1976⟩,⟨Z3018,(R (R Z7641 u52 52) u116 116),Z3018,Z3018⟩,(R Z4328 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4762 u76 76) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1207 u32 32),Z5303,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2295,Z6869,Z2295,Z2295⟩,Z3473⟩,⟨⟨(R u1 Z398 1),(R Z4933 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u127 (R u96 Z1588 96) 127),(R Z5542 u107 107),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R u57 Z2518 57),(R Z7152 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3775⟩,⟨⟨(R u71 Z739 71),(R Z5037 u14 14),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1817 u107 107),(R Z5738 u38 38),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2818 126),Z7417,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4054 u14 14)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5168 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z5869,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7699,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4543 u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1081,Z5219,Z1081,Z1081⟩,⟨Z2071,(R Z6754 u28 28),Z2071,Z2071⟩,⟨(R u127 Z3257 127),Z7782,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4852 u38 38) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z5459 u38 38),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u62 Z2354 62),Z6962,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3572⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4973 u14 14),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1695 65),Z5568,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7216,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3833⟩,⟨⟨(R Z806 u76 76),(R Z5068 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1898,Z5770,Z1898,Z1898⟩,⟨Z2888,(R (R Z7510 u52 52) u116 116),Z2888,Z2888⟩,(R Z4112 u14 14)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4662,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1123 u94 94),(R Z5265 u38 38),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2102 57),(R (R Z6777 u52 52) u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3352⟩,⟨⟨(R u71 Z331 71),(R Z4891 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1391,(R Z5479 u107 107),Z1391,Z1391⟩,⟨(R Z2425 u63 63),(R (R Z7029 u52 52) u116 116),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3642⟩,⟨⟨Z632,(R (R Z5004 u14 14) u38 38),Z632,Z632⟩,⟨Z1749,Z5684,Z1749,Z1749⟩,⟨Z2741,Z7259,Z2741,Z2741⟩,Z3873⟩,⟨⟨Z880,(R Z5108 u84 84),Z880,Z880⟩,⟨Z1960,(R Z5803 u107 107),Z1960,Z1960⟩,⟨(R u57 Z2946 57),(R Z7591 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨Z160,(R (R (R Z4740 u14 14) u38 38) u76 76),Z160,Z160⟩,⟨(R u71 Z1167 71),Z5286,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2208,Z6818,Z2208,Z2208⟩,Z3425⟩,⟨⟨(R u71 Z363 71),(R (R Z4917 u14 14) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5521 u38 38),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 Z2487 108),(R Z7076 u74 74),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3719⟩,⟨⟨(R u7 Z707 7),(R (R Z5023 u14 14) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1770,(R (R Z5723 u38 38) u107 107),Z1770,Z1770⟩,⟨(R u62 Z2783 62),Z7337,(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R Z4010 u76 76)⟩,⟨⟨Z942,(R Z5151 u84 84),Z942,Z942⟩,⟨(R u7 Z1986 7),Z5833,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),Z7654,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4346⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4773 u38 38) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 Z1222 96),Z5308,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2310,(R (R Z6876 u52 52) u116 116),Z2310,Z2310⟩,Z3501⟩,⟨⟨(R u65 Z430 65),(R Z4954 u14 14),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1637 96),Z5546,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 Z2538 121),(R (R (R Z7161 u52 52) u74 74) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3782⟩,⟨⟨(R u71 Z746 71),(R Z5042 u14 14),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,(R Z5744 u38 38),Z1825,Z1825⟩,⟨(R Z2851 u63 63),(R Z7447 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4068 u14 14)⟩,⟨⟨Z1046,(R Z5179 u84 84),Z1046,Z1046⟩,⟨(R u71 Z2023 71),(R (R Z6443 u52 52) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7725 u52 52) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4494,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1058,(R Z5187 u84 84),Z1058,Z1058⟩,⟨(R Z2052 u38 38),(R Z6732 u74 74),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u62 Z3183 62),(R Z7748 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4802 u38 38) u76 76),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1235,Z5427,Z1235,Z1235⟩,⟨Z2325,Z6906,Z2325,Z2325⟩,Z3515⟩,⟨⟨(R Z462 u14 14),(R Z4959 u14 14),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5553 u107 107),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u121 Z2548 121),Z7182,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3789⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5048 u14 14),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1848,(R Z5754 u107 107),Z1848,Z1848⟩,⟨(R u127 Z2856 127),(R (R Z7472 u52 52) u116 116),(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z4082 u14 14)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4560,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1098,Z5228,Z1098,Z1098⟩,⟨Z2076,Z6761,Z2076,Z2076⟩,⟨Z3317,(R (R Z7815 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z319 71),(R Z4861 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1362 u28 28),Z5466,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2384 126),(R Z6982 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3589⟩,⟨⟨Z557,(R (R Z4991 u14 14) u38 38),Z557,Z557⟩,⟨Z1706,Z5575,Z1706,Z1706⟩,⟨(R Z2634 u52 52),Z7232,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3841⟩,⟨⟨(R u65 Z843 65),(R Z5092 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1914,Z5777,Z1914,Z1914⟩,⟨Z2914,(R (R (R Z7529 u28 28) u52 52) u116 116),Z2914,Z2914⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4696,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),Z5271,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z6787,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3375⟩,⟨⟨(R u7 Z336 7),(R Z4901 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1449,Z5488,Z1449,Z1449⟩,⟨(R u127 Z2437 127),(R Z7046 u74 74),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3689⟩,⟨⟨Z647,(R (R Z5009 u14 14) u38 38),Z647,Z647⟩,⟨Z1755,(R Z5711 u38 38),Z1755,Z1755⟩,⟨Z2758,(R (R Z7281 u52 52) u116 116),Z2758,Z2758⟩,Z3878⟩,⟨⟨(R u90 Z908 90),(R (R (R Z5139 u38 38) u84 84) u107 107),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1968,(R Z5812 u107 107),Z1968,Z1968⟩,⟨(R u121 Z2961 121),(R (R Z7616 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4211 u38 38)⟩⟩,⟨⟨⟨Z165,(R (R Z4745 u14 14) u76 76),Z165,Z165⟩,⟨(R u71 Z1175 71),Z5293,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2280 108),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3445⟩,⟨⟨(R u71 Z368 71),(R (R Z4926 u14 14) u38 38),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1574 u32 32),(R Z5534 u38 38),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u108 Z2498 108),(R (R (R Z7105 u52 52) u74 74) u116 116),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3739⟩,⟨⟨(R u7 Z719 7),(R Z5029 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1792,(R Z5729 u38 38),Z1792,Z1792⟩,⟨(R u126 Z2806 126),(R (R Z7381 u52 52) u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4024 u76 76)⟩,⟨⟨Z969,(R (R Z5157 u84 84) u107 107),Z969,Z969⟩,⟨(R u7 Z1996 7),Z5854,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),Z7675,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4508,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1073,(R Z5211 u38 38),Z1073,Z1073⟩,⟨Z2059,(R Z6742 u74 74),Z2059,Z2059⟩,⟨(R u62 Z3193 62),(R Z7756 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z287,(R Z4819 u76 76),Z287,Z287⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5446,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2336,Z6921,Z2336,Z2336⟩,Z3522⟩,⟨⟨Z499,(R Z4964 u14 14),Z499,Z499⟩,⟨(R u1 Z1663 1),Z5559,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2581 u52 52),Z7194,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3806⟩,⟨⟨(R u96 Z787 96),(R Z5054 u14 14),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1857,Z5761,Z1857,Z1857⟩,⟨(R u127 Z2862 127),Z7489,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4090 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4594 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,(R Z5258 u38 38),Z1108,Z1108⟩,⟨Z2081,Z6767,Z2081,Z2081⟩,⟨Z3321,(R (R Z7825 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4870 u76 76) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1366 u28 28),Z5471,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2391 126),(R Z6995 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3608⟩,⟨⟨(R Z621 u14 14),(R Z4996 u14 14),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1732,Z5581,Z1732,Z1732⟩,⟨(R Z2662 u116 116),Z7245,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3860⟩,⟨⟨(R u65 Z851 65),(R Z5098 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1923,(R Z5790 u107 107),Z1923,Z1923⟩,⟨(R Z2928 u128 128),Z7567,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4158 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4715,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5277 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u44 44),Z6795,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3384⟩,⟨⟨(R u7 Z340 7),(R (R Z4909 u14 14) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1470,Z5497,Z1470,Z1470⟩,⟨Z2463,(R (R (R Z7051 u52 52) u74 74) u116 116),Z2463,Z2463⟩,Z3707⟩,⟨⟨Z680,(R Z5014 u14 14),Z680,Z680⟩,⟨Z1761,(R Z5715 u38 38),Z1761,Z1761⟩,⟨(R Z2769 u125 125),Z7309,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3947⟩,⟨⟨Z918,(R (R Z5143 u38 38) u84 84),Z918,Z918⟩,⟨Z1973,Z5821,Z1973,Z1973⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7632 u52 52) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4316⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4754 u76 76) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1201,Z5299,Z1201,Z1201⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),(R (R Z6861 u52 52) u116 116),(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,Z3470⟩,⟨⟨Z387,(R Z4930 u14 14),Z387,Z387⟩,⟨(R u96 Z1582 96),(R Z5538 u38 38),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u57 Z2512 57),(R (R Z7131 u28 28) u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3760⟩,⟨⟨(R u7 Z725 7),(R Z5033 u14 14),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1814,(R Z5734 u38 38),Z1814,Z1814⟩,⟨(R u126 Z2813 126),Z7400,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4042 u76 76)⟩,⟨⟨Z982,(R Z5165 u84 84),Z982,Z982⟩,⟨(R u71 Z2012 71),Z5860,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,(R Z7688 u28 28),Z3071,Z3071⟩,(R Z4380 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4530 u38 38),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,Z5215,Z1077,Z1077⟩,⟨Z2067,Z6748,Z2067,Z2067⟩,⟨(R u127 Z3254 127),Z7770,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z295,(R Z4823 u76 76),Z295,Z295⟩,⟨(R u90 Z1316 90),(R Z5456 u38 38),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2346 u125 125),Z6950,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3534⟩,⟨⟨(R Z540 u76 76),(R (R Z4970 u14 14) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1689 65),Z5564,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,Z7203,Z2605,Z2605⟩,Z3828⟩,⟨⟨Z799,(R Z5063 u84 84),Z799,Z799⟩,⟨Z1871,Z5766,Z1871,Z1871⟩,⟨(R u127 Z2869 127),Z7501,(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4100 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4650,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1115,(R Z5262 u38 38),Z1115,Z1115⟩,⟨(R u57 Z2095 57),Z6773,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3337,(R (R Z7846 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z328 71),(R Z4885 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1378,(R Z5476 u107 107),Z1378,Z1378⟩,⟨Z2401,(R (R Z7020 u52 52) u116 116),Z2401,Z2401⟩,Z3620⟩,⟨⟨Z628,(R Z5000 u14 14),Z628,Z628⟩,⟨Z1741,(R Z5660 u38 38),Z1741,Z1741⟩,⟨Z2719,(R Z7252 u28 28),Z2719,Z2719⟩,Z3864⟩,⟨⟨Z864,(R Z5105 u84 84),Z864,Z864⟩,⟨Z1955,(R Z5794 u107 107),Z1955,Z1955⟩,⟨(R u57 Z2941 57),Z7581,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4734 u14 14) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5282 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2187 u74 74) u122 122),Z6811,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,Z3415⟩,⟨⟨(R u7 Z344 7),(R (R Z4913 u14 14) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1487,Z5503,Z1487,Z1487⟩,⟨(R u108 Z2481 108),(R Z7065 u74 74),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3713⟩,⟨⟨(R Z702 u94 94),(R Z5019 u14 14),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1766,(R (R Z5720 u38 38) u107 107),Z1766,Z1766⟩,⟨(R u62 Z2774 62),Z7332,(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z3990 u76 76)⟩,⟨⟨Z928,(R (R Z5148 u84 84) u107 107),Z928,Z928⟩,⟨Z1977,Z5826,Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R Z7646 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4330⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4764 u76 76) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u96 Z1210 96),Z5304,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2297,Z6871,Z2297,Z2297⟩,Z3491⟩,⟨⟨(R u1 Z402 1),(R Z4934 u14 14),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u127 (R u96 Z1589 96) 127),Z5543,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨(R u57 Z2521 57),(R Z7155 u74 74),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3776⟩,⟨⟨(R u71 Z740 71),(R Z5038 u14 14),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1818,(R Z5739 u38 38),Z1818,Z1818⟩,⟨Z2821,(R (R Z7421 u52 52) u116 116),Z2821,Z2821⟩,(R Z4056 u14 14)⟩,⟨⟨Z1023,(R Z5170 u84 84),Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R Z6195 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z7703 u52 52) u116 116),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4548 u38 38),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,Z5220,Z1082,Z1082⟩,⟨Z2072,Z6755,Z2072,Z2072⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7784,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4853 u38 38) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5460 u38 38),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u62 Z2360 62),Z6965,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3574⟩,⟨⟨(R Z545 u107 107),(R Z4974 u14 14),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1698 65),Z5569,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2611 u122 122),Z7221,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3835⟩,⟨⟨(R u1 Z814 1),(R Z5069 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,Z5772,Z1899,Z1899⟩,⟨(R (R Z2899 u52 52) u64 64),Z7513,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,(R Z4114 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4666,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1124 u94 94),(R Z5266 u38 38),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2115 121),Z6779,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3353⟩,⟨⟨(R u71 Z332 71),(R Z4892 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1392,Z5481,Z1392,Z1392⟩,⟨(R Z2426 u63 63),(R Z7041 u74 74),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3658⟩,⟨⟨Z635,(R (R Z5005 u14 14) u38 38),Z635,Z635⟩,⟨Z1750,Z5685,Z1750,Z1750⟩,⟨Z2744,Z7262,Z2744,Z2744⟩,Z3874⟩,⟨⟨(R Z885 u26 26),(R Z5111 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1961,(R Z5804 u107 107),Z1961,Z1961⟩,⟨(R u57 Z2948 57),(R Z7592 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4194⟩⟩,⟨⟨⟨Z161,(R (R Z4741 u14 14) u76 76),Z161,Z161⟩,⟨(R u71 Z1169 71),Z5287,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2209,Z6823,Z2209,Z2209⟩,Z3427⟩,⟨⟨(R u71 Z364 71),(R (R Z4918 u14 14) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5524,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2489,(R Z7079 u74 74),Z2489,Z2489⟩,Z3722⟩,⟨⟨(R u7 Z710 7),(R (R Z5024 u14 14) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1771,(R Z5725 u38 38),Z1771,Z1771⟩,⟨(R u62 Z2787 62),Z7347,(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R Z4012 u76 76)⟩,⟨⟨(R Z964 u84 84),(R Z5152 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1987 7),Z5835,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),Z7661,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4348⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4777 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 Z1223 96),Z5310,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2316,(R (R Z6881 u52 52) u116 116),Z2316,Z2316⟩,Z3503⟩,⟨⟨(R u65 Z431 65),(R (R Z4955 u14 14) u38 38),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1638 96),Z5547,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 Z2541 121),(R (R (R Z7165 u52 52) u74 74) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3783⟩,⟨⟨(R u71 Z748 71),(R Z5043 u14 14),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,(R Z5745 u38 38),Z1831,Z1831⟩,⟨Z2852,(R Z7448 u28 28),Z2852,Z2852⟩,(R Z4074 u14 14)⟩,⟨⟨Z1047,(R Z5180 u84 84),Z1047,Z1047⟩,⟨Z2030,(R Z6455 u28 28),Z2030,Z2030⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7735 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4416⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20997 ok20997)
