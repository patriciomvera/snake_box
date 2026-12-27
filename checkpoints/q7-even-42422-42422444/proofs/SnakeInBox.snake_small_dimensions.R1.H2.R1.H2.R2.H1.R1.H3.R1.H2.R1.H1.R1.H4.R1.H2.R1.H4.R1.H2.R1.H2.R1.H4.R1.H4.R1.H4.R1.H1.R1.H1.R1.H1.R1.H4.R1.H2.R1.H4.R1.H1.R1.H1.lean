import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s35178 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 125355399856260) (lf 1053954470104891432) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027448519) (lf 8855464095949909688410) (lf 14027448519) (lf 14027448519)) (lf 132507192090831)) (node (node (lf 9887797105876965343236) (lf 15704342535) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3154468903) (lf 1053962171115716698) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672278) (lf 7453232280287582666764) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17114783959)) (node (node (lf 46730922074131) (lf 10200875032) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653868811560468630) (lf 125359358771296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202699612367) (lf 7305703374689027883040) (lf 140202699612367) (lf 140202699612367)) (lf 3162383)) (node (node (lf 102814874558611) (lf 15033663584) (lf 102814874558611) (lf 102814874558611)) (node (lf 15503777987) (lf 8043735291414593568844) (lf 15503777987) (lf 15503777987)) (node (lf 131407143526599) (lf 936859785516154954) (lf 131407143526599) (lf 131407143526599)) (lf 3244363))) (node (node (node (lf 1597575) (lf 1105931) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 1026943867054456872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62128917192721) (lf 9371981942711529554020) (lf 62128917192721) (lf 62128917192721)) (lf 9372022478413690945710)) (node (node (lf 385041) (lf 1026920777309929483) (lf 385041) (lf 385041)) (node (lf 8781505959783715651750) (lf 131953610063926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101255833) (lf 7674755338759085572108) (lf 15101255833) (lf 15101255833)) (lf 16712016057)) (node (node (lf 47830433718291) (lf 125354526933016) (lf 47830433718291) (lf 47830433718291)) (node (lf 1564735) (lf 136355146301546) (lf 1564735) (lf 1564735)) (node (lf 15101321377) (lf 855785095276511268) (lf 15101321377) (lf 15101321377)) (lf 3522841)) (node (node (lf 87971467526284) (lf 1144031963566293078) (lf 87971467526284) (lf 87971467526284)) (node (lf 1908873) (lf 9150593979034708475980) (lf 1908873) (lf 1908873)) (lf 57731273498665) (lf 3539285))) (node (node (node (lf 10000343173) (lf 1277963) (lf 10000343173) (lf 10000343173)) (node (lf 1342097980609806346) (lf 1144046255204073512) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 8855446076609906966672) (lf 6125057697579801018376) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16175145137)) (node (node (lf 3288473609) (lf 981901273039798283) (lf 3288473609) (lf 3288473609)) (node (lf 1378131176212152338) (lf 119860458373196) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1558297154224275482) (lf 828747003898052630) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 140203773386943)) (node (node (lf 1253401) (lf 9150548914451132366872) (lf 1253401) (lf 1253401)) (node (lf 401441) (lf 9371900852629469298742) (lf 401441) (lf 401441)) (node (lf 15504007363) (lf 8560289140584953397286) (lf 15504007363) (lf 15504007363)) (lf 3408169)) (node (node (lf 10625756950164884619280) (lf 126455380754472) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 981897982156300482) (lf 8634103163766457532500) (lf 981897982156300482) (lf 981897982156300482)) (lf 16175145189) (lf 3473761))) (node (node (node (lf 22541666230281) (lf 1523723) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053944578930204834) (lf 954863188104085558) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14698569923) (lf 1071957875511640072) (lf 14698569923) (lf 14698569923)) (lf 2023543)) (node (node (lf 1204243) (lf 1080987063388209163) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 139652204838996) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701915) (lf 8781587010278994346006) (lf 69825498701915) (lf 69825498701915)) (lf 3482023)) (node (node (lf 10268893321) (lf 12483526696) (lf 10268893321) (lf 10268893321)) (node (lf 55531042021443) (lf 9150639002936354357302) (lf 55531042021443) (lf 55531042021443)) (node (lf 127558718603428) (lf 104465953226814) (lf 127558718603428) (lf 127558718603428)) (lf 3350935)) (node (node (lf 15235063971) (lf 963870381587218472) (lf 15235063971) (lf 15235063971)) (node (lf 114362968260748) (lf 8855446079352376918102) (lf 114362968260748) (lf 114362968260748)) (lf 129207784521898) (lf 3441003)))) (node (node (node (node (lf 155659) (lf 3473785) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 1053958868151468072) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966972619) (lf 9371981937213971415130) (lf 14966972619) (lf 14966972619)) (lf 132507192058031)) (node (node (lf 112709673787525) (lf 16107233392) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449468967) (lf 1053968768185483366) (lf 7449468967) (lf 7449468967)) (node (lf 14967038151) (lf 7453250294686092181516) (lf 14967038151) (lf 14967038151)) (lf 16577650871)) (node (node (lf 117108525670547) (lf 1026904284635398168) (lf 117108525670547) (lf 117108525670547)) (node (lf 136351858475160) (lf 136354475212896) (lf 136351858475160) (lf 136351858475160)) (node (lf 1144037465621446862) (lf 891813892027105312) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3326223)) (node (node (lf 102265051635858) (lf 16107405424) (lf 102265051635858) (lf 102265051635858)) (node (lf 127008023044291) (lf 8855392030659290234956) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941351) (lf 1044949475108126800) (lf 135805726941351) (lf 135805726941351)) (lf 3457357))) (node (node (node (lf 873787397950718084) (lf 10200743947) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 1144037459110920232) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448525) (lf 9371999958209550696550) (lf 14027448525) (lf 14027448525)) (lf 62129856716849)) (node (node (lf 1433745) (lf 112162668904459) (lf 1433745) (lf 1433745)) (node (lf 7583703081) (lf 14228602964) (lf 7583703081) (lf 7583703081)) (node (lf 1843413) (lf 828744804740546580) (lf 1843413) (lf 1843413)) (lf 1720444884563640382)) (node (node (lf 84022336846697872777953286) (lf 136349643374616) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732696719070564040734) (lf 139654620758136) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101206689) (lf 828755801064947750) (lf 15101206689) (lf 15101206689)) (lf 3277083)) (node (node (lf 6375612447) (lf 1035951070067343456) (lf 6375612447) (lf 6375612447)) (node (lf 99739700883462732043010058) (lf 9371972922318135263308) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 66528037642341) (lf 3490135))) (node (node (node (lf 11074183301) (lf 1105960) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 13691617356) (lf 102816082665643) (lf 102816082665643)) (node (lf 5704933443) (lf 6494001586253917896712) (lf 5704933443) (lf 5704933443)) (lf 974931)) (node (node (lf 5436219409) (lf 1144030862041055243) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 128656551526476) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066955) (lf 828753600967917590) (lf 122610245066955) (lf 122610245066955)) (lf 2089185)) (node (node (lf 18143619751945) (lf 8855419023669752184856) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033730115) (lf 9371909859828724056118) (lf 5033730115) (lf 5033730115)) (node (lf 8634112179769926238370) (lf 1044936280029069354) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309867)) (node (node (lf 88521156264080) (lf 14227767336) (lf 88521156264080) (lf 88521156264080)) (node (lf 1053962173398212802) (lf 8855473099850629562452) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 61030076604459) (lf 3391845))) (node (node (node (lf 9740061028098481635332) (lf 14228185172) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 95119232770189) (lf 136351925502072) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 6272586616372495335436) (lf 46734814781461) (lf 46734814781461)) (lf 8121147447)) (node (node (lf 3422773267) (lf 1080992560946429963) (lf 3422773267) (lf 3422773267)) (node (lf 101717107859607) (lf 126458199326806) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909938767) (lf 7674638252865355120666) (lf 52232909938767) (lf 52232909938767)) (lf 3178761)) (node (node (lf 10805780629) (lf 126454307012648) (lf 10805780629) (lf 10805780629)) (node (lf 11953868503918561476612) (lf 981896881435787340) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029942616135) (lf 999903583229689918) (lf 61029942616135) (lf 61029942616135)) (lf 3547567)) (node (node (lf 12013887651) (lf 1035927976698888232) (lf 12013887651) (lf 12013887651)) (node (lf 1695823) (lf 9371972927815693402198) (lf 1695823) (lf 1695823)) (lf 62129856929839) (lf 3342703)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1035945568885194792) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040845519) (lf 8486529217773582450784) (lf 16040845519) (lf 16040845519)) (lf 140203773485263)) (node (node (lf 95118293049477) (lf 16643981323) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 112162400469046) (lf 12819243183) (lf 12819243183)) (node (lf 16577650839) (lf 855785093665898508) (lf 16577650839) (lf 16577650839)) (lf 206716307161192)) (node (node (lf 117108525670533) (lf 11543969816) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911276715) (lf 131956697071716) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556818512) (lf 1044936279357980704) (lf 193520556818512) (lf 193520556818512)) (lf 3277077)) (node (node (lf 88521223397525) (lf 1116992773615976502) (lf 88521223397525) (lf 88521223397525)) (node (lf 15638077639) (lf 8412679180088710447180) (lf 15638077639) (lf 15638077639)) (node (lf 9076870068535266394278) (lf 1071984267011932264) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244369))) (node (node (node (lf 4630585349) (lf 981868290710913048) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128487) (lf 1117018059967332392) (lf 57727649128487) (lf 57727649128487)) (node (lf 15101206733) (lf 7453115184498247565320) (lf 15101206733) (lf 15101206733)) (lf 1657386792661942320)) (node (node (lf 1695919) (lf 128655343566859) (lf 1695919) (lf 1695919)) (node (lf 97318457409680) (lf 15302344804) (lf 97318457409680) (lf 97318457409680)) (node (lf 16711852185) (lf 828753600833699860) (lf 16711852185) (lf 16711852185)) (lf 17114783967)) (node (node (lf 118207768879251) (lf 8855355973274968883224) (lf 118207768879251) (lf 118207768879251)) (node (lf 140200551833775) (lf 1035930181091246134) (lf 140200551833775) (lf 140200551833775)) (node (lf 6778806307) (lf 101166210383910) (lf 6778806307) (lf 6778806307)) (lf 3244321)) (node (node (lf 4228112407) (lf 1035953269090599012) (lf 4228112407) (lf 4228112407)) (node (lf 129206509478091) (lf 9371999943915899535436) (lf 129206509478091) (lf 129206509478091)) (lf 13282160193960349040680) (lf 3473755))) (node (node (node (lf 188423) (lf 1409159) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 15033794656) (lf 129205167038635) (lf 129205167038635)) (node (lf 6107586579) (lf 828759097586614280) (lf 6107586579) (lf 6107586579)) (lf 1666396739890462770)) (node (node (lf 14026940557) (lf 1144031961552699403) (lf 14026940557) (lf 14026940557)) (node (lf 34638307680279) (lf 117661971955796) (lf 34638307680279) (lf 34638307680279)) (node (lf 122060489244874) (lf 855785094336987158) (lf 122060489244874) (lf 122060489244874)) (lf 139654621692128)) (node (node (lf 88520954929301) (lf 9371954879332323426328) (lf 88520954929301) (lf 88520954929301)) (node (lf 13624729795) (lf 9150566945342316298294) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 101166881472560) (lf 57731139018789) (lf 57731139018789)) (lf 3244337)) (node (node (lf 123156108083344) (lf 15301640232) (lf 123156108083344) (lf 123156108083344)) (node (lf 42336231399437) (lf 9372026969911710318676) (lf 42336231399437) (lf 42336231399437)) (lf 1630361895557480490) (lf 3359079))) (node (node (node (lf 10268844169) (lf 14630838362) (lf 10268844169) (lf 10268844169)) (node (lf 96768634470540) (lf 963886880033259604) (lf 96768634470540) (lf 96768634470540)) (node (lf 186922681532436) (lf 7305604284502109274124) (lf 186922681532436) (lf 186922681532436)) (lf 7986798679)) (node (node (lf 14161191059) (lf 94568470216728) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 139652339056726) (lf 100617327796375) (lf 100617327796375)) (node (lf 105784551419033653416149022) (lf 7674755346455666966554) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293449)) (node (node (lf 10805780617) (lf 123156846313568) (lf 10805780617) (lf 10805780617)) (node (lf 1630279) (lf 1026938375267713110) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 114361557975108) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342661)) (node (node (lf 55528088969251) (lf 116560715481128) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449747535) (lf 9372026971011221946454) (lf 7449747535) (lf 7449747535)) (lf 69826572574799) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 1026940568519524392) (lf 127005338427555) (lf 127005338427555)) (node (lf 62128917192783) (lf 9372026976508780085344) (lf 62128917192783) (lf 62128917192783)) (lf 9372026984762366017710)) (node (node (lf 774704907479523460) (lf 918834384642424843) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040452267) (lf 123157516910646) (lf 16040452267) (lf 16040452267)) (node (lf 1761493) (lf 1044936278015803404) (lf 1761493) (lf 1761493)) (lf 16712130745)) (node (node (lf 954846693886673028) (lf 116558433779736) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 104466155454634) (lf 131956831289446) (lf 104466155454634) (lf 104466155454634)) (node (lf 1843423) (lf 8560036937906308562980) (lf 1843423) (lf 1843423)) (lf 3227927)) (node (node (lf 720662262378037388) (lf 1080976071224852556) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15637995657) (lf 9150548943038434689100) (lf 15637995657) (lf 15637995657)) (node (lf 9076870067985174806694) (lf 8781650089261079969866) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391829))) (node (node (node (lf 2483200005) (lf 1143997877296545816) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 1117019159478976552) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085556881) (lf 8191029983444245594120) (lf 123709085556881) (lf 123709085556881)) (lf 16175194321)) (node (node (lf 2214731789) (lf 1053954470104891403) (lf 2214731789) (lf 2214731789)) (node (lf 131953275011216) (lf 16644522104) (lf 131953275011216) (lf 131953275011216)) (node (lf 1117015867253227672) (lf 936849887495585812) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 17114587327)) (node (node (lf 963853893275631750) (lf 8265105198911463276568) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 139650796011694) (lf 8486421108292781178934) (lf 139650796011694) (lf 139650796011694)) (node (lf 15772459235) (lf 999900283486847014) (lf 15772459235) (lf 15772459235)) (lf 3211559)) (node (node (lf 2214846489) (lf 1409064) (lf 2214846489) (lf 2214846489)) (node (lf 120410416439491) (lf 8486466160781729382484) (lf 120410416439491) (lf 120410416439491)) (lf 136904835916005) (lf 3318163))) (node (node (node (lf 1237127) (lf 128654404042763) (lf 1237127) (lf 1237127)) (node (lf 129205167022243) (lf 16107536496) (lf 129205167022243) (lf 129205167022243)) (node (lf 14295916691) (lf 891813890416492552) (lf 14295916691) (lf 14295916691)) (lf 1859795)) (node (node (lf 11879587985) (lf 1080983764853276683) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 126458065109076) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999919527894007962) (lf 936849887629803542) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260675)) (node (node (lf 88520954929289) (lf 9150666008041444212760) (lf 88520954929289) (lf 88520954929289)) (node (lf 15235375299) (lf 8486529194683838267446) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727093284) (lf 1044936280431722544) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3424567)) (node (node (lf 2886000675) (lf 16643981352) (lf 2886000675) (lf 2886000675)) (node (lf 1495237412451287052) (lf 8855419057754612645974) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 129207851638955) (lf 3309929))) (node (node (node (lf 352267) (lf 15301927012) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 1035945573582946390) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 8781343810401557757964) (lf 47834326425623) (lf 47834326425623)) (lf 16712130791)) (node (node (lf 12013756563) (lf 1035913686403563544) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 128657491050586) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195735) (lf 828753601639006240) (lf 123710025195735) (lf 123710025195735)) (lf 3244301)) (node (node (lf 1269787) (lf 13691486284) (lf 1269787) (lf 1269787)) (node (lf 12027736546106338197510) (lf 1080989267377651812) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726957799) (lf 936857586492899398) (lf 135805726957799) (lf 135805726957799)) (lf 3260743)) (node (node (lf 125905692565637) (lf 131953878499368) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989319) (lf 8855446081551400173658) (lf 6375989319) (lf 6375989319)) (lf 69826438291503) (lf 3391859))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 1117004865827602472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966989007) (lf 9371972930014716657754) (lf 14966989007) (lf 14966989007)) (lf 132507192090799)) (node (node (lf 9887797105876965343236) (lf 15704580202) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228243499) (lf 1080983768879988826) (lf 4228243499) (lf 4228243499)) (node (lf 12618104419007622332438) (lf 8191102043237306908684) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114783927)) (node (node (lf 1243006692703223812) (lf 918817891967893528) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 136901614297241) (lf 126458870415456) (lf 136901614297241) (lf 136901614297241)) (node (lf 1008928926708973774) (lf 8560081971703559094304) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211535)) (node (node (lf 120407060603027) (lf 15302099044) (lf 120407060603027) (lf 120407060603027)) (node (lf 14430101703) (lf 8412670172889455689804) (lf 14430101703) (lf 14430101703)) (node (lf 131407143526567) (lf 999910180299456586) (lf 131407143526567) (lf 131407143526567)) (lf 3342667))) (node (node (node (lf 1335443) (lf 85772108619800) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 1035951066443415592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396644407632502292496) (lf 8855491123045232099428) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1974385)) (node (node (lf 385055) (lf 1053942375476805643) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 136351656640566) (lf 1450033) (lf 1450033)) (node (lf 2040023) (lf 8191264172823892541452) (lf 2040023) (lf 2040023)) (lf 2089087)) (node (node (lf 47830836387863) (lf 126454038577176) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309039) (lf 139653681234026) (lf 4228309039) (lf 4228309039)) (node (lf 1843409) (lf 101166076166180) (lf 1843409) (lf 1843409)) (lf 3162395)) (node (node (lf 2214846491) (lf 1008926173768187994) (lf 2214846491) (lf 2214846491)) (node (lf 127557309087880) (lf 8486529206778466173004) (lf 127557309087880) (lf 127557309087880)) (lf 66528037642343) (lf 3359063))) (node (node (node (lf 11074084997) (lf 116558702215179) (lf 11074084997) (lf 11074084997)) (node (lf 10994736874783047434250) (lf 1144050653250650152) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728595) (lf 6493992579054663139336) (lf 1728595) (lf 1728595)) (lf 16174948529)) (node (node (lf 5435957257) (lf 1026937269984591883) (lf 5435957257) (lf 5435957257)) (node (lf 12550856883) (lf 123158993305676) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224209946) (lf 828750302432985110) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 1148553160883421374)) (node (node (lf 18143619768341) (lf 9371909843336049639448) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926021586976) (lf 8412679167994082541622) (lf 175926021586976) (lf 175926021586976)) (node (lf 15504007331) (lf 8781650069469870669862) (lf 15504007331) (lf 15504007331)) (lf 3457321)) (node (node (lf 88521223381137) (lf 12214255656) (lf 88521223381137) (lf 88521223381137)) (node (lf 1053955576194228418) (lf 8855464092651374805076) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 16712016101) (lf 3490145))) (node (node (node (lf 79790579942186610048679940) (lf 13690830855) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944579064422562) (lf 1053942379906416694) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14698569875) (lf 5682272791614206427148) (lf 14698569875) (lf 14698569875)) (lf 8523817079)) (node (node (lf 1543675923) (lf 1144037459110920203) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 119861129461846) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034719) (lf 828753601236353050) (lf 53332690034719) (lf 53332690034719)) (lf 3514795)) (node (node (lf 12416393367) (lf 117658213859368) (lf 12416393367) (lf 12416393367)) (node (lf 55531042086981) (lf 9150666024534118629430) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369781412) (lf 891817192172601406) (lf 15369781412) (lf 15369781412)) (lf 3408193)) (node (node (lf 11476983971) (lf 981884780365135912) (lf 11476983971) (lf 11476983971)) (node (lf 114362968260748) (lf 9150593984532266614870) (lf 114362968260748) (lf 114362968260748)) (lf 1957999) (lf 3457387)))) (node (node (node (node (lf 548875) (lf 3506553) (lf 548875) (lf 548875)) (node (lf 56628540137507) (lf 1144030862041055272) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040714443) (lf 9150666044325327929434) (lf 16040714443) (lf 16040714443)) (lf 140203773485287)) (node (node (lf 95118293082253) (lf 16107044875) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 1080992564973011050) (lf 7449600047) (lf 7449600047)) (node (lf 16577716439) (lf 8191120057635816423436) (lf 16577716439) (lf 16577716439)) (lf 9372063017957162926262)) (node (node (lf 86321931657349) (lf 1035911484024356888) (lf 86321931657349) (lf 86321931657349)) (node (lf 136351858475160) (lf 139653010145376) (lf 136351858475160) (lf 136351858475160)) (node (lf 1144036915530088654) (lf 909828290536620064) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3178773)) (node (node (lf 119857237680274) (lf 16644276344) (lf 119857237680274) (lf 119857237680274)) (node (lf 127008023109831) (lf 9150539935839179931724) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 1071971072872398928) (lf 131407143297191) (lf 131407143297191)) (lf 3490125))) (node (node (node (lf 872488965) (lf 819738704125280280) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 1035953265466703912) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085573325) (lf 9150666050922397696102) (lf 123709085573325) (lf 123709085573325)) (lf 62129454063665)) (node (node (lf 1695889) (lf 116560715481099) (lf 1695889) (lf 1695889)) (node (lf 11216124826914795094032) (lf 14362820694) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101239449) (lf 8191029990041315360788) (lf 15101239449) (lf 15101239449)) (lf 1720444884563509310)) (node (node (lf 84023517438318590189256710) (lf 139648178307096) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911309487) (lf 918836590779400246) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859683) (lf 828759099599880230) (lf 1859683) (lf 1859683)) (lf 3293467)) (node (node (lf 2080595991) (lf 1080987066341130336) (lf 2080595991) (lf 2080595991)) (node (lf 99740291179273090748661770) (lf 8855473095452583051340) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129454227497) (lf 3359067))) (node (node (node (lf 738671712145571973) (lf 100059182333963) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 129204361732267) (lf 14228488276) (lf 129204361732267) (lf 129204361732267)) (node (lf 5704933395) (lf 828753600028393480) (lf 5704933395) (lf 5704933395)) (lf 974899)) (node (node (lf 9731940489) (lf 1008923970718318603) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 131955086458956) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 828755799991205910) (lf 122610245066907) (lf 122610245066907)) (lf 2040049)) (node (node (lf 1261025489527685140) (lf 9150566928849641881624) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 5570601027) (lf 8412697182392592056374) (lf 5570601027) (lf 5570601027)) (node (lf 1876069) (lf 8191264189316566958122) (lf 1876069) (lf 1876069)) (lf 3326251)) (node (node (lf 1008894837687255184) (lf 14362001448) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1679437) (lf 9371981933915436531796) (lf 1679437) (lf 1679437)) (lf 1630363545429098570) (lf 3424613))) (node (node (node (lf 9740061028098951421958) (lf 14227767307) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 97318390243469) (lf 139650460385406) (lf 97318390243469) (lf 97318390243469)) (node (lf 186922681647172) (lf 828747003226963980) (lf 186922681647172) (lf 186922681647172)) (lf 8523800679)) (node (node (lf 10134659219) (lf 1144042956669141003) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 128657222615126) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451415) (lf 101165405077530) (lf 69825364451415) (lf 69825364451415)) (lf 3211529)) (node (node (lf 101715094446217) (lf 136349911810088) (lf 101715094446217) (lf 101715094446217)) (node (lf 11953940561512599404548) (lf 1144026468021420108) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029942616103) (lf 1044939579503476798) (lf 61029942616103) (lf 61029942616103)) (lf 3178821)) (node (node (lf 15235113123) (lf 1116992771199516712) (lf 15235113123) (lf 15235113123)) (node (lf 5436465227) (lf 9150621006130030886998) (lf 5436465227) (lf 5436465227)) (lf 69826572574823) (lf 3375473)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 1053959967663112232) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8781650092566125297862) (lf 9371972933313251541088) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203773485231)) (node (node (lf 112710479093893) (lf 17046757502) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040468655) (lf 116560447045686) (lf 16040468655) (lf 16040468655)) (node (lf 122609976631447) (lf 101164465553420) (lf 122609976631447) (lf 122609976631447)) (lf 25233924214)) (node (node (lf 702645114753925252) (lf 100065759117336) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105015911276699) (lf 136354743648356) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556818464) (lf 1071957877122252832) (lf 193520556818464) (lf 193520556818464)) (lf 3293461)) (node (node (lf 88521223397517) (lf 125356809093220) (lf 88521223397517) (lf 88521223397517)) (node (lf 14027382921) (lf 8486466156383682871372) (lf 14027382921) (lf 14027382921)) (node (lf 8781695141208057757862) (lf 8560289158177139441734) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3260753))) (node (node (node (lf 1409392645) (lf 1008889888475185176) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 1144039658134208552) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948557) (lf 828743704423596040) (lf 16174948557) (lf 16174948557)) (lf 1657386792259289136)) (node (node (lf 113261375783046) (lf 131953878499339) (lf 113261375783046) (lf 113261375783046)) (node (lf 131953275027628) (lf 15436562534) (lf 131953275027628) (lf 131953275027628)) (node (lf 2040033) (lf 828759098391920660) (lf 2040033) (lf 2040033)) (lf 17114783935)) (node (node (lf 118209782161559) (lf 9150503878454858579992) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015844192430) (lf 1116994974384062518) (lf 105015844192430) (lf 105015844192430)) (node (lf 7181492323) (lf 891813892429758502) (lf 7181492323) (lf 7181492323)) (lf 3277089)) (node (node (lf 6375596055) (lf 1144039660147687524) (lf 6375596055) (lf 6375596055)) (node (lf 120410282221763) (lf 9150666036628746534988) (lf 120410282221763) (lf 120410282221763)) (lf 13282196226605860044840) (lf 3490139))) (node (node (node (lf 319495) (lf 1409035) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 15302230116) (lf 102816082649251) (lf 102816082649251)) (node (lf 14430150867) (lf 8560081958509419560968) (lf 14430150867) (lf 14430150867)) (lf 2023651)) (node (node (lf 10805715081) (lf 1008926169741606923) (lf 10805715081) (lf 10805715081)) (node (lf 34638307581975) (lf 119860995244116) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244826) (lf 101165136642070) (lf 122060489244826) (lf 122060489244826)) (lf 3162371)) (node (node (lf 84122774184073) (lf 8486529178191163850776) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161600707) (lf 8412724203990356328502) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727339076) (lf 891813893100847152) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3309875)) (node (node (lf 1335331) (lf 15435874344) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 9372062998708729348180) (lf 44535388872717) (lf 44535388872717)) (lf 13355938164155175485482) (lf 3408231))) (node (node (node (lf 684626317392527492) (lf 14630469643) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119165653132) (lf 1080980470345105492) (lf 95119165653132) (lf 95119165653132)) (node (lf 14295916693) (lf 7453178237092054122508) (lf 14295916693) (lf 14295916693)) (lf 7986798647)) (node (node (lf 10403111059) (lf 10470227992) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 123159932829786) (lf 105015642742935) (lf 105015642742935)) (node (lf 105785658228184424664121374) (lf 8560226083593100328986) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326217)) (node (node (lf 12416458905) (lf 136350985846904) (lf 12416458905) (lf 12416458905)) (node (lf 56630687883331) (lf 1080983769819512922) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798886) (lf 122058139484228) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162439)) (node (node (lf 10773348921001831055364) (lf 117660227125288) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302214727) (lf 9372062999808240975958) (lf 5302214727) (lf 5302214727)) (lf 69826572574767) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 1035947767908483112) (lf 127005875298467) (lf 127005875298467)) (node (lf 62128917192781) (lf 9372063005305799114848) (lf 62128917192781) (lf 62128917192781)) (lf 8855513644349823500462)) (node (node (lf 918820095555379332) (lf 963870384875814966) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819226791) (lf 125356540198966) (lf 12819226791) (lf 12819226791)) (node (lf 16711868629) (lf 7453340366678639755276) (lf 16711868629) (lf 16711868629)) (lf 2040041)) (node (node (lf 954848892909928580) (lf 117657945423896) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104466155454618) (lf 136354877866086) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101321377) (lf 828759099465662500) (lf 15101321377) (lf 15101321377)) (lf 3277079)) (node (node (lf 87971467575444) (lf 1144026466008154188) (lf 87971467575444) (lf 87971467575444)) (node (lf 1908945) (lf 9150566957436944203852) (lf 1908945) (lf 1908945)) (node (lf 1908841) (lf 8781695136252470034526) (lf 1908841) (lf 1908841)) (lf 3424597))) (node (node (node (lf 4630683653) (lf 10469310471) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128457) (lf 1144040757645852712) (lf 57727649128457) (lf 57727649128457)) (node (lf 132505178579089) (lf 6051252706886319079432) (lf 132505178579089) (lf 132505178579089)) (lf 16175194289)) (node (node (lf 3288473613) (lf 1080976068271767563) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 17047175294) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 999900282278887444) (lf 1794139) (lf 1794139)) (lf 140204310388959)) (node (node (lf 7896026202252887867526) (lf 8412679151501408124952) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516145) (lf 9150503894947532996662) (lf 516145) (lf 516145)) (node (lf 15369789635) (lf 1044936279760633894) (lf 15369789635) (lf 15369789635)) (lf 3227943)) (node (node (lf 6509830175) (lf 12483657768) (lf 6509830175) (lf 6509830175)) (node (lf 129206509461699) (lf 8634040113371674230868) (lf 129206509461699) (lf 129206509461699)) (lf 15638257893) (lf 3375457))) (node (node (node (lf 1368199) (lf 12214919222) (lf 1368199) (lf 1368199)) (node (lf 837765199746654370) (lf 16644407416) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14698602707) (lf 936849886690279432) (lf 14698602707) (lf 14698602707)) (lf 1859763)) (node (node (lf 14027071633) (lf 1144034160575987723) (lf 14027071633) (lf 14027071633)) (node (lf 11437512780695877238806) (lf 128657088397396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 999900282413105174) (lf 1826911) (lf 1826911)) (lf 3293443)) (node (node (lf 101715631349911) (lf 11544002600) (lf 101715631349911) (lf 101715631349911)) (node (lf 1017928978064261315) (lf 8855464076158700388406) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 128108474425509) (lf 1071957878195994672) (lf 128108474425509) (lf 128108474425509)) (lf 3522871)) (node (node (lf 11208532131) (lf 17046683688) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 9150566962934502342742) (lf 114912724082829) (lf 114912724082829)) (lf 130857656139978) (lf 3342697))) (node (node (node (lf 614411) (lf 15301640203) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 1080981569856733270) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 828750301761896460) (lf 52232641372183) (lf 52232641372183)) (lf 16712130775)) (node (node (lf 14161240211) (lf 1080949682677350424) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 131956025983066) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195727) (lf 7674593220167616217120) (lf 123710025195727) (lf 123710025195727)) (lf 3260685)) (node (node (lf 1270031589404983306) (lf 14228357204) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12027736550504854511622) (lf 1144039662160953444) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407277777095) (lf 999907981276201030) (lf 131407277777095) (lf 131407277777095)) (lf 3342663)) (node (node (lf 94569074278532) (lf 139650460008488) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731143) (lf 9150593986731289870426) (lf 7449731143) (lf 7449731143)) (lf 110620845065368920025317422) (lf 3424627))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (node (lf 125355869642884) (lf 1144026463994478632) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040730831) (lf 8855473103149164445786) (lf 16040730831) (lf 16040730831)) (lf 140203907735783)) (node (node (lf 1207006482650996746) (lf 15704342539) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 7449468971) (lf 1026943871886327904) (lf 7449468971) (lf 7449468971)) (node (lf 14967038163) (lf 828755799320117260) (lf 14967038163) (lf 14967038163)) (lf 16577781975)) (node (node (lf 86321931657363) (lf 981868287690604568) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416630936) (lf 128657893703776) (lf 12416630936) (lf 12416630936)) (node (lf 1144037465621479638) (lf 855785095008075808) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3244303)) (node (node (lf 120409073885339) (lf 15436316774) (lf 120409073885339) (lf 120409073885339)) (node (lf 15503843527) (lf 8486457149184428113996) (lf 15503843527) (lf 15503843527)) (node (lf 127008828350631) (lf 1044946176573243466) (lf 127008828350631) (lf 127008828350631)) (lf 3375437))) (node (node (node (lf 1597587) (lf 10200743943) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 1053965465221333032) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12396716465226540220432) (lf 9150666049822886068324) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 62129856913489)) (node (node (lf 81605370723245044590002182) (lf 1080963973643681803) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695688745) (lf 139650191573046) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761433) (lf 8781559983183671934988) (lf 1761433) (lf 1761433)) (lf 69826438225983)) (node (node (lf 47832447000599) (lf 128653061865496) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309023) (lf 136355548954736) (lf 4228309023) (lf 4228309023)) (node (lf 15101206689) (lf 936849888569327652) (lf 15101206689) (lf 15101206689)) (lf 3195163)) (node (node (lf 2214846487) (lf 1144034162589548634) (lf 2214846487) (lf 2214846487)) (node (lf 1663051) (lf 8855464088253328293964) (lf 1663051) (lf 1663051)) (lf 62129454243881) (lf 3408215))) (node (node (node (lf 10000375941) (lf 125354795368459) (lf 10000375941) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 12215222326) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5839167571) (lf 828752500516749320) (lf 5839167571) (lf 5839167571)) (lf 1085498367650955440)) (node (node (lf 3288604689) (lf 1080980466318344203) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 125358016593996) (lf 12282388643) (lf 12282388643)) (node (lf 1558295504352788506) (lf 8191075027137100775446) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 2089209)) (node (node (lf 13745439023113) (lf 8265123213309972791320) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 8486466144289054965814) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 828759099868315690) (lf 15772442819) (lf 15772442819)) (lf 3195179)) (node (node (lf 123705863938201) (lf 1523752) (lf 123705863938201) (lf 123705863938201)) (node (lf 1053962173398221003) (lf 9371972926716181774420) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1117024664621465828) (lf 3514795))) (node (node (node (lf 9739988966106397196292) (lf 13691314252) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292645) (lf 112162669690956) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043744303020015894674) (lf 828744804203675660) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147495)) (node (node (lf 1812111379) (lf 1053967664244621323) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 123159664394326) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701911) (lf 7674611231267590848538) (lf 69825498701911) (lf 69825498701911)) (lf 3547567)) (node (node (lf 88520954912905) (lf 123155772080168) (lf 88520954912905) (lf 88520954912905)) (node (lf 55530505150469) (lf 9372062982216054931510) (lf 55530505150469) (lf 55530505150469)) (node (lf 15571132580) (lf 909831590682116158) (lf 15571132580) (lf 15571132580)) (lf 3440961)) (node (node (lf 12013854883) (lf 1008906378532012072) (lf 12013854883) (lf 12013854883)) (node (lf 13758972044) (lf 8486529212276024311894) (lf 13758972044) (lf 13758972044)) (lf 62129856929895) (lf 3506539)))) (node (node (node (node (lf 286739) (lf 3539321) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 1008923970718318632) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966972615) (lf 9372026973210245202010) (lf 14966972615) (lf 14966972615)) (lf 131407411994831)) (node (node (lf 112710479126669) (lf 16643981319) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702699) (lf 1117021361992040554) (lf 11879702699) (lf 11879702699)) (node (lf 14967038103) (lf 8781415867995595816972) (lf 14967038103) (lf 14967038103)) (lf 2039929)) (node (node (lf 117108525703317) (lf 1116976278524985368) (lf 117108525703317) (lf 117108525703317)) (node (lf 136351858475160) (lf 126459138850916) (lf 136351858475160) (lf 136351858475160)) (node (lf 1843297) (lf 936849888300892192) (lf 1843297) (lf 1843297)) (lf 3195157)) (node (node (lf 119859250954395) (lf 17046929534) (lf 119859250954395) (lf 119859250954395)) (node (lf 8486466157489704943750) (lf 9371900864724097204300) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 1044957171689521246) (lf 135805189808295) (lf 135805189808295)) (lf 3178833))) (node (node (node (lf 1409359877) (lf 102264783036440) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 1053967664244621352) (lf 57727112241189) (lf 57727112241189)) (node (lf 132505178595533) (lf 9372063008604333998182) (lf 132505178595533) (lf 132505178595533)) (lf 1657386792662138960)) (node (node (lf 1433735) (lf 119859250413579) (lf 1433735) (lf 1433735)) (node (lf 132503030849709) (lf 14631256154) (lf 132503030849709) (lf 132503030849709)) (node (lf 2040021) (lf 828750302298767380) (lf 2040021) (lf 2040021)) (lf 1720444884026638398)) (node (node (lf 84023517546408279781031942) (lf 8412634115505134338072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200551866551) (lf 954865387798429750) (lf 140200551866551) (lf 140200551866551)) (node (lf 6913040483) (lf 8560081975002093977638) (lf 6913040483) (lf 6913040483)) (lf 3326235)) (node (node (lf 4228112411) (lf 1117015863360159840) (lf 4228112411) (lf 4228112411)) (node (lf 113813212455107) (lf 9150621000632472748108) (lf 113813212455107) (lf 113813212455107)) (lf 66527500738601) (lf 3391835))) (node (node (node (lf 1105927) (lf 112155286634503) (lf 1105927) (lf 1105927)) (node (lf 102815948431523) (lf 14362706006) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107619411) (lf 8191102041038283653128) (lf 6107619411) (lf 6107619411)) (lf 811091)) (node (node (lf 10805715085) (lf 1053959967663112203) (lf 10805715085) (lf 10805715085)) (node (lf 837769598262853778) (lf 136353133035596) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610245001371) (lf 828759098526138390) (lf 122610245001371) (lf 122610245001371)) (lf 2040033)) (node (node (lf 1261025489527685128) (lf 9371927857734559154200) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 6644342851) (lf 8486484158687564480566) (lf 6644342851) (lf 6644342851)) (node (lf 57731139264581) (lf 8560289142783976652842) (lf 57731139264581) (lf 57731139264581)) (lf 3178801)) (node (node (lf 123156108116120) (lf 14630469672) (lf 123156108116120) (lf 123156108116120)) (node (lf 44535388921925) (lf 8855491114249139077204) (lf 44535388921925) (lf 44535388921925)) (lf 1630363545429098538) (lf 3457381))) (node (node (node (lf 9731907717) (lf 14362402902) (lf 9731907717) (lf 9731907717)) (node (lf 792728653582860428) (lf 981896880496263244) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 186922681647124) (lf 7010456379322219577356) (lf 186922681647124) (lf 186922681647124)) (lf 8523800663)) (node (node (lf 10403094675) (lf 1144046255204073483) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 131955757547606) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364451407) (lf 936849887898239002) (lf 69825364451407) (lf 69825364451407)) (lf 3227913)) (node (node (lf 10268876937) (lf 139648446742568) (lf 10268876937) (lf 10268876937)) (node (lf 11953940565910645915652) (lf 981901279482298452) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 57731273252903) (lf 1071961177267748926) (lf 57731273252903) (lf 57731273252903)) (lf 3195205)) (node (node (lf 8338730055520019054755) (lf 1144014369366392872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465223) (lf 9371981935014948159574) (lf 5436465223) (lf 5436465223)) (lf 62129856897103) (lf 3408241)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 1117010363385823272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712209) (lf 9150621011627589025888) (lf 1712209) (lf 1712209)) (lf 140203773452495)) (node (node (lf 112711552835717) (lf 17046683659) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 117659958689846) (lf 11745452199) (lf 11745452199)) (node (lf 9076798001593970114710) (lf 909828289194442764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 25233924200)) (node (node (lf 7822122132367603810436) (lf 12483493912) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015911211163) (lf 139653278580836) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556703776) (lf 6494001601647080685604) (lf 193520556703776) (lf 193520556703776)) (lf 3162391)) (node (node (lf 86322065875085) (lf 136351925371000) (lf 86322065875085) (lf 86322065875085)) (node (lf 1908935) (lf 8634040108973627719756) (lf 1908935) (lf 1908935)) (node (lf 9076843046387410583718) (lf 8781650087062056714310) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342673))) (node (node (node (lf 2483134469) (lf 1035911486239457304) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 1053968763756265512) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027432081) (lf 8191020976244990836744) (lf 14027432081) (lf 14027432081)) (lf 16175194345)) (node (node (lf 1187857) (lf 981896874993221643) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328720) (lf 15704997994) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1843353) (lf 8560081965106489327636) (lf 1843353) (lf 1843353)) (lf 17114718431)) (node (node (lf 118209782145171) (lf 8855392002071987912728) (lf 118209782145171) (lf 118209782145171)) (node (lf 139650796044470) (lf 7822338321638029361206) (lf 139650796044470) (lf 139650796044470)) (node (lf 6913024035) (lf 909828290939273254) (lf 6913024035) (lf 6913024035)) (lf 3309861)) (node (node (lf 6375858207) (lf 1117019161895043174) (lf 6375858207) (lf 6375858207)) (node (lf 129206375243971) (lf 9372026965513663807564) (lf 129206375243971) (lf 129206375243971)) (lf 13282196226605860028456) (lf 3162463))) (node (node (node (lf 581639) (lf 100067101294603) (lf 581639) (lf 581639)) (node (lf 129204361715875) (lf 15436447846) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698586323) (lf 855785093397463048) (lf 14698586323) (lf 14698586323)) (lf 2023635)) (node (node (lf 11879456905) (lf 1026940568519524363) (lf 11879456905) (lf 11879456905)) (node (lf 11437260579116744491030) (lf 123159530176596) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122060489179290) (lf 891813891356016662) (lf 122060489179290) (lf 122060489179290)) (lf 3195139)) (node (node (lf 101715094462613) (lf 9150638986443679940632) (lf 101715094462613) (lf 101715094462613)) (node (lf 15235342531) (lf 8486511180285328752694) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727339044) (lf 936849889374634032) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359031)) (node (node (lf 2617548835) (lf 15704342568) (lf 2617548835) (lf 2617548835)) (node (lf 1495239061920104516) (lf 8412697199984778100822) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 131407411962059) (lf 3424615))) (node (node (node (lf 106507) (lf 15033171975) (lf 106507) (lf 106507)) (node (lf 96768634421388) (lf 1144030865128407124) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295908500) (lf 7674539165976971395084) (lf 14295908500) (lf 14295908500)) (lf 7986667575)) (node (node (lf 12013723795) (lf 963856092365504536) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 125358956118106) (lf 135802505322647) (lf 135802505322647)) (node (lf 105785658228184424395685918) (lf 8781587012478017601562) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3178765)) (node (node (lf 12416393353) (lf 12215091254) (lf 12416393353) (lf 12416393353)) (node (lf 56630687948871) (lf 1144034164602814554) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777123) (lf 127555697705028) (lf 131407277777123) (lf 131407277777123)) (lf 3211591)) (node (node (lf 1315106069256880132) (lf 119859250413608) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6375989323) (lf 8412724223781565628506) (lf 6375989323) (lf 6375989323)) (lf 69826438324327) (lf 3506545)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 1080983764853276712) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750395921) (lf 8855473108646722584676) (lf 53331750395921) (lf 53331750395921)) (lf 9372026984762365821102)) (node (node (lf 918828891648401540) (lf 963870381587218443) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040452263) (lf 126456051843126) (lf 16040452263) (lf 16040452263)) (node (lf 14430150809) (lf 7453376395475658784780) (lf 14430150809) (lf 14430150809)) (lf 16712016057)) (node (node (lf 954848893111279748) (lf 119856968712216) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 104466155389082) (lf 139653412798566) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101321425) (lf 7305703376888051138596) (lf 15101321425) (lf 15101321425)) (lf 3326231)) (node (node (lf 87971467575436) (lf 981902376980660310) (lf 87971467575436) (lf 87971467575436)) (node (lf 1712265) (lf 8634085144969901506636) (lf 1712265) (lf 1712265)) (lf 62129454243941) (lf 3473749))) (node (node (node (lf 4630814725) (lf 1277959) (lf 4630814725) (lf 4630814725)) (node (lf 10920940892388331929636) (lf 1080992560946429992) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16175079633) (lf 828750301493461000) (lf 16175079633) (lf 16175079633)) (lf 132507191877809)) (node (node (lf 5435957261) (lf 1144026463994478603) (lf 5435957261) (lf 5435957261)) (node (lf 3691405347) (lf 116561923440716) (lf 3691405347) (lf 3691405347)) (node (lf 52232909840411) (lf 1044936278552674324) (lf 52232909840411) (lf 52232909840411)) (lf 140204310388927)) (node (node (lf 963870386017198214) (lf 8486466127796380549144) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 516129) (lf 8412670160794827784246) (lf 516129) (lf 516129)) (node (lf 15369789603) (lf 1071957877524906022) (lf 15369789603) (lf 15369789603)) (lf 3309863)) (node (node (lf 6509830169) (lf 117659287601192) (lf 6509830169) (lf 6509830169)) (node (lf 129207314800843) (lf 8855401042256591503444) (lf 129207314800843) (lf 129207314800843)) (lf 16175145191) (lf 3408225))) (node (node (node (lf 1630343) (lf 12214255627) (lf 1630343) (lf 1630343)) (node (lf 1053937981860438178) (lf 17047060606) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14430134467) (lf 999900281473581064) (lf 14430134467) (lf 14430134467)) (lf 1728691)) (node (node (lf 14027202705) (lf 1026943867054456843) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503480342) (lf 131955623329876) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332690034775) (lf 1044936278686892054) (lf 53332690034775) (lf 53332690034775)) (lf 3350935)) (node (node (lf 10805780631) (lf 1277992) (lf 10805780631) (lf 10805780631)) (node (lf 46734412128323) (lf 9371972910223507357750) (lf 46734412128323) (lf 46734412128323)) (node (lf 15571132642) (lf 8560145030894435418160) (lf 15571132642) (lf 15571132642)) (lf 3211583)) (node (node (lf 11476967587) (lf 102266795638824) (lf 11476967587) (lf 11476967587)) (node (lf 13960323274) (lf 8412724221582542372950) (lf 13960323274) (lf 13960323274)) (lf 130857656139946) (lf 3359083))) (node (node (node (lf 1155085) (lf 15436144742) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 1144031964640034902) (lf 4228259887) (lf 4228259887)) (node (lf 65426780905495) (lf 7453205258689818394636) (lf 65426780905495) (lf 65426780905495)) (lf 16712130743)) (node (node (lf 7748434236364146507923) (lf 1116978479696379928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 136354072559706) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245099727) (lf 828755800662294560) (lf 122610245099727) (lf 122610245099727)) (lf 3293453)) (node (node (lf 1270064574955216906) (lf 14362574934) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 13893165251) (lf 1144040761672581222) (lf 13893165251) (lf 13893165251)) (node (lf 131407277777063) (lf 1044943977549987910) (lf 131407277777063) (lf 131407277777063)) (lf 3162443)) (node (node (lf 125355869642914) (lf 963882476215304232) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449862223) (lf 8486529214475047567450) (lf 7449862223) (lf 7449862223)) (lf 132507192090855) (lf 3506547))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 1035944469373550632) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 9150621008329054142554) (lf 13893198023) (lf 13893198023)) (lf 132507192058063)) (node (node (lf 95117487743109) (lf 16107044871) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228243495) (lf 1144039661221429348) (lf 4228243495) (lf 4228243495)) (node (lf 14430134423) (lf 7010528436916257636364) (lf 14430134423) (lf 14430134423)) (lf 16577781943)) (node (node (lf 117108257235091) (lf 1008889885857480728) (lf 117108257235091) (lf 117108257235091)) (node (lf 16644513974) (lf 131956428636256) (lf 16644513974) (lf 16644513974)) (node (lf 1144037465621479630) (lf 101165807730720) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3260687)) (node (node (lf 120409073868947) (lf 15704752234) (lf 120409073868947) (lf 120409073868947)) (node (lf 15503909063) (lf 8634031101774372962380) (lf 15503909063) (lf 15503909063)) (node (lf 135805726941383) (lf 999913478834339920) (lf 135805726941383) (lf 135805726941383)) (lf 3391821))) (node (node (node (lf 1597603) (lf 10201653272) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 1117015860944044072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12396716473473078771728) (lf 9372026978707803340900) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 62129856913457)) (node (node (lf 1187975) (lf 1144014369366392843) (lf 1187975) (lf 1187975)) (node (lf 7583703087) (lf 13691732044) (lf 7583703087) (lf 7583703087)) (node (lf 16711868569) (lf 8781650055176219508748) (lf 16711868569) (lf 16711868569)) (lf 1720444884563640414)) (node (node (lf 47832446984211) (lf 131951596797976) (lf 47832446984211) (lf 47832446984211)) (node (lf 8523341879) (lf 139654083887216) (lf 8523341879) (lf 8523341879)) (node (lf 1843361) (lf 1044936279626416164) (lf 1843361) (lf 1843361)) (lf 3244315)) (node (node (lf 4228128799) (lf 1026943870812586080) (lf 4228128799) (lf 4228128799)) (node (lf 58829979623499) (lf 9150611993433217990732) (lf 58829979623499) (lf 58829979623499)) (lf 66527500754985) (lf 3424599))) (node (node (node (lf 11074117765) (lf 128653330300939) (lf 11074117765) (lf 11074117765)) (node (lf 96218878664867) (lf 1523884) (lf 96218878664867) (lf 96218878664867)) (node (lf 6107603027) (lf 8560027915313891016712) (lf 6107603027) (lf 6107603027)) (lf 974947)) (node (node (lf 5436088337) (lf 1144030862041055239) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 126457528238156) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287405265141786) (lf 828752501456273430) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 2089201)) (node (node (lf 18143619768329) (lf 8634058094784834912280) (lf 18143619768329) (lf 18143619768329)) (node (lf 4765294659) (lf 9150548930943806783542) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 855785095679164458) (lf 15772442787) (lf 15772442787)) (lf 3244331)) (node (node (lf 123705863938193) (lf 13690830888) (lf 123705863938193) (lf 123705863938193)) (node (lf 1053962173263995074) (lf 8634112170965712289876) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1925227) (lf 3375461))) (node (node (node (lf 9740061023700435124228) (lf 13690830859) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390292621) (lf 119859251085402) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 7453160222693544607756) (lf 1744981) (lf 1744981)) (lf 8121147479)) (node (node (lf 1812127763) (lf 1080989262411497483) (lf 1812127763) (lf 1812127763)) (node (lf 135802505339063) (lf 125358687682646) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690001951) (lf 828759098794573850) (lf 53332690001951) (lf 53332690001951)) (lf 3383707)) (node (node (lf 101715631349909) (lf 125354795368488) (lf 101715631349909) (lf 101715631349909)) (node (lf 55531042021381) (lf 954875283671515212) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 936853188446388286) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 15235080355) (lf 1026920777309929512) (lf 15235080355) (lf 15235080355)) (node (lf 13960323212) (lf 8634103164865969160278) (lf 13960323212) (lf 13960323212)) (lf 69826572574827) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 1026938369496236072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040714439) (lf 9372063002007264231514) (lf 16040714439) (lf 16040714439)) (lf 131407411994799)) (node (node (lf 112711552868493) (lf 16644104312) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 12483739702) (lf 11879702695) (lf 11879702695)) (node (lf 14430036119) (lf 7674638245168773726220) (lf 14430036119) (lf 14430036119)) (lf 206716307161192)) (node (node (lf 117108257235077) (lf 1143997876691861528) (lf 117108257235077) (lf 117108257235077)) (node (lf 16644513944) (lf 128658162139236) (lf 16644513944) (lf 16644513944)) (node (lf 53332689952801) (lf 999900283084193824) (lf 53332689952801) (lf 53332689952801)) (lf 3227925)) (node (node (lf 119859250946194) (lf 1026920781068402742) (lf 119859250946194) (lf 119859250946194)) (node (lf 1712327) (lf 8265105227498765598796) (lf 1712327) (lf 1712327)) (node (lf 9076870068535266394310) (lf 1071978769453793374) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211601))) (node (node (node (lf 2483101701) (lf 963853892201398296) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 1080989262411497512) (lf 26940786663433) (lf 26940786663433)) (node (lf 16174948559) (lf 828739306377019400) (lf 16174948559) (lf 16174948559)) (lf 1657386792662138928)) (node (node (lf 1695879) (lf 125356808634379) (lf 1695879) (lf 1695879)) (node (lf 132503030833297) (lf 15033909344) (lf 132503030833297) (lf 132503030833297)) (node (lf 1745049) (lf 8191075026037589147668) (lf 1745049) (lf 1745049)) (lf 17114783983)) (node (node (lf 100615582834835) (lf 8486421091800106762264) (lf 100615582834835) (lf 100615582834835)) (node (lf 140200551866543) (lf 1026922981836488758) (lf 140200551866543) (lf 140200551866543)) (node (lf 7181475939) (lf 855785095410728998) (lf 7181475939) (lf 7181475939)) (lf 3178785)) (node (node (lf 6375596059) (lf 1144037461124431968) (lf 6375596059) (lf 6375596059)) (node (lf 120410416455883) (lf 9371981929517390020684) (lf 120410416455883) (lf 120410416455883)) (lf 66528037642281) (lf 3440987))) (node (node (node (lf 73735) (lf 1409031) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 14631141466) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839151123) (lf 8560036922513145774088) (lf 5839151123) (lf 5839151123)) (lf 679987)) (node (node (lf 11879456909) (lf 1080981565829988363) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 139651667968076) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 8560081966206000955414) (lf 120410684874907) (lf 120410684874907)) (lf 1974497)) (node (node (lf 1261025489527668744) (lf 8486511163792654336024) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 5033746499) (lf 8855419040162426601526) (lf 5033746499) (lf 5033746499)) (node (lf 55531981545509) (lf 855785096081817648) (lf 55531981545509) (lf 55531981545509)) (lf 3211569)) (node (node (lf 123156108116112) (lf 15033172008) (lf 123156108116112) (lf 123156108116112)) (node (lf 44535388921869) (lf 9371999948313946046548) (lf 44535388921869) (lf 44535388921869)) (lf 1630363545428901930) (lf 3506533))) (node (node (node (lf 10268778629) (lf 14362001419) (lf 10268778629) (lf 10268778629)) (node (lf 96768634470564) (lf 1144026467081896012) (lf 96768634470564) (lf 96768634470564)) (node (lf 1531270608053633044) (lf 693631312992616460) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 8523800631)) (node (node (lf 12013707411) (lf 85772107841560) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 136353804124246) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364418639) (lf 1044936278955327514) (lf 69825364418639) (lf 69825364418639)) (lf 3260681)) (node (node (lf 12416393365) (lf 1409180) (lf 12416393365) (lf 12416393365)) (node (lf 11953940565911115702276) (lf 1080980471284629588) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 61029808136231) (lf 111063023042628) (lf 61029808136231) (lf 61029808136231)) (lf 3227973)) (node (node (lf 1351717) (lf 112162668904488) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 9150639020528540401750) (lf 6376005711) (lf 6376005711)) (lf 62129856897071) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 1144031961552699432) (lf 100617059360931) (lf 100617059360931)) (node (lf 62127843434573) (lf 9371981940512506298464) (lf 62127843434573) (lf 62127843434573)) (lf 9372026984762366017742)) (node (node (lf 112711552966797) (lf 918834384642424839) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 119858981978166) (lf 12819226795) (lf 12819226795)) (node (lf 15101255893) (lf 936849886958714892) (lf 15101255893) (lf 15101255893)) (lf 2040055)) (node (node (lf 954848893111279762) (lf 112160387203096) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 102816351084699) (lf 128658296356966) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321425) (lf 828753601907441700) (lf 15101321425) (lf 15101321425)) (lf 3211543)) (node (node (lf 88521223348365) (lf 1053954473460580428) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630345) (lf 8855401037858544992332) (lf 1630345) (lf 1630345)) (node (lf 9076870068535266164902) (lf 8560289160376162697290) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375445))) (node (node (node (lf 4630618117) (lf 1053925884748972056) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128485) (lf 1080990361923141672) (lf 57727649128485) (lf 57727649128485)) (node (lf 132506252353741) (lf 828744803935240200) (lf 132506252353741) (lf 132506252353741)) (lf 132507192074417)) (node (node (lf 1140957193) (lf 1008918473160097803) (lf 1140957193) (lf 1140957193)) (node (lf 131953275027600) (lf 16107651184) (lf 131953275027600) (lf 131953275027600)) (node (lf 2039961) (lf 855785094202769428) (lf 2039961) (lf 2039961)) (lf 17114718399)) (node (node (lf 819738705199775878) (lf 8043744270026546003992) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 139650796044462) (lf 8043699250522946633782) (lf 139650796044462) (lf 139650796044462)) (node (lf 15504023779) (lf 936849888703545382) (lf 15504023779) (lf 15504023779)) (lf 3162407)) (node (node (lf 1318945) (lf 1144040759659315302) (lf 1318945) (lf 1318945)) (node (lf 129207314784459) (lf 9372062994310682837068) (lf 129207314784459) (lf 129207314784459)) (lf 132506789404901) (lf 3277151))) (node (node (node (lf 1122439) (lf 116559775957003) (lf 1122439) (lf 1122439)) (node (lf 129205167055019) (lf 15704883306) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295916739) (lf 101164197117960) (lf 14295916739) (lf 14295916739)) (lf 2023603)) (node (node (lf 14026940553) (lf 1053962166686400523) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578662) (lf 125358553464916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410617757850) (lf 909828289865531414) (lf 120410617757850) (lf 120410617757850)) (lf 3227907)) (node (node (lf 10268893333) (lf 9371999915328597213208) (lf 10268893333) (lf 10268893333)) (node (lf 14161633475) (lf 9150593966940080570422) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 999900284157935664) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408183)) (node (node (lf 2885984291) (lf 16107044904) (lf 2885984291) (lf 2885984291)) (node (lf 1495239061920104460) (lf 8486484176279750525014) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 131407411765419) (lf 3457383))) (node (node (node (lf 221195) (lf 15033491552) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 981902378054402134) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 8191048000041778364428) (lf 1761367) (lf 1761367)) (lf 17114800375)) (node (node (lf 14161207443) (lf 1026906487148806168) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 126458467762266) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105785658223678075989245982) (lf 828752502127362080) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3195149)) (node (node (lf 6789122479188201341064) (lf 1523868) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12027664488512300269574) (lf 1035953271103864932) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108608643239) (lf 130854232637508) (lf 128108608643239) (lf 128108608643239)) (lf 3227975)) (node (node (lf 125905692565667) (lf 125356808634408) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731147) (lf 8486511200076538052698) (lf 7449731147) (lf 7449731147)) (lf 61030076833839) (lf 3359091)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 1117012562409111592) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62127843418129) (lf 9150621013826612281444) (lf 62127843418129) (lf 62127843418129)) (lf 9372026984762097385646)) (node (node (lf 253969) (lf 1008906378532012043) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 128655075131446) (lf 16040583343) (lf 16040583343)) (node (lf 1843415) (lf 8191246158425383026700) (lf 1843415) (lf 1843415)) (lf 2039993)) (node (node (lf 1237015) (lf 123155503644696) (lf 1237015) (lf 1237015)) (node (lf 102816283967642) (lf 131957099724906) (lf 102816283967642) (lf 102816283967642)) (node (lf 123710025113761) (lf 8560081973902582349860) (lf 123710025113761) (lf 123710025113761)) (lf 3490073)) (node (node (lf 86321998758028) (lf 1008923974744932438) (lf 86321998758028) (lf 86321998758028)) (node (lf 15638077577) (lf 8855446073854818779212) (lf 15638077577) (lf 15638077577)) (lf 66527500755045) (lf 3490133))) (node (node (node (lf 9463472261) (lf 1278087) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 1117024657037197352) (lf 1400875) (lf 1400875)) (node (lf 16174948497) (lf 8191075019440519381000) (lf 16174948497) (lf 16174948497)) (lf 16175145169)) (node (node (lf 2214731785) (lf 963886874261880843) (lf 2214731785) (lf 2214731785)) (node (lf 3691405331) (lf 117661435084876) (lf 3691405331) (lf 3691405331)) (node (lf 1558297154224275530) (lf 1071957876316946452) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 140204310257855)) (node (node (lf 963870385950048390) (lf 8634040080386325397528) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228259873) (lf 8486457137089800208438) (lf 4228259873) (lf 4228259873)) (node (lf 15772475619) (lf 8191246172719034187814) (lf 15772475619) (lf 15772475619)) (lf 3326247)) (node (node (lf 6509830161) (lf 119858310889512) (lf 6509830161) (lf 6509830161)) (node (lf 129207314768067) (lf 9150548947436481200212) (lf 129207314768067) (lf 129207314768067)) (lf 16712016103) (lf 3440993))) (node (node (node (lf 1122313) (lf 1523847) (lf 1122313) (lf 1122313)) (node (lf 1053944579064430763) (lf 918834391085056054) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14430134419) (lf 1044936277747367944) (lf 14430134419) (lf 14430134419)) (lf 135255098540210)) (node (node (lf 7674638256168252833928) (lf 1053965465221333003) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015777091763) (lf 136353669906516) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332690034767) (lf 1071957876451164182) (lf 53332690034767) (lf 53332690034767)) (lf 3449251)) (node (node (lf 101715094462601) (lf 100066027552808) (lf 101715094462601) (lf 101715094462601)) (node (lf 55530505150531) (lf 9371981917422762115126) (lf 55530505150531) (lf 55530505150531)) (node (lf 127558718603428) (lf 8560289146082511536176) (lf 127558718603428) (lf 127558718603428)) (lf 3277119)) (node (node (lf 12013838499) (lf 954863182198259752) (lf 12013838499) (lf 12013838499)) (node (lf 114362968260748) (lf 8486511197877514797142) (lf 114362968260748) (lf 114362968260748)) (lf 130857655943338) (lf 3391851))) (node (node (node (lf 1206973497100812292) (lf 15435874315) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449485359) (lf 1026940573351444570) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248672326) (lf 828753600296828940) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17114783975)) (node (node (lf 1220629) (lf 1144000077460652056) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 139652607492186) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202699612375) (lf 828759099197227040) (lf 140202699612375) (lf 140202699612375)) (lf 3326221)) (node (node (lf 10404368998033136959498) (lf 14631010394) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14430036163) (lf 1144050657277231224) (lf 14430036163) (lf 14430036163)) (node (lf 128108608413863) (lf 1071965575314260038) (lf 128108608413863) (lf 128108608413863)) (lf 3195211)) (node (node (lf 1026915284114751620) (lf 1035940071326973992) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448523) (lf 8634103167064992415834) (lf 14027448523) (lf 14027448523)) (lf 140203907735787) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p35178 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xea603d83a8810301d4040408580ea02123eac41b07a9091603c824480e7016403947cb900e1fea3e2c8070fa91e9e40387a68eb3201c3ac4787900e1f2a3bec8130f0d1b5e3ff86d68e1f1ffc3874701901e1c02369c80f0da51da6407877c8ecf1da43b347218ed21c823e1c7c50f851ece3e287b28f531f143d4479f8f8a1e7a3c5c7c50f151f6e3f987e28faf1fcc3eb47898fe61e223e6c7f30f991b6640b86d88fb3205c3ee47d1902e1f423b0c7610fd11ee63b087da8f2b1d843ca47718ec21dc2160c7b905811ede3dc87d88e6b1ee439a476d8fce1eda399c7e70e651b5640886d48ea720443b646518ffa194236cc7f70ca10b063a982c080271b6400946d78dae004a36ac6d500251b4e36980129c5b014c7164e3b81ce014471d4eaf83463aba75ac0cb007e38da730c05b1cc12eae28d8baa843f016c10f422780b6089a111c05b0445088602d8220844b016c112413780b204da09ec059027904fe02c813e8277016409d413980b204e26d0c05b1b413ace14f87449c87016401f8e429d6314ec1ad4e3380b205447194eaf80ee03940bd4dcb8a8a00a2150c61305411d7e28f8dca89d313ac274875f06510e3602e838c9d5b141c2848eab88b6135a754c4e514ed1e0e3b087829d4f010c5d94073808201ca752c43307b91cf637a8723901e1c8a36dc0130db61cf2094c0e3028604a2751c12f01f91c1e14c8620814b1c1c0524ea1880602ca041ce470105054e0ac80590272005c721407382a601ca74fc1030e231f9c3884e9d8c52109274dc7730dd11f4e3fc87d29c5b0a04716477f90221dfa74cc28d01653a5e15780b289ef1a9427b4719814a1c640954e95819e3a5251eca37147a17d45204e9580b60a3c0594e9381560ada748c02b01053a3e37687469d1b013c1bc47058e0a0292745c78d08491c1638286ed00cd1c2638480a49d13013c0a3812a9b8b143c6e24e878dda1e42380c70101491d7e3af80a48ff3204c3fc86509d0b013c115802f00c51d4637687509d07013c01880649d03143c213475f8e0e1f9c3af47498f721d2273fc059091a04e23b7c7ff0edd39f61008e7b83ba09c23bdc7610ef5391e72380a49cf3011c1348e7783ba07ea6e2c0a5084e3714380470d805a013c05f80650e1a040a73ac0cf056139ce02780b700fe0194738c6ed0df139be22684dd098139b626e8c129c4b016c7124e6b85220cda734c44708d5090603c82409ccf08f43a188089ccb1e543b086fe8dfb1d243dc86fc9cc7033c13582b09c97033c1358e4a8db71ee436d4e61851e087a3a1c7f30e85386e2238e1a8dc71b8c3cf4e25851e389272fcde30a25397633186909cb720643d6c8130f5939662898de30d25201640388049caf1ea43e2881e8f33204c3cc4e558cda13943554e538b3e36e2714c0cd1c51205640b88151c251c3638688110dd5390e069815900e51d1620280b28e07032c72142438486029438187448e771ffc39d4e518e621bb63ff86ec9c9f036c29281d08def204437b4e4d9b561f1a725c0470131392640887449c8f1c0440786f49c8b02ec1554e43807e026236ec77b014a1b743844e418e0a029271fc0a506f21c143bbc7ff0eed1d3e37b88110e9d38f61ff80b29c6338c405247198e321ffc3824e318e0e1c6c0944e29832e38a238ac80f0e291ca63f387288e6f38c439b4e3b835604a271cc80f0e6d38de02b80728e4b20443924773901e1dca381c8110e0538d639781c09c6703ac09b4e31901e1ba2717c8110e191f7e40c820590261f7a0fec1fd00320812716c1d9041d38ae079818e9c53011404c4e2780b60a6c712c1db043d388e02d829b03b608823f8c81d0c5e1b8637087f09c4336b43474e1f8036387601381fa9b6310541ee475b8cc636c2372c6e50eb507960f281e70cbd386e2368e198f3e1a4c371c6e310151b9e37388149c2f04cc17e4e15811a0f9a709c6630d551b9e37388010d25384619b8e0f81621422706c6630d25382e6e980288f7f144c22287bf1c131e6c23641ff83ba011c0ff4e078cde1aaa3aac8170ea938160db810d0335380e22684c09c03111c2364dff824a0b623fdc7fb0ca11e6e403879a8e3f1b8c38f4dfd8f2e1eae40b87aa9bf71eac40b88009bf3036415846df8dbe1d6416c47a3902e1e8a6fbc31b063a0b2412e4549804600942a44df5811a071c0ce4df38cea37c609284809bdf0a5c12d4ded852a09726f5c3b707b937a6353862d102a205c3f54de78d1e37962888de3900a201c3df4de18cde0c9c16b4ddf888a11aa6eec1df03ba0c7a6edc31b063e07746e0c29704b92eae2068baa9767015c06a8072975b0d446e04bab8912140a5d3c40706a20f225d1cba3174e16742d48bac974f2ecc2cf8baa97472e9c5d285a317453766089802304011d361558737101e1d326ebc7790e371f9c38d4dd5815e00a26e9c1df03c2197a6e8c4090791373e20880b29b9b03c42324dcb8806140a3dac80f0f69372606c82b69b8f108c3b98dc5901e1e326e1c2930c3d370620383c09b7f0ffc1e04dbd83c6096a6ddc3a70b9d36e634885551b6f200c3e4c8130f9136d61d384c49b6703c407d819a9b631a446d7c6a91b5b20046d5c817102936a633386929b4f03ec0c54da58cd21a4a6d1c45708b200a26d0c1e3052a089a6cfc4dd089a12fa6cec2090479) (ReplayFast.packedGroup 6 0x183429f858e8e9302ac05486c10c4100360f2821e800b00140bd8003001a3ec2002c72b0e521d2437d8241000a01fa821c4bd02fd3ec613c8fb0a083117481fc3590cbd05460a88138a07b13345d6411d832a047281dc3af1ded40e60248562a06f06740d080ed031d40d620585d506b20f0a819c7db0f6140c640187c90aa540be332868ea05b114c815c6890cbd409e29785528c931384813864d0c9240a62e587df0d4d409e2708f912035409632684690aad408e1db83e4a01314dc80450218f161f3a80fc5390496177280ec52307cd3dae2978f6b0b95406e27084bea033179429985caa02f025c1385015854618ba809c1ef0aa940463c387eea01f082469d500d8f461202805c4dd200d40262dd855ca00f049466d5005874e367a801c6810a0540062f186a89fff16b46dc4ffd8a5e15527fdc5af0d213fe61d384be9fef19d46ff4ff5874e1742372c45509ad15d62ba865e85b319a416c46df8dbe206a16cc2d90d261b944064ff38f3e202c6d24ff189c2130276fc02b1dbd3fbe3e5881a9fdb0a540f182209fd70a3c7f04fe983d207ac32f4fe785923f9632f81eb063d3f8e6cf84dd0f5a1ef42894fe183b608827efc51b0a113f7606e84409fb701ec1fa87009fb308ec69d4fd7850e06d47204fd5819e099c04e4fd38cd61aa27e8c0d901653f3e14682651f9b077412d4fcb81a63a3a7e4cc99006632f240ac81510013f1e2978db89f8b111c2604fc38b5215647e0cdb70d213efe22d8f3e9f7b14bc2ab4fbb8cd21a3a7dcc62f1f6f1b844044f018f361f8277ccef906ed192e72d84c085bb0fb4780837a85ab0b5432582dc9f6b12f41d4474b8ec21d2a7d9c04902313ec603f86fd04813ebe39486fb01013eb60d580e702f53eae74384249f53059c0cf4fa7852e02ca7d2c0f9031d3e8e36a86ea8e33014438c473d8e7a01fa7d0c5411f3f1a1c32f4f9d811e09c27cdc27903ae09127ccc3fb0ad20de2199c315052e0cca7cbc5cd1f2b0c847c9c23f06313e463d9881f0f621f6c2f385cb0c8e1a9a15cc0cf01390ace15c80a905653e3e16183189f1b025c0d04f8b9f163e344ec85ab16253e362d785a913a13e2e59289d70b5a2c423cbcf8509ca1e5c7c4cdab0d4d3e1e29685549f0b11142364f838fa21f1a7bdc4451ef53e062728e551eff144c7bec7c3103d3dee72a846d0f36206a7bcc5ad0d1d3dde3318e1a9eeb116c269411d81da062208bc11d002e045a7b9c5e70d513dc614b83389edf104430f4f6d81a211027b5c5531ed31e1c3f04f678f120f627b2c4e10a253d8e3cc87c90aa619342354f6186c60f62263c4eb098d3d7e222879908d53d7622a84749eb717042ae4f2f812e3cba7acc0971eaf06140cf4f558d1212527a9c68905f53d0e7a18f489ea313942894f4f89b6384a7a6c68902660bea7a5c251063d3d262f385ce9e8f14e42ed4f45876e13427a1c7d90f093d063de85109e7f06142694f3d89c2130a704ce090f5d3cee14b83369e73200c3494f37837a145279ac11108e93cce29e853b00513cc623680ff1e5f06841f381b7082a1452796c45509a13a5e1568e969e57071c0594f2984a21772793c16f03353c9629c855e9e47094418c4f218f121ec278fc1dd04b93c7603d807507ad3c6e03d80791e1d3c662e88f178d1e3c5640287e087af106c1eb4f139cde3c463d788050d253c3e29785d09e1b111c2624f0b8d021b0a784c0cd01653c1e00b81fa8fa71f4c2b94f0580920802781c6f70ee9323e06180b70182323a780ce9b00cd3a8606d8ea09dff00c4060823b00cd3bf629f85da9df700c41bc8ef99d36019264ecca50ade327201fc03f01353bde27e8ef588b61342779c0f303113bc632f8dd3005214ec1014eef81da06440c44ebd817a00dc75e4eed8312063407d84d09b97151c6e54eeb804a03bc078838d1dd316042c3865e86a70d541a9865e9dcf1f2c3d784be9d0b3774100473783aa3a1439b820e9dcb0fbc3804ee385220ac2770c02b07a63b7e0328edd9ce2020276dc0171c6d3b6629c855c9daf01640594ed58d9e0ada769c2851c813b4625d817e9d9f0cdc766c33905860c7a765c34706ed3b2630080b29d8f03ac09f4ec580b23aca75fc4111d7d0bd617a82ef0cbd373e14f8dce9d8714e42f04ec18a7e1652728ce5103813afe3608eb89c7700ac05b8e3a9d7b0f4c0404ebb804e08023a6c74d042104b623d812c9c6b1c0471a4e8b8e023a2a75cc29f0c3d3ade6ee81fa9d3b1c440094e2d8e6e38b2748c6ed00cd3a3e0218e369d1b0d1c1bc4e8981d604da740c52d1b711ade14f86b7066d39ce3c684228f531b0414f83388ca311fc3d486509c7701fc37e82449bb33a3c0334817835e1c02409c29f0d6e0ce20b2c0d302ca20460208e36901f1f0c288480785fe04e23ffc1471c750bfe34482f885ef0bdc32b82fe810701d404147fd81923a723fdc0c308451fde1f78e8089ef0ff427b470d81ca1c323f9c0751ce51fa60248dd88253069409447e7834a3a223f1c3ed1d191f7603a8e9080cf013c0334063809e018a034c04f00d10196027806480d7013c035417b80ee05ea107c053041d05fe03b817e86f301541bc407f80ea01fa1d5c07b07550dde02a837686f701541bd417d80ee05f210ac0530429084602982108427014c109412d80a204b2095c0510255)) (q (ReplayFast.packedGroup 6 0x27148078a8ea2c7458404b8e9901ba0f9a8b0c01f015a098a8afc097075e0ecc1248185049a3d647df819d09a603fc07881510caa197418d915f002a016c08c816705fa0ce43628869111e21b442d8ff31f09457e014910f22bb012413a515b821607428acc43320f1455e28a8de30d29446e2f28bca902b20543495117a22e446a2e9c5330bea174a8aac1dd0ac5446e88d8976a2a7098c8a8c0ad0051453e6d59140a293179c3ad5139886a0f9a373c6630dce395288dc4d30cba0c6c190824d08c619647ba83b3047e0e9489c914922361b344c3898d13123d242f387db103a1aa4331866d15dd446e1d9914906420e944c3898d1302446c4be87db103a39528a6cf490bce1f6c8a5c81d0d5145261d286c5065a261c41f8029228e260c4c58975222b14bc88a8da4a27309241d79139107e02ca8a3c1f90ac5451621985c10745450e4028e5ca273023c89c51418bd63f4a89cc43b07cd445e88b9138a27f198c2fa853321be174a89cd13912ed44f60bb8826a2773c548174f699ed2155289cc3e7075e20fc89bc435224144d63318db8a2671a5c32f5131851a0ada897c8030d1d3ce679c8799040a11ac896c64d0ba144ae78a8f48a253080413a5127837a23ca891c39b224544960f1829504c5448e1c78592a22f0ecc04a9116a2430924059511f963217d4593511d8532187288bd117030e25da88dc9891e92263288cc6630cd22a9288bc83f005209344bb51159e2a1742824c0c32091001613e8004a063167c81845718cd615c282ac0c320a9411e1a49046a01f169c8074fd780a63f5a3cbc66d0f2d444e201850885bb030c16e432985060ca2775c40f1dd51ff61f887fca19b199c8665111806a020261fc149187d19262f38648a08706bc821510f85223f42263c44d098d3b8605e8ee0a21b0a0c12047f7818e1fda27bc1b509ed1c360a4870c8fe700ac3f950bb87d642ea84fc033213d412e079904aa21716747c35109864e381a094c05102511f7605b87dc9b7b0a546de50f7a1ee026a87ad0f5220a0272883cf5d0789441600c801b2207097405883c2a20314cc2e850ff8c9a131287ec18509a943ee0c290f989a6197418f50f7803601147ae83c6a1eb02a4055825d004e0f0a879c411053202ca878c41b0a21233603d88cd1b3e235a371c6e31b5143be0c290bea1db076c10f50eb85860be2874c7870aa9439e1478224a1cb008c00b8200a1c7076c11150e187823b0a86fcf150d25437634382fd21b7196c2ca50d98c663edc34a50d788160a642eb861aa1ab10443608506a1a713fc7ba411b8092046a868cd851b2217246a450cf86c63ef2866c4450905432e33886670cda30b2864c6870a6e163a863c0d5056d431618f82651bb5430e2ac90110c5d430602b80cb1b9d00fe065803ea17f115426950bd8a8600a2710c6631c421a9a85dc349079a0ea26f6c1e31bd942e607d84cf031d42de01e855106d542d620484cd0a0d3b562a283b50bb5186606c8ed503a1185e30b80b10c3142ce128826e82470d1c1f683d3006e3af404186f902461ddc1bb50318cca14b48188690a1631b9c35347398e72083a857cfb90d1d42b625d8502a15717f42c950a9899a062a853c1fb0ac542963638338a147195432e8300a14306cc23d812aa13f02e4040509d8d120c02393c70f0e4d426e2ae90998cb211d284bc63f0ab9425629b855ca127202434a509183aa083a2b8c5eb0ae1423e02e80590cb2194c24a508d8bd60c9c7e9508b8cba195c24a473784561cda844c8151cb9421e0c2904ca0bf1a0c82f50678ef21ddc38d8e41001204aa627d067189d421631a861e8b2f14dc2b145938b2e194c2c9508399a6051c68350818dc6377a83fc45308e941f633186a6a0f70edc2ed5079812e0f9a831c67f20c541de0b981d0a0eb0d3c1d450738f86144a838c0a702820744655506d8d8e14227d1cfa300c9203e836880f0d42029c00e80150282074465584ad0231203e407841500ba015c1d1506d8d3e1b1483680ad067202bc25184b70a1220e441583271ad141be0db81769df700c40328d9586d6364e3a986ea9a8714b42a94cab80b2015c6554d418dd21dcc1bb4cc59e0602023a8c3471df50aae3a882aa99771d4c1b44cab995232ac619805900ae32be0a18c36995701646548057187932a66558147029232a2655ccad187f05146614c39828e343a61acc5d19b6051465d480f8d8a02bc2518509101e12b402b8141014e016400e8015186a30e40e88cc5029204646554c358d8a02bc2518509101e12b465780af0a1205040538057003a00540e88c3f0286046461a4caf8282029c00e8015028a051c0e88119195d34fe6c98d411a7e15a46a14d93a0de364c2b58d94a0df15b42b78d9a9f1335ec2b78d8e901f12dc40748339f121eea407c6c50d3e41b441588330d8a20e4193880f1c0d41b6056805b00b20bdc33e82fd20d70b0c19b50698d4e203e407881ea0cf08a46295065830a066a831c05d00b618142cb506184ca0ac282fc05b00b20cb41618300a0bb08bc1158d1a86470c8c16b505b80ba016c82cc5370b29415e3d187baa0ab1bbc3bc8377000e0192829c5d70bb2163a828c0f901de066a827c263209b0b0c18d504b891e058409c421183aa0a24108504988463a467488790a08f0fac1e683a906d241163b787809f63) (q (ReplayFast.packedGroup 6 0x8148964d5f849208fc1d28f791e32357c82791c7239208148c987ed15ae2b745708adf0b523dda8e4c5d10a5e2c547a48b10a38f2bd457e8afb15fe16a47a48f77235b1f643f5504f874a1b348ca904f232617442978b01235a2c428c9c097074a1f943d98f0d02f241e41ff83c90042471a827caf515f62bfc5798f49040a1fb47bb85ab230d3dde2f3862d1ed3105483c4f318cde0c9c3544d5f812e0e945878af915b62c7c5918d5f1642198c2d48f3102f23da2798c19f01fe3dda6afcaf915b6111c5918b1f235e2e9c1d286cd23322c14270901b0f5e1ec43c386e1232646341ac83c913aa02ac2d582a9056e357a78ccf79047e0e94362904f23921f3c8e886c91e622b5c56e8adf1e322a4a798c09723be111c7988a9b23ae2c027ddd1d30d253cc629785d10fc21f94402879b0f863cc45838a990b523eea8efc447012e477c58951d195ea2bf457d8a971e3314bc2d486691e31472612480970816435c1e4867f00420d5c1ac9079238e0c5c32f51c7833a036c059504f9ef21b1404b8b0f15f22b6c58f8b21088e16a482787cf153e19a434891d3238d413e57c8447163e025c1d285e320f2105431691e10fd93de61268249047e0e9436586c723923de456b8ad315c22b7c29785d10fca1f6c3d9881d209e1b3c56a504f89c23cf4709910902f20c848278a929ef31b3c04b83a51ef2111c8e891cb1602477e29785d10fc21f943cd87b323bd474658a8b0b0a5e17443f087e50f3647427bcc6cb074a2bd457e8aff0a5e198c2e887e1100a3de44e651c995f2472456d51e5838604628f1c447012e2c9c3318693100647863cc87ad23bf11b478680ff02f2067a8eec0af0791476e04b907922be0ffc2ae91d986b20f22797caf91e5e2b6a8ebd1d31b491f3e19687cea3ab1b1c3648097174e2be456d8b21160a2c7c223907907fe0f241ac91b5162e468c8e9c80310161e648e8c7c31e61473e363900921ad473606d819ca397111c8c087af0f5a1e6c3de8f30a3930e943678f2f96462c14704d1811c121eb407f87bd1e5d471e3648b048ba7174c4bb47cf8d061b0a3cfc79f0f9d46de81984c4a34f19fc2cc518386b215728b3c1eb03ba157a2e9c333047e0e948b39183234e46dc2e9897aa32b2b4c8ca8ada8ba7174c4c451c58cca437c80c51c38cc646fe78891808ba7262c4c3898d1e92198c3f0880512fe174c4c28537237d47062d19143a32e450c40d51a38b4640ba2e9c66b0bea174c8d1914b8fb60c848a551a3888e14cc33585d30fc21f943e587b30576468c78651bf8d1e166c2ae51bd81e6062a8ddc327153d37f66cf8dfd1f0946de4c3898b0d92093412483a5131225fc4c091b70d021a0c4be89751b3e46e66fd8da4a36f2e9c11f83a523721b0c19689751b4a200c10290190ba246dc4c251b9847e0e942f1840b21ae173c1e485370fc20d5c402865f1b4a0b0c4ba51b78a5646d633f85990d860cb410f51a7a306459c199823f074a469c4c38989131a3d242f387db040a20743f6898b0cc61aa419d8983236716a431751b186720c6a8d7c40b0c3938268c084471c1146568ca8ae0a35b2bd43248b14a34f08fc8d351ab8fc2201434a51a990061a528d3c3a5130e469c4c4898b130614bc2d485d10fc220143478da50cc225d419686c29e033c0423651a7874a178c20586af0b9e0f243f0835706b2201432f82c3131636944ba5183a2ce0ccc8c151a58642468e0bc831aa34316e429b918ca3071b3436283a52306261a8cfc5b921294676102919b8fda18b28cccb05163e2c8c56d8af9162e13848c08e5b232f19ac2f586a6a32b2b743248ad4a313442c31782290ae52f368c48bcca327166c8ca82a304ea07bc7c39192a32b166c31785eb232716fc58b519181ba0ada8c1c981230626328c7c69b22dd463633c858ea31732fc3148cb8a31317ac5e3518793ae19244e651859aaa33fc2878d56a30725fc32489889793179c2fa8bc8a0830d5c012867b092a41041618136a2db179c2fa8b18a2cf0ccc8b69166a303111c80d517f88be197a8b6c40b075a10b4057917922d945ee223917b1e1945f66d58e54a2f737f4235517984ce0f9a8b6c6cb049a0e9432286c70d9e0f9c04a80290b8245b25efc4eb17bd45de331868f0eb6200c2fa87ad15d2367c57b4f5588be04d47aa51759ec6200a8b6c2cb0b3645b418d8321130225fc4c5898d22e713848445127a24e26028b6c17912f6458e4c6897f1316260c4ae8f0d0cc6458a8b3d16722d945c63d98d9ea2df0e8c25b8e36a2db0ccc1e4835922da15742b1826922bd45b612683330792006c10083330792008413a8249011e02ca8b5cdab221145a60648e8aa2cf099c8b2c43307cd458e6fd8f78a2bf18fc1f35117803608027b4cf0d1bf61a42294c7ab1e190cce88b83b3075e025c8af8f6903060ccc8b181dd22a601247c6852920f1458e8b0809704ea0a341318f2b00323e3425a81189ed3067c0ce84d308c63da413a81dd0092454a7b4d16101b23a62199d15922be0ebc1d98183099e3da48b182970666098c3418fe89ed3025c55a91651ed209d28b2d1650da13da611f83a503de07748a981f915762adc55889c51e9214bc2d58f68a2cb0a3413186971fd1458e04b916522c609d28b2c6c5224a07741319153053207e436186830cfe0c1c2e28ab91566) (ReplayFast.packedGroup 6 0x2bd44e692038a5e3ffa8dfc3a5237e2c4c566921b15f946fe8df8b011586486c57951bf8cc6487c29791bf15820d8c90185ad1399487e33191bf15e9486e223921aa43b11bc1d2898d162a2bfc5948b0b088e486c567809713b616b4827521b86c611ac3ce87cd0f121f6c86783d91e1e07bc03e823f04e546c632b91b0a4330b0c8f052178cf6197a90ac2bb063d3b360c58ecd0639484e11f8f0ea4231394353446f8d8e11ba907c7d11001394e29686651ca52a763328a9c9e73178c2e587df1e6111be79c846f12de48360c284d30cb219746ed8562a417196c6ed517d85862a3634382fc90f3133c32f446f8d9e11bc79c88790d962a3243cc46f1e720e9443c896f030a3efc87d86cb09a608fc32e8f0f06361f6c190881d16122bbc72a8b2890f31b2c589446f9e72295c23783af1e720e9443c86cf14ba25bc522920b14a23efc193880122fa293243cc8790586214452e896f030a3efc87d831b149a08fc14b83211e1e02cc3ed8df5103a39545284879858647dc4c18879030a43ec18d829704ba02cc00c91e5811a06748f2819ea4173694522502187b240842ab446f9e7211bc87d896ea07f0d5c81f52078b6e47ec2c9864521923892900c0270036481a881c5330bea172a237c46f1e72440c88290f512f606140ce819f02d20462237cf392206480487a823f074a295c5298a4912de0d8c7878185033e1f8426980ff0f36110c2375209830a166432a84d2a207008c0129102a40344149008027240f0d648535201878637540f581dd23fb17042af51eb808e026a79cc6cb1e71458e90283389e733ce48b191fca2b70a8c1374f398d8e3ce2817c59f205d3ce679c916322b61b3c4c04f39a2c6456c4c38f3922c6456c8f591e92401481605480b1055a0f0c138801b013548064c5898d0cc61a4c4008dab240225d41938f311caa178c2fa897d130a14dc2db91eea4030b0c18f8319099e0c8472a86a912fa178c2fa9201130947ae8b1915b130e458c8ad898b22c6456c4c1898d12f214bc1b191eb2407154c6db8e5ca4031a1c24a82f30b7a164a79cc6c70d963ce28fed15b12f53ce68b18f3923f947fe2e0855d0aca0d640fc8028a3fb456c4c351fb8a6e16dc2af4f399e72458c8ad823f074a26344c5913f130a47e629b85b70ab947de231818709a54096812846aa3eb0ffc1e14f398d8e3ce28f9c4e50f7d3ce63658f38a3e30d8c6ef4f39874a458c8ad823f12f6262c4c3898d0cc625e44c183631e7147be342858ea3db0b0c7d051bba3762c8a8f5c5ad12b947a61a884070785479e32e831aa2b7061426990f908c60d5c12683c30d9e02ac6ea8091033e456c0ce5163866643ec7ced1e722c61b1c19991df1f3a0c7c161881306720ab48f44f9da2c60ccc8ef8f9d031600941e4840b07ce47a43208e4b0ac947a62e08644a3cf458c199831923c7196c7ad4ecd83163b325eac447088a2f528b1c3331f3a458c18e831f05920b0c363833901620ab41e4911704dd458e3658f9d02f21b1c4bd83a522c547860c5831ea3bf0f6c3218270a3bb0c1c0bb4f9d86660ecc1d790f90d8e261c0c386cb107e263474b8f9d23ba09bc13881df07b60c64190829f0c8a166c4c5875b0bea16f44c251dd9d2e00a404a82709f3b3a5c7ce80b2a3ab1a0432f51af90061eb46cf51718d0a1662123c247226e1b1c8d791d5047e0e9425485d30886261c55789831e1e2ab44c687e50f66406a89bc24722e2357c83c83ff226d473e0848028a253025c12691d520f2190c8945171848e45c48e791dd130e0e944c58989201247144c251cf849a357c8ea8da309621a6c8e78565004a09a48e851dd886617041f382690ac945c62549170a3af13ac25f5171930e1264123823f074a26044c18f0f12fe1f948b8897c85b3049416c5185855246128eac01b012a47461e483ff07cd473e0898474a38f006c04a83c9085a0f9a8b0c5131bc61a3a8a9c4e517a9173e00b818a848f11541d983af09a6173c8b091c7012e060c79a824722a5471e22a84d30b9e25da8aec7e10f0e409a890c0ed0225091e0ee824704ea02cc06e90788b9f0ebc1d98185107e173a2e9c475095e044a2e7c187049a11548908029011e0f9c23a80dd22b90cce19985d3012e173c8d7818f033e06740b491c6a3931a3436851c79f66046413a8019236b0a3413151af8046009413191a181620f227a0c7ad1e8146661908f0aa32b009400d8118a3271b345905187888e44b604b904fa3a61a527ddc5f517f93de68178b1c9e5f008c0c745cf8ba60ccc2e74f19a0f20a8c20a90d89abf00848ee45cf84922e9c11f83a51abe476c78c91af0b9e3cbc7bc8fbb15ba2b8456f8f490bce198c3f087db100a20747988a930d22166c2d190c915b13eee1d291930ba214cc7dd91e31e92402458e4fbb964a3d245944f7995fa2bec57f8f490bce198c3f087db100a20747988a970d22166c2d190c915ed3cbe1d288831e5e41e41ff84390165173e8ed91af174e0e948d086cd232a46647bc91930b9e17448b6853316393de636691db074a2bec57f8af31e92179c83c8205082a461c3f682a90c613c661268d5f049208fc36291cf1e3221a483c83ff1eef10d40594f19874a025c8ea86c90f9e3c645d384472326174429586470a6646d458d8fbb16053c665698afd15e62a5c6d2880323a6)))) (q (q (ReplayFast.packedGroup 6 0x458c12e913f1fd1458e19682c30632458c05882990f9e12342815151851a09727f3c18507661ac435c8fe722a237da921c35b0051458e161832d0d06452c18051558cba1ae418c92030162140a89fc65d0cb20cb48aa83189c3b38741ee83e5073606549054e1da27e458c2b18e1d07914906284848b247e370432d90a6a47f0b2429e865ea47b0e9c324523b89ba3d046cf50698cda41a27cbc5330bea3e5c7e952398cc613846f2cde50d2548be1ee83e50c7e15742b286590cb648bc6ed52358cb214f429d91cf08e948c60bc8db4a417157490585649f733ee472e52238bd6168c316521983f61582902cdd303f547fe0bc84c4a3af11348eb507f8cfa0b0c18c831b1bda060483f51ed81fe477e0db819aa3b705e48e3c2c3065a0c6a8d8c2c3065a0c62318c6a50c6146863d787a71be5458e23a80b101560eb41ff83e7008a02643688109032a37547f386b31bed44fe23a865b0a7a0d646e083c901da0ffc918818aa26f1b3c12391370d962c8289bc247226e44fc5828af9078e0d5c199916322ef1b1c59151638cc613844c38475021a425c4925153826e125289bc2470666295c89b8987048e481452b513f866643bc4c382478d96091a894c4e122a541fe18090eb060604e2237c3271ca9091e36786c7048e41fc1e3835906ae009c1e2840b016211bc5d383a515fa2c2459484e1244a2c6c8fc91ed24422c4c55186570d0a2bbc6cf87b10f661f6c40f8f0f1f2a381a83fc46f066641fc89b91df20f2262a83fc46f14b5357e270910897c71a1c2a1865e8fbf011406780988ba713ac2708be288df1b1c36782470ba60f1c1ab8027078a102c1ff8ba706660e943ef8d5f08ea043483f846f225247b42de92190c8944a63318b0315ee248c2709097837a396283fcaff161624ac0de8fe309322bc26afc3c706b20d5c0128027078a102c0588ba7074a062c4c6846f130a47b48d892208fbf1f7c12385d3078e0d5c01280271abe0ccc83f8475021a425c8ff8af51602248427081bd0a26378e6f18e0ca12f47fc58a507f848e174c1e283c7004a02c4766898d20fe47e44c1507f847e0e9489f89848fbf091c2e983c706b20d5c01383c5081602c45d383a5240209745298a5d08de488c52a45d38d8e091c2e98023004e0f24058842d0fbe093483c8ecc8fbf091c2e98027079210b419986cf12de1f7c1648a5d004e0f2420580b1174e0f9c83f91290caa196484b8a54a29737b418c512988ea06546fb8fe706721a1c52a47df94ba1f7c52950978b323f046f691caa0ff0e942374fc18cb219548b147df804e0f2421682c9074a47e48d0853d07ce0c7c18c855d032a0c842cd907f0fbe45dc58145d3848e425c2e9809723b60f9c89491de8ba70ccc1238d5f212e471c6d1913708ea452c7e083c9004a174a90cce610b25452e161921901da0c7a84bc333048e357c4b79097246a10cc5298a5d2466368c1d2846f0cc614bc52a8f351abe2e9c1d283e708ea04240ca802906b248dc2f186090b96452c6fb52379b82195c2cc92211bda0a6c18e52359abe0b0c2198dc12462368c919c09307cd48c61f3922f832a11d26e0c31f1b820c6a84bcd5f212e48048d0922f07ce0f2416180931f8148be84b920123420f9c1e4831f012606046ea522d9a6e08bc62d5205a3be41e28d0d2012342480a8b1c21b0b3144562758bdca207439476650df8cb60c627ffc5ad12d9091e19990ef1316091c19990ef074a47e43638985131a199486f91029e2f1a1432f4247848e0ccc877896e848f091c19990ef1315091e78b833321de091c7ff50f785860cac18c4fff875e1b1c41f8983131a3a5c297866304de07bc7ff895c9e73102c3224f17866643bc4c5833321de1b1c4c68f1723d21b1c1d289830a5e11bc4ba898521ee48148b183190cae196c1648f39244143de1d2823f22293c5e19990ef0d8e26341618663066611548fb90ef074a260c41f846f130a1a1c8f6865f0786150c055802921ee48ac139823f12ba3c3c2d68f16a4571154914c04908e9469627087af10363cf4704d1a51c250cce704833315b51f7e2fa91030fbe3f4a199c6cb0665489e161867d0cbd480e901825ca12f0ffc1e48359212d472e19c8318a277379472e4fc181620eb4014833905960c627cecfc1204d0cce367833288df440c2cf913a86671b1c2378e0915a62b545d383a515c213841999227239648041e4842d1f39489e5d383a5078a0ffc7cec40b240e489456c43339c122b542378ad315c2138456f8663074a2b5c297922515b2489c5258e091f3a0ccc04b8273139207bc7ff522788de38245698ae109c20f141e380b106ae47b45708a9306720c9c1838d68a44b440c3ef921a9c131b1c70451afa35e1a3a911d1ed06720c6432b9221843e1662704c6cb1c11410625390409c131b3c70452038a7a4552704c46f1c120e945918af91642470c5824e098d961b3c2378e0924062e9c90083c908160f1c216920714ba0e9490e521f86423e3a90eca4f14a2460427091c30f662c6c40f921b8bea19ac35352039c12472c2379202a397472c7ce52039abe0f1c013802523fd472e23791daa37f0d8c7b14e099c1211bc1d28a5d149e29448e18a5a9c13487423783a5237e3e748e58afd1c122c228e5c66308de0e947ce8333012e09cc0f7921b23962c0490189cea437) (ReplayFast.packedGroup 6 0x8c14b8fe9016611548f2528d8a020ebc26a43dfa4fe49140e88e4f0232065c055801b07920f7a3e8c7d11b813dde00c8023023110a62148f76a51740cc2e5528984ba294a372c1850dc94a1e0c29244a34311348d052839b820c7c0119282a34313748d08e6ea50b1eac3e3435386a60e32941c02708ca3fa2940c41b05b13d9e7b387b0a4ff066c0ce920b808a0462869c29d00190b7623d82dc90cb02ac284425d90ca061412e869b241536be6d786929e27199c7894865a1a6219293ec5af0552436293dc4110a0549e607b813aa4ef036c0e852758702163a6d8c3a51b61496622e837f06b5219652b8865149d47163658afaa2bf18bc3f692590fd521965289275241a47142e1920b0aba457c432925d101d49d68e2923d24e71b2c52c527188120f12937c45d0cbd49b61ff83c4a4d7179c7dc5269874a3c32933c3a507b9497e0bc9202a4b308146d58f96a20b13948cb47f58f861fd2869c6c504b926fe15489bea073113426e8df29fcf179c7984f71a2122cd2793c2e3063138761d390189b330c7c7b8831a8fa300640118fe68ac305cc79343338fa21faa12eca5b04ba47140c2833324b240e4528925f21a6471c8038a4b1b32136c52c8a4908363874288859b149a1ef4222879908da03fc90c819f008e15826ccc18509a643e426a8461220a3662932c5e70cde1a9a931c5bb0b2137de19c8df6a4b3061492c526188120f0a92fd1c5030a1b4492cd0391eb5495626d8fbea38b4714527521d90121f5c2b951c594b60ccc90e8a5714920e9c3638a59238a402452a52538a6e49028efc17923bd3a7615f82bd1d3a040a90eca5114ae09741998a4b243a296491eca5d247a292290eca5d14920e9c8fc921ca4a347bc14e821e8e8f075c36b8747048145460ee9150a49b1b4c3b5836aa4830e1c8f75215847e485291fc7890f3948d63348e191cd148be1d39180a433066c0cf80cd01394276099909ca407111c6da51858836179c3164f9f8a6e3e7a7f8c3a7238533862238ff090cb14f429d924c866733841998865211f13fc7df486590ca0ccc3638ce1241a458c0468d992362423c2b182b31d6e0c1c0fd92030326007c19786b9016610a490c89d9164a4614584521999c20ccc432920d22c6366484785630aba07ec00f808d1d6e480c19780b308520f741d286b9032605e48d8859b0d8e097490c869510061eb47868a4ea4330c1c15989c915ba461456a508f8cb614f418c924d0d72423a906c01b0126458a901ce7703f648061648318a2bf06040c2853d0a76375492c924c8667338419986d0a073196c29e8dc09fcf04649224ef18b4e2952199c3332416457c31f809307ba48046cc9253063d0cce12e81850666141c85a840307b90cce0c0833307ca0f74049863f0aba159432c865b0ca6423c7784ce199c2061490692030d720c6c32e865b0596135c7f380932072067a901cce1241a142420183af07b947462048508a14f491c18c4253803e07b412980b299c3097443290a710a233828dcc0db1c2933868b18ce10126195c3598d990631429e12e8505214e1b42670d16319c2024c91f924ca14f0ccc7524f418cc619a43328b5e9d8f04e417b4d99a40602b4129924c99c3196432e84650ac606046ed4865804e006c29d90a684bb2194362825c85b339bc26e8f4084bb2194363825d08aa43bc0c2850109fe11d426d84d7238e3b1c084810d02223f9c1e180270a76370415d90f506421b046cc92190b360e6c2dd82d916422a8c5928acd15de24a458d85e50836049467042d9a00e0b6470ec68f10161f0c288841b14b10b6655f891705b22a426cccae516122a6416c891e84bb126412e4615883618cc1a0851484bb387443286c71b3229448e888650d8e097480391b908ea044408486c72482166c2d1922f246a29542b0867f1ba600a41c0858f06b618541e252418d1e200c52b87ad149a293c6cf83a71491366643286c71c3a09745288d9923a32c8457e8b25159a47445774d998cba196422190072482166c2b08ddb02f249444018d9924a94906347880314b2295c102925102f2376c18f8561047e16ec52a91558a6617942e650078cd2199c54a4e1d8932401c70e8864a00f219412e84af0612110c32c845922aa157409d859b07360f741d28a512482497c4948aa3200e2bba92fca4d0cce1a3c40188010f5a1e8c6cf8481152e049448e5241949a1374527500b95da2bec493900b15412196432845521de061423a84d7022210249204865895a219292ed25b15fe1374578525b89ca138457148658932219292cc507211d494e32d82c9214d46e655091b924a5495e56084dd157d494e5768acb15f6401458f522f80ae017405380af245d48d629e853b0a6e48d46ea838d00ae494a92acda915d9494e053922f88820e8a6ccc5af1b52272a15ac28d019e0ad2441c5af0b4e2c62432c6d10a0a47e491785c10aba196429e853b08ea0f1c084811100523754056887111262194441887710fa188427085f5074e36627bcce5d1ef149463d68a57149236d4527522fa26e48ba927d247063549369238029249706046e052498156140a923c2c9059600a239bc2870e6d43d66fb831d015243d40e8819c9c3b11d408886c71c3949160cd819f019a07428e8c41b074e48ea8b1d1d107c944fe1ff83c884bb0b0c19686830632)) (q (ReplayFast.packedGroup 6 0x1b843a1862f169e28746ce8c04a4971314786924aa55b2bfc72e875b10121b843178327169d4aae346853904a217742f0840b0da2486630980b2a2933cfc87e846107850d9e04e86cf06cd43d690c8f7286cf295c87a8a5906ce4522954c3211ee54a9e2d483270eb54a5632e8f35030a4a52952c59f0b522c6294dc23f25353ef60c284d69b6b3ef46da529b874a174294cc30f05ed4a5e0548338a52b197494c84d6a51f0c3c17e52898a5e172a942c3a7173137c62758df0a49711345de523d85220ce291bc6cf013948667ca92a2a29316a452e9149067649aa90ac6870b2137c62268df0a3db08fc8ae519b8f92466a87acdf314b5385e3368e570d4d2d1e336866f168d37d637b80849abf0cac6af4df38d9a0272325c66d09d6113432586a69bb702ac2854d5f813a06146e08df5003e02cc1d784fb21f92efe223844d177d10ae21c842b01650d9e364809c85830c9c91e409da512027452841eb9b56357a04ecdf3093207ac1608df3013a0d9c6ed409d813a385a6f9c2c10586376c87a91ed1be6293a8f6c1eb21ea376c16083678586292c1b38a5ca1eb0b0432e929d0582385c32e81851e7e135c23a810d09b6376c16182c90cb6195c428924b21ea47a4360923714aa40bc40587c30a2606f44884df78b9640cc261409d893a0b0c16582c90cba061426b908f248a37dc08880ad015200a40e883b3013a067285ec541217947960c2831aa12713ac40a42c185822942514c5ad14513c4633681252212395e72b84809c13111c40ac80310021eb46d58e0909811afe7898aec8583295c16084990d7e376c90c866309c2292c3958321063605e4788472b8cc62052160c6bf1bb6424c16091c702f23c4c52642c1859e14bc25d925d14ba198c52691e5089a48f472a81791032206c6e087f90f4e074c074848105821cac7d650938d7e376c6f99092a3cb0c8418d8e0582f23c4a6f9ca4d148a13742268da51e26200440581790f461f0c6f985131c0a2442849c6bf0976376c90c8a4b06cf0d9c1938a449fcb424c2aa46bfa51e1afc8f284530d123f940c28a4ea3cb1afc9478a4f242a061422d8fbf0636370426b84fd0656006400f80270786479405946bf8d7e47b2806d00d100147b69428a4f0d46061418d8321149a292c7c091ed25294a3e94786a3149e06146cc528fa50a293c946c185211e3662942d2190d7f1afc5275283837a049466146bf830a0c6c22a90ef253a1afc7f25273874e469290cc1eb14b9399619c829f0536164a72dc07d07b1385e0c281eb0cba0b0c165929d1e7e135c27e8df7015a02a470b8f7f0786006c90c809d02d2067253bc45d1f41213e2708ce11cb6381a0f5d28903d6294236bce65084507ae0f5908f1496376c36b8681149e295c223884f148a471c8d88179047e29dc40186950b521b1c52c484f8a5e19a46d288030ff20aec18d831902f208fc53b46d786420cb41b3ca4f14ae214c4278a45088e14bc3348da51006202c40687990ff21f0c3b38e6908da0af415f836306c20d9c36b80130f221c4408181bd0686144c28a84e309be032421282a71c81433e1b190cf0f3e39a2932c7690de9424e3e690929e233c447e249df8b5a277a8aed15d254536de6db869494ef1eb410284c125460f7e26d85e30d8509762cf85ad144507ae5288a4b1bb607ac1ef825d14ee471c36381791f161a5440187ad149a39bc5274a77a00e07ac5278a45149a369426e8a771006202c07f87ad0f8639bc8efd1df0a2507ae52b8185238e401c2978a45149a3694222880310021b643cc82bb08d607ac1b18a489bb70f7c52d4253887e19120f5c185251a48546ed831f1b8237b400c81eb23ca094a6dbcdb71ff929de34988030f323e14236844714ed3ef69428fbca497061422a928f09ae3cd494c44f1814a1db4278514b8586452c875523d8cda1134275864b0d554856011924a971f13ac5c7507f812606827bfc18507664a5c9234e1783a249fa1efc3df14a1298e0bc819a8fa33dfc35543df87be49ca356ce55067a144a1efc3df0d8a499491e8a5687bf0974529927314ae4a9c93284e107be19ec29785e72506111c3e892150d5a1eb41028ce10b9a05e411f8e17063e291415d866f0ff11ab63f688190c5e0cec35647d18bce14bc27087d1122229140de82c30a26298c3de817920fd4a0e24d8a4a9c2f19ec16183031c2e37b418f5265a536293a780c2a91e0148562d589b88fa3111c23384e10cde499440c87ad0ff2338415d81790fa141fe3d68fc49e0316ac3174a63a48a0c7c7f280ff047e110c78092a287bf0f7c0bc86cb25364a9c52c8ea9149e29343368e6f0f66207c8848e550d4e0c842f3907f14c52f6633685e7106720cc28944b189c213945ec43dfa5121b1494d83df09624a9a754c4e11d5112c690a82c30cfa12c49415215a4ba1b2c52b852f149e291452c8a4d0cde44242f3844d103208143fc921525450f7e94d92a505960f7a49bc4e109ca24da953c6c514b90f7e25683dea54b4a9434b8fe4a54b4a6c9228dc1004e008c2398464a54714bc2e652a1a2da4a7e2f28b1c9fcb3f946e0529b8d8a128c94e865d08aa12dc94d529d830a3cfc8e8d1d109ad4a6e0c287d0a5330ecc92352978216024c0cf529594ba3dec52652938a6619cc2f29291841215ca947d28d1b820c7c18d8019003e) (q (ReplayFast.packedGroup 6 0x4c5e1d285daa62b175c1e15313888a11fa988c5e32161403639582d3201a36a2987c05905a6336a986c4e5112531367418c4ca61720e4272882ea6131384704530783de442a982c45b09fe1252981c5a923663ede7db8690829b030c063814ca6030b0c79152ff8f9208147c392fda54607bc11f826ea103420470652fb80ba016c02c868725d6196c18051898a5a206440d881d0f921f143709188a13342642b152f99e52094486f51118c7609d2833c58b25010ca60d683288fcf050c3f35055812e0f9205dc0bb222105460758150824701440914e3180a238c277cc05120cd1f9e0d292ca8007051c82a871b0fce003c0018ef8a5ef010c70552f585263f42979c4e11c0d4ac609a82fc88bf4aac958438b8716181c8f74131a48e00a4082818108be04c2978c53b0ab9001605d8004a5df196c32982faa5db1c9437545898b12197a975c6870b294ae69238da3257200a2974c53d03ee157a8b3d16704c54b9e2fe860904c54b9605481d0a5c706840ce80ed1f6548660c18105033d2fee163818e8ba7174c90c8bfaa5c334bc1158c54a5bf14f48fe526f8052060492750cb88ba0d6a098c13101f93a8e344926e995f0414751479ba1961e6a654c27304ea0ab41314c33995230f46578c32a5bb115c23a52db8bfa17728bfc68522fd4b6624581d09e5f3cbc12d4f39885a3ce296bceab222613520b5c16b061d4b5632183e2898b060c262502b88b640aa158c0b105614b4e14682930bb90ac605582b0a50b07741304f0781e604da5f7c0231e0d2f6e5ed928517dd4b463d58f3ca59f0f1c966c53b0ac54b2e071812aa5930a5c13152c786ae0f02962c13905f9071e29c81c6a587178c2ee416385f2058c18052c18536088295fc29f0c414af61d983dc900f201c17b52bb88c6060c95d926109ad4aee26884d30786060c6ea52b98212060407e819b02ba491295bc6872556197a82ec02d00c9277619389dc9d8f3b1c622905d1a2d4ad617e92b381ee197a245c0a9066d1216242848aa5631a248bf448b8916374a955c2c52555124624884870cbd44ce05480ab0c413b1e8998ec6838f071c2ee52ab858e00a2940c29d044136be3318daea163198c858521989ca2f6a8cfc18309ad44ce11a8229189543e662f8d59045e34ea842c68908be0b1c32f505193c613844f24fdd831e067a4a6c09707c5251648e84eb123524e615489ce926f24dc4a284eb1271250e4a684dd12853b1e695905d18a137fe1938b32977f19f45df4d4581de03c432f4c1581f244ca5a3c663168d302e05581d0980f03ec0cf4bbf858e0be25cdc0f1033d289e0e180b2943f131c695823318a11a860ce8169033d18de1048de0838f14e42ae81c70c6e467c8fc86d08c6f14e42f0840b210a071c3018dfe8ac31a846b844f9944e082460a41c78a72178420586cf038e402430f44c588c6134a0e3c5390bc2102c36784f90042071c26281f903ee1b34056829d053e18dc2b04a1d861e3b1a3cdc66517d918de1df80290306118c28c84d28ac30f04012818f0c6e0bdc2b0830e8c6f127c25a8138838f025c80b83b705260adc0e3903689f309cc137808b05260ada262c0210d9a14e42f081f703f213142ae44c7846208ec62544c58d9e102c26283bf098e118c01480ad0b76187a263c3bf081614e4263860f0af2197c1669051003a3caa263c6cf0816187c05680290306134c27c85210d16414432f44c5881614e41e0802506ae0b3432f8579093e1a2a010c53904a21774010818521f20c7414f86c11d9d008629c82510bba157431a8d450a7209442ee85e1081628741e083570aba18dc2b180250042009c26383a52556184c3059219043e022c1388fdd01b206740d086c502f20c1c50f84c509322b345778b2525022c22262c0ff1f6612945df84c50f5e1e6c2368ade943f2e6c50f8bfb16a2302c603841b041234da956c327109d4aae6a285390aba37fe34d86d09a8b14e412885dd0bc2102c2ae86350d9235142dd8dc29a8b2874263853904a217842ee840b07820d5c2ae86370d9a1b2431a8345004e2eb429185270a322bf41838b29169e33fc6a98d451aaa355c0d4805500f20fb406384eb06ee1ddc72082770502087c6954b4f964a0aa44ec4a1d8a7209442f085dd012e451c80b83b504e60a4c31d81f7056e029c06c802903020672263c53904a217742f0840b074a178c1e08021004a0d5c2b1855d0b3618dc5a786c90d9e2874151826b05263cac0d0819d02f21a5440187ad1bfe125c95692ab098e1d6c1938a94a5572bc4925c44d098937fe7d992ad09423c349254a1d84a214e42ee85e108160f041ab855d0c6e2d3c95782bb0d9e1b242b1859b03de009401083a50bc609c404585270d2a20043aa8a1d08ea125c2558195063a401c190875b12562bc46ff8aa4943b4aac50e52af90260c62955d2ab096a49fa955c59b0d2a200c3d681791e1a127c925cae1098e2b4250ec0b30bc6166c3078a1d15fe0cec3ad46378042094416191b11f420c641958eb9016618dc805c08b04e12d3e29c82510bba157431a853904a217842ee840b0782158c34683070aba166c0f7802500420e942f192ab011609c415180d92392182c34a880310121eb43708a1d0c5e2d3c2578499026e140c8058b06980b1af432f4b4f833a06840bc8fb3094a492a50ec6951012) (ReplayFast.packedGroup 6 0x26a76fc0b71dbd479e89b841297d70f349764a1197d616b450850f98bfa479a38cc7191df2003e00783769893287c6938d3b0456317a50fca1f046608b46224a1f9a2e08e46254965943e43e2477c96511dd311e0f790b292cb06f44b24c4181f2062211bcc47046e4dbc6208c47046e4dbc6214237988e08dc11c822d189131061188c409e2f114c78b537388361452945c3a7251612fa3dcc6570cb6163a2dac02b0b6a30ac3dc86f2a6e334140a38cd0a6df08cc11d82391a29436e32b90daa69f19fc29f934ea6db009c01282cca6d70094230818909ad4da614880b2a6cf493c12690a6a49f00a40c3924ea6cb14e4012825105963ca4761831f0816061c1e0536384a242cc13980cf01354d8629e81f70ac51a8604b90790d42458c1cd92f08d4341e404b8185033a1a84727535f86c6409a9aec40b1d714d6e9ad8ade8257038c0d9812aa6b70d8c566535981861d428dbc4cd0a053a6e74d883692a33a6c034494381863a0a49bc937128625426fbc687060136ee6fb83a71b7619348db4df7874e37da8b8c38722e14a4629f85dc8ce719cc94842d39a7633741698d6aa47f179491f9018a6af14fc30585dca2b708fc8ad5355811609d23e6c2a30f994d4e1ab84c9079144be17e92b5205a04e27b1cf63225d4d3632f859903ca4d329a8c24d063d4d3e305858ea69b0a6c176821e88bf117c01452f588224bd268cc3b721f9313e33f860b0b21311e68c8c4f188d346668c822f0456347a68ccd19046a34b29a5c04f018209e4052534989c241f26f3c66709ba379a72bc66d1cae1aaa822c349075641141b54ff9889a3fe243cc879063d4d1e3348ffaa5b714fc96d40f181da03c42694de98b3a17ac3358de8886f10dc1ee53458bfa3bf27dbcd630ada34ba760c3b306b53656018834907a23654615c0b700cd1c260d380c70e11307e14c8262983b28fc6938d59045234ea51fca3f046e08b46954a3f9a3608c468b4a398c9e120a51bc61d1d82187a518ca2b183e28c451f859d147128be7db86329457307451b8a2f0b4628aa51bc59f0b5228da60ec5a70b5a16bc60e4c258086481260fcc2b184a169460f4c2b8b4216ac615406b847601aa9a1c02f00c94d0614f861c85d7089411082eb03c94cfe0118112a67b00ac03f533b81ce04aa99ccd4502254cde6e98f04a66b039c0bf42558c1e09542ee53339fd2096a776c3151dd94cc61a783f306f14cbe015806481ef03dc09f532d80f201dc634532b8ee21bfa4d4c0430aba080247cc9a9037a23e2994c91f1236139449553278a6e16e42af429583c60a5410f5325a1da010c0548e36a64703cc09c53218082046298fc0d303a14c76203835107191cfe2b582110e7e1ee42d8531b8bd645042d287f185521fc247ac4e5037a23d247fc9af037a23fa98cc2931d26370a1fec3fd07e2144216dc05100a60b6a987c3b709ad4c36075813aa6170a741124e818cca3a0297ec4dd0a251b8e3718ddea5db0fac21252838cb2134c26b835924c13fbe7f786aaa02318b48088552a47f0f3431651e78a7e1642277c4ef014947763eb881ca33b0efc2685097a282393488547cd8a5e1f343ed92fd0aa940368ce85ca9edb0f6c7b64e8b8faa48fc6ef4e3180b2493c0798028995715bc2b58d7c989b095c124809c9873036c71e4013869200f40094a1d832a062a382c04f0e0921c60f2822290b700b407280bf107305fc9768064906f0fcc1a78376825b06cc09648238bae4472410c5390bb917fe2ff85dc8d331a64436480f8d8a013234cc04d0d8a209c34c82cf10ee029c0e890968d33013442d80afa0be217a026c69910ee016c02c880f10da36a44008dab11263954190804d10b60c04161885e809b21dc0578509101e21b4449804d1b5220046d58837104501366d488011b56395427290b10516208440587c30f46200c3cc866700b6015c0268141095e21a42228f851bbe3964288848108fe20ac0d280c707da390471886ed201a313241bc80f059e1a34185482380b613944118e54906b14fc794480f90da21dc447889309ca203a36fc66d0dbe3952418c18523cd208e9878d388d33208c34c880f111d20be1f881bf1d151a66411888f0cf619dc43b80a7003a00542568699096e04640e88cab2615208e41184db10ee1a3432a882f1062224c340886d09ba21c441f8f3f10bd20c642d8877015a029c35184e5064e0ce443684a503a2209c18481bd1a0920be3448683261a21b2411c877015e20bc23b88230d06142434186570caa224c41f872b0642217c79f831b1c0a21c2415c0e3089e1202411c8770cc21a4c40587c3105e200c3cc8823105612bc434482b8d1a016402b8f851056144a106c20d0ae520ae07f882a905f208c252886c905706dc8ee48238d1a016c00e88390e560c8441186891439208e415883910461cac05381d10d1a007400a83091956046424c8327113520ae41188390d46029c0e8868d015e016402b84770a1220ac184882d99b630e462e482b88ee20e4346805b003a1cac1908a1c904720e435188770caa02bc3958327105620b43438689104620d44178509106e3cfc4184839a50620e4340886c9073198441c8876a5074a0c3418892a50721dc05381d1104e1a3484bc30900b24a0c42d4839a12e20e241bc6610ca61a4c85888030bc617d43d688371b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x22143658b210dce36a485888031002202c14587990f461f0c2578adb088a420472c8f850a220ff424081a701c600ec0638e9f014917ee94e8ab4853b0a743658b210f82249414e862315d618c45828b231102221470690b10e56202c145832123761f0c55a85130a220ff41618709213a1d8418c938f0bf51f0614e86cb0c622c140de8e5916410a765758b23163e1f0458784a316420a742cd91430b762c5a14ec4a316422c7c591829d162e4ef48a1429d8d0a0e1c29b9059053a163a531c2c30cbd27560de8512853b0a7453147c1963e1f042d589d48f831f044ea540f843607b23e0c631160a2c7c3e091938836507456447c18c622c1428887c10dc20aa431951898bd646248cb46318c62464a8dec2fb229346f418d46318c621b2459146318d9e2c7ca0a863094c7104430e4631956a18c426d90890642397435191bb130e0b0c31884db0636061457c9093102a2bac223940e8ecb111c70084c101fe298a318c6cf163e50444c386310d922c8c3668b210cc61b3c8a483430eca2014a0b8690a29306dc31886cf163e507c3648b230d9a2c843318a57156a452457c94210576195c32d82c3153e504c4008dab0eaa1aa48a086ab1bc2178c58b84eb040e16641c38aeaa843507c52b8ab522922be43668b21156a1b245918e0d2126127c5755149a3ee43f487d81851e7e452412693e506ae3752318c9870d922c8c55a832123760b0c18d81790d9e2c7ca0f8ac90d9a2c840c28af91c1a200c40490930f321eb43708aeb092e2b6c2238e691e1a20541e68630a83f1b3c58f89d505521b3459085af0d922c8c3318ffb10121b84319941d882a261c83c8a56a8374b8c13a5419a4fa2752a0bcb1f282b16bc4ea5413963e4d1c4ea541185522752a07c49715b550361138da106314dc69b88c5499bf344c66f814718c1502e1d983e4900f201c09b54098c163bf2a03c5391eb5466e2f3919b204d50162f085db0532187aa01c5eb2021090e03c8242a80303640e852938b4a4a4a9ffc25903d94ff617d82fd053607929fdccf91992051c62542278536089a8a7d14f0f8d4fe61548d58a7ef14b49e753f583de394a9f8c3ed08494d0601b836926560202800c52b0c8e40042ee46dd80aa1b72921ca1d0b2140b673e81fc8f53372c2f044a18222490a215c29f0d8206742088337030a06040d0850b21aa10ac00a849702320a7c3608337033a061486a84110942142a215c29f0d82067419b818521aa10ac3678ebe88570a7c360819d066e061486a87a90822142c0d0831505864d0429f902d0bc24fc421583e680070fb400153f3834a07029f8c3c1094246529a0c29f0d82067419b818521aa1044367934090b7052442d53ef8cb615729f6c57d26154fae2f392a2a7d3170479253e7847215440348d939b260db27dac3f51f6935069bc83ed1a814f960ce804503354f8e0248047033d13660bc84db097a136448e51e184a24d9401091e0a7c31c1c95f8318a7bf03b40c553dd819a4f6e022809a9067138441951a192562a945858af123422bfa60dc5d318350986013825b04c20a6476a53d98a8e4ed2839c5a90eb51b769b783fb0db93ebe01b80b91f5e05fa3cbc66d2422385c3cb881f028641ca9ebc25104e54f5620d862c9f770d641e34bff98063eec5ff53d3a68a4b6c5d690529ccf16bc7fd82a91ccd4f462fe88349d93180c76453cf86c6154a9e6c6c90cc62bfa9e5c69502961c7c40543898a820e242c753c9870e41629e3c0250036044a9e2c4090165303666c8cb9028a316a5f8c4dd17e12fde5eb84e517ed2fe65fc84b118192fee1618bfaa787195432e82faa7834a042ee53bf8a8a3a8a7c8c3a71f22130a808c59d0a5a40429decb170b462c7a849c44d21254eee1df85daa7730e9482a5015a52209bc2f19014945328a460953b784a21782173c2e70d660ce29dac3b70bc14ea66d1847481330f741f280d10131287632d865305f11e0e14f80b28e5b050408b8c328df703b450e43a9818a4ea2003c3ef017a0f3c25e817f0e5a1ca43c186fb0752001c0404ee5818e3b929d9c6170c3e102c2f053b187623bf227ac50f09e94ebe01893789d2300c47485061851a41829d6c2951c4a09ca0f9c22b03aa00bc9bc81f30e6a1bc29d5ce8d00621dec379937883cb079411053a984fe3902746c3ed1d194e9e29c8562a74b057409c4fdb83523f6a3a2c0dd0e8937fe2088dfea36f10248db53a38bae307a9d0c4030a2e140a6edc6c11bb54e7e07c80fb0b190aae1558efea0871ca4821539d89a60f229cdc31b04c516362c2858d0cbd16262c185889b8b06a46e25399858a3f045f1539787e20a2c720474585261d129cac15d1c9d3be677c8376a7273fa4131470581860fbc382539187f211ec1bd538f8ace3fb29c6c40f071906c60d8937ea7170fac1a483aaa71318ac5f5538789123f7a8b4c62922d14ace07a92b29b8b0fbc6e253858d0e0bb42c2865ea707015c06a80b2a703069c13e8700a6ff01e41418e40a6fb101436085170a114dee1488618a6f3030c033474b819218ac2134245850a09143a585faa6a710249a95377899a2e9a6ffc6c11fbd15d62bc8574965f0c9c5974b31864e2cc25bfcdff16fd4dd6252830ea51711349455083a106315a748c0c31d222faa9b7c3471f31419e20790670b16009c1c652ed8032) (ReplayFast.packedGroup 6 0x14fc18c85cf0672262414f87c4988f25bc4bb8251107e0b0c18c832b1d0242cc9eb80cf01663fec29f85cf13123b2462385de9ff74edc2058f289d0325dc4b7825105860c64190898d1d023ca49ef85e31316198c354881b100a42944c48ffb12b942964b7897727a2261495d895c9d0325dc4b78251107e151c29c853f0b9e262474085df0c023a5c9e58fd3808e0802740c53f0b9e26242ea87c58d9626144c585cf131225bc4bb8251107e177c4108f291306196c18c87c512ea46c419593f5188f09448598e9707620ef49b180171d991f162cf82cf1d0207bc85982ad2149173e4c2896f12ee094441f8623255e47cc32d85391e960c644c187c51316311c2f185eb0bbe26341978e8103de42cc9eb80cf01660ec41de85cf26c5311e4c5896f12ee19948578e810546311a3e2c97712de09443118985255e47cc32d8319064214ac4ae82a9282218bc3f787eb0f8a36ac3398fd312ea46c44c654118bd61b144c652af8b4a25728f9c97712de4edc794840b0bc626144c4883f2826260c8f9862f0fda1f2488581ef21664f5c96980cf016547ce4bb896f276e20fc15193cb2166011c0f78e5313164abca0883bf248d41ce4bb896f106a182c4c685e320e60b0c4ba8f31103a1b848f985ab12b947ce8f9862ea0e725dc4b788350c1626342f1853f04a20c64957832120e6262aa09c96f12ee09444c4853926d6178c4ae82a90c5e1faca098dab0c162634798897505861a1c7a58f9f10f2369aa09c98912de25dc9d3895d05524dac20585e30a7220fc4c29413077e50444c58665215d504e9b5853904a207e40fb9247214e00a47a58eb901f63012a08c96f12ee4f7c79485e3276e1b144bf8975074a263479888190f5a1b344c091811b3e25ec24d897ca55f4f7c7948251255d4f7e9db8251244e19f416188791b4e3d2a9eec547049e17729e5c25104e143262dd90c8a62b102c98a53bf830e4e2623180fc9fb703249c44f039eda3c0c75e481780ee205a739c3eb018e3f6c7394c4186263102155c0c104760aaa8d1cb0b09d62b9288ad1151825172e1e685ca9b5b36946d68f309e2b468c78a9154936b44dc7964969936a25ac2cf8968936b16842d689b4a77b04944be538f9b2232ac69d516987e245a29c5c335248e3662031c02d017e0524031538780f209e472049519d9600c44a851cf8b82473a9b5c25110414d2e32b865b0b214cee04b9162a65f0edc77e532d8cd61384355424383ae090a97bd2d32321391620d86328e9f02ec3a78e44a57719942d386909fff3ffc4d951bb817a46ea95ac40b078148461108fed051e09b28e7d1cf0ab947ce154895ca39f3ccc0fc856487230e442ae51bb879e0fac041519399ba331c2a88cd2a2ef196c9fe4287850e0a0c6944f75861e4ff26a0cd071a1230f467b8d0d068e00f46a04ef3891a3bcc7ba4b2f965e2dea8bac6570cba4e4a8abc0f5027d3fa632d86570cba3fa48928c1f0b212d26334866316912d965a3867516c9450e844833d22c1303e2e98c0e9d67036c759485b8346216a1c5c5bd071544e63369210a1030ecc9b5507580f24d2a035c0c100d52c5e0118b16800b06b40024fd9845e3f6282cc3f320e941061e6938a9edb0fb476542b584ce0ad21c4c685071107fe13481fe9ec710349c34c4f8a7e313a12ac54304a93c7e05b932e985700ac615415982b24c7a74fc3ff1ed9208e20588228f371a343cd4e5f832e4f72705c19127bd37c603a932c9bc7015c97b4be38812141a590c2c725692c7e1a89040962f005c95d4b0f8cda37c23cdc6630f352c161628be2848f171c1234af9811244e2575c0491c152b6e0d5933a924b01640ee80eb009200a414b8def1e3e0c4474493bf02712216017823926f11f062668dd085330a642eb8f1e8c6310bc3038385240d0c8e088810921790a7614d822484170d8c7b141bb8f822c7c363820b164218c45828b23053a0c8c59181bb0c622c14289820b1bc62c820ddc631160a06f449281bb095e2b6a0ddc88515d61f0458f8631160a082c5908467037613948bb4ac98a2236c425f4ab58cb23d6a442c631160a06f4252892491031994349482b8682455a3e0c20b16425064318919316091e7e8ba86948ec30a9c2f7862e8e170a8c20a86328e13136c87742158a5a47c42ce879f279d082e362821504162c5c5918631160a13943658b1f220a207c25b87c313aa2492105c4ad04162b6a369d2f10aba196429e84751e6a473a2fdc125279517ce26d91608be3397c6d4432389ca13845758af9130e3efc55a420b841612dc492420b841608562518aea841718c4582820b042a402458742158c622c140a089d50f7a1e647c291f101fe2b2452b898720f23e3421a81d0841713943628b22837f0a2410a41bb95b62bac22286670c622c1444088850d2639644018801101606f40df81bb0f321d543d187c31f0a377c240847f1056144401d834702060fb438587730e2a1b4c3808e8d0252082c15e832287fb01c404580de853b136c591866307fa18c414e84770a0a18c423b85f108aa17ec4c345f196462b6c3188b05124a06f48f980ff156a4a1c4c343fd8c620a745828b23110222141fe8b1f096e2c843738da92162200440585f10bd617cc3d187c3095e2b6c22290811cb2144423f87090ef63a321fec1410c620a745828b231102)) (q (ReplayFast.packedGroup 6 0x19746cc52fb812e067236fc1250dbd45c62f19170a5eb179c3e652b98c1a183c0594fb18c1a3ec42038efc9ac709c46e98fd299a31f1c3ec92a2996f19fc85e865e85bb334462a8d691ace32dc6b1802d05b936066c08c93a5720f3c1e68c92a57335bc1e98c949b03325c6c083d11ae1441e6668cc7046a30da71fc1850dca38fc7409106a56f20ac319470b8e1641e2959c3b728114abe87d82fca557025c7ee529584de09cc937c0cf056d493e9919244a0e73c1c9224015802a41ca879c01521e5335e00a8cd68afb00542be4c47802a311a22fc01508bd2bae00a8aeaa39f00548e75247802a4e2a191c01506453ace00a8eb28da7005436947a9802a1ea2250c0150941487600a93c4a17b005485e4ec9802a3b2271ec0151c791d1600a87448f0700543c15215802a4ea28ffc01526d147ce00a9366a33b005495b513d802a493a799c0151e65429e00a90a69873005461c5131802a4bd2887c01524dd04c600a8130944f0054513510d802a4ae287dc0152555437e00a92949eff00547bf4429802a10a2838c015248d3a6600a8e989fa300547e84fa7802a3e9a831c015221d3a5e00a8e969e1300547844f2b802a3caa750c0151d41373e00a8dce816700540594029802a00a26d1c0151b45417e0c291c6a0b74c8c17d4ff390da3ca27d1c4dd0be13dae0de93729ddb00547c6907918724152768c23f0546405a756c5a91b95396604b9055033e0e948ff4e2f812e09ca3e6c6e10f9a18ba6fbc3a71ed5372e8df91a88113005498781871e8a0edc18a87a90bbe373c21d808907c5330612890df276d2e6e0228474906320c47de489b8cba3ef2447c88f062a4c3a449c4111d59223e1db93b50bbe14fc75f48899e8a346432c83b7276a3bb426a487d802a311c8ce802890ef197c436c0151b9521a630588348feb1fd49ea485f806202fc7d14851849a025c428835707c9214600a926f00520c545cd46fd802a43ec79f824d188d075e00b809104e6063c9f14035806a075c03f86fd2219212606c9130907f086c90a480f81d604e2057d2b3027102b61a38368814f0f3425f405d987a31742878c5a803b0aa48d94015803a0054407830e80b70c848f2405981ce3b4202bc3ed06ed01362d1805c803f12ec1e04015909200540578868802b1b3c00f8015003a21a402c8201009a0c0c05680a700b6015c15b85c5046d0176332887680b321244348059003a0c0c4474059809a21a443e92bb100620041028dab10a220fc42f802120be0b0c0dd8f97112501364348687009a16ec82d404d809a212444d801d10d20c0c447805b00ae02b4053804d056e007c00a8201109208dc2cd888900b221a4343805d00b6129443686670d2242bc40085e31b56166429f81bb10be3dcc82f8892809b418c25a804c80b32124434832125f616f402c889b8552222202cc05b10d21a1c02e8059064237dc32d85990bc6129497d85bd0b360074181888f111221b433390ae90ef17948574869803a0c1c36286cd0099209e04b8274809b12940264699813e0192236cff308e1007600e8827095e21a4407888f003a209c23684b510ed11b600e882708da1434057c4a5015e0132236c46d003a21b4252882688db007402c80571b521114401879908da03fc34c81b722791a662228da910061e642368ddf007603fc40587c308ee1434233801d101e029c02c80571136145434c89430dd612e47178177039e3b8408180e301ca31940c98cc09137226c72c469980ba016402b8c3708f6316200ec01d002a050434c8467023241c402c8057002a050400e84670232149c619469990d2050424c84a90d31203e36684a3101d468e296921ca0c716f483151758c16469a869d07b0cb23d12864c68d0971429625193748aa714b42ce8552a0e719746238ef984b20c7a740c2511e960c7432d82c310263ca2739c65f062e4cca44dc6670cd2226a71fc501217d165632d86570cba165486987b89beb0a5c8ba4cdb874a367a4d7cfed21d50cce94983330c5d268e2f285cb8b9618b22afc53d03b6157a393c72702f5267e4d1899f09d626ba639d25d23462bca611cd110c5633fa38cc71900163be2600c07500f631ca5fdc4c908124b1a5e1cbfb0632063a5d2c5db19b52d262878e72935316bc9fc47c587f60dea38bc7170ea60daa3aecc2318022f0c9018ba48eb3199c5a44725868e1c9222fcea308bd0e660ed839907421d743ac81db0086015c871812f04023ccc4d4475d87420e643ae90e303b64b040ba92ef13511d761d087c48e4b01541fd8e3e865306b4194875d0e4a05f2301c6030a05336e892827099af197c623c46308c200a23e2c1db0eb3010c1008537135115f61c0939f00510e660218e3701523f840ed83990afa160c4d443998f8a0e643ac47c5a64a010c71b80a91fc2076c86482008eb3010c71b80a91fc2076c2c289a88c6f37d43c740079986330466b8c6519b6068c00346038d92142a2ffc3f10c52109a2e7c5c31db1021e04385ff0a7e173c36389888bff021c4b7897704a23ca42ff860b1d01021e4bb896f0f8a3ca4301898d188e25d433783270bc61aa440d87591ff64edc128883f067202cc18c831d05760b2c164818b077e493c4ae808727ae4f2c31b81f90c7626144c190731311180e30786031d03173c4c447c5988e25bc4bb82510cb6) (q (ReplayFast.packedGroup 6 0x8dc10d80710d0e166c0bb80ab085e0e1420486cf1f6219142c78505056219642a084d71de6120c4bb859b0afa44f2241c65909ae060c4a68483012242f2779c6590436166c0e78193253a058c6544177871201c49b484a502ed120e2a081a1162e042c85e42378b364da40388389094a08da179c6cf0a1108de9fc81778d9e41b20b1c399074501c60b1807112ee4da42fe853f1e5225ba038d3690906058c4bb913709fa4da4363848302c601c44c683210b3636bc2f1941d0c89058e0b1807105e60b8c176821b043a4da41c484a50d0e166c779853f1f6217f42c78a270b1a36cc11b887d00de05da779c48300e2058c10e93690d8e3bcca0484fc9de7120c9b483890d8e1b3c0b18071043a3bcc19b4f5f885e50a26f6cf5f1031075e74b864480e337b44bb807109060e2434393690b3613140eb8607070a163c535d0bd0afb01bc1d141d7871201c42628ded02c64da424186cf0436087425286c70d0e289c1fe81d70bc62dc4249ca6b266629420ebc59b0c8a3a542cd819d0342042c85e857d0b1d01c66f693690906058c10d821d0d0e166c03892db0bfa4f4c12d91790c8901c66f6848302c6086c1c4868726d2166c24981d700e2181c1c284fd031a19143dc858f075a0ac432c94331baa04bc07e816f05f501c69b483890906124c0b1821d094a02cc2cd8071251e191406783e683af124c6f68163224a120c34393690b36435430383850c8a0ac471790e503ad435624981630906087470a80b2892737b49b484830d0e166c86a849312ed4356303838509fa3eec2c74493a6d21b1c1c484830d9e124c0b1821d07f9075e2cd858f03ae42f26f6c48302c608749b48389094a1a1c16190d51bda166c29f85fd268a163c2c684cf063537b62cd913709fa02cc0388ded251f419c1d14ded8b3637b432250d58586120c0b1936907121294343859b21aa4a3c29f85fd0b1e08dc2c680fb06354a3e89b83dca1ab120c161831b26d2166c34393d30712058c10d821d226e13f4367859b016601c4779818b002e15f41d14ef387fa027227ec607070a104a1feca2701663a5c1fe4483a6d210bc0b1821d285108de1c084650b19058e9b486c70d0e166c3678ef3046e058c190848309fa4352241c389094a120a86ad0d50c8913f619086c70b360a4455d93672821120e1908abb18e61caa0b1c3890d0e166c0b1806f251e057e17c815f0601058e9b4859b0906058c31d934a82c70e24343816289074da41c484a50d8e509c2cd869310021e8c34390f9046e3bcc322860916e2120c582939309f94a3e86d838121f508de9b4859b0d9e3bcc363868721f244dc9478321065608dc87e94110bc650666d7898ca82343e436385910cb2504211bc3890b364da49fc838b00e208dc1d14a0b82e6057417e4237a8320f741c0859b26d21a1c87c838927f20e2c038832105861294a0a85e3284e166c774846521ca08dc3498daf1006285c5058a0514661e648f854198b364da434390f927f21914a0ace97284225ba947c6870586058c1c450d58bc6479a779d369087e166c9fc838f0b26162630480b289fb508c0fe82371371124e52e8a57149229445278ff114950e2634393690d1a166ca0a8389092610bc30383850c8a163c36384b9091a13f405880ab0562302c9b4842f09b61a342cd830f25de0c8419b872b0b1238dc1d145898b124f944c64589802e0c540c5809125c609ca249d4150d1a12e41c484db26d2166c1c3849305861ee436385e321622aea249c3871de60e24a0a86870b364a3c2c784930d0e1a3418782fb21aa116c2c44493892616226f6c3191d2e37b2947c3891de608749b4928f0b36160c322848d0a7e136ca0a86870d1a0c3c17d83210e561b1c19b942113194a3e779821d28553bce1c4941526d23bcc8364f55866202ca779c59b0d0e1a341c390db091a4a3a22fceb507450e26a0a868d071212e21c5c32b01650e269b494150d0e166c1c38f5508be0e24217838b0c0e4fe47d88c0b082619142a18541283242f415894331de602449718ca8a8670f1c8a5c09522c50e261c3868722960e24a18c65d05e212521c4d14b26d2117c1c4868d061e08743638589090e0cdc7a9542ba6d250a621f80b2a3cf36bc55d4389a296086c10e9369070e3d542cd8389005250a4059514ba6d20e1c7aa859b21b650aa22fc3870d0e166c22f842f0c0e3ec48f3445f85860e1c7aa868d0b360c3ca15821d0436452c2c180b3087e117ca17c06d074550b67a984870b11452e10e83870d0e166c8f7853f28320bcc059843f0c8a3a5c8a5542b8d1a0c3c343859b0b264bac17e8609217a3b5ca14c06d087e0e8aa13c663284d370674b8dc096e327cc2d68b70a84f199c50bcbe90b5a285aa12ccd9028e316a82dc2c320b5508e1378fd304e105de513810b02ed508674b809ca83f123c86d541d9d2e25baa0cc6590b0a1252a0bc48f05f950563679368a8272bac23a541189a2502689b8336a7f3181c1c28592a7eb0e9479653df88220a4c05953c58cba3cd487d53b582122baa8a4d1490601120e34384430cb21974975830106e2047c24153a98d0e0a441499242a0b7416c18d539f8586471c196932306014e2e10d92eaa713060c9c45375821248529b4c68d1f154d9e2f18dae96432c84962533389ca42c2992c8011b56061488484db1e7e) (ReplayFast.packedGroup 6 0x27ee4fd85ad16f5257e038895f0b5a263a4f6c07113da16b45ae8b4b16a641f48c084bd19c127b64f6905120f9419e34293c8967b0e8c1c384b893bf01c44ef8b3c968b199c3348b44942f285c137501f89b64fd27d8cc7320f93dee8538271055a0ce27bac3dd257a141489b416f82de11d2779c6630d512dde4ee86a885d73fb4175407196ee01c44414ef1808e01240d04dc180523ccc75148839106370274ad20d03f501c636380709caf04bc08293889bcb0b0c7cb407180e237945bb88829bcb01c45bb8dc193a6168c4eb4c258aba426c51dc6530cb6196440793fc921715ac4854a23947628d44ff8a1b14463fc4503455f804a006c2af42eb85d60882610c0a9016211024dbc96d0b4e26da038c6cf00e1304600b8a6b9422166c978855d0cb2194ca094969821211d23cdcfed2781157e2cd818d9e661572038c0710b3606344b4855f1eb64bc432c8653276a11d22afc79b0d1a12e4346807116ee1e6c2cd93ef0d120c3c2af8135239e28a23cdc0710b363b642528969031a2ddc346807114d6166c9f78a29239e009458b81050f36060418f8be59cf2067a3cdcabb0f361a4c4008dab037631cc90d8ab294533bc44dc418d96ee01c4346818d17ca3d6c32c8653182228a423a4c118b364fbc7ba4be5831a1a3425c8b77031a1a34038859b27de1a24187855f026a473c4b7418d895e1a345bb8071031a25a42528be501623f84535859b27de157476c86590ca614ec0b78c11239e04bc07e830102f20c8419b93bf0f361a4c4008dab100608143d6898d130e25e47cb872b17ee480c4bd4c11885e0ac4612864517fb4e341d14be596ee01c40c68969094a10bc2cd855d0a762f9403781f907460ac49c6864492d3284403842eb851e09ba129c2212502407a0c6c07112de473c0978025002e166c3468b7714d64fbc2ae8ed90aca19643298969078612940b780fd05d60c0495f818d1d2e094c1c542eb85d62ff4054809a831b063470884d097fb3fb47f5827097cb166c4b4812f1e652dde804807094d729ac7ad86530cb2166c2b2900927de3dd45f28b7709712f962cd909b0da628a25bbcf5b0a76194c32c8135091e378c8a24a6b9eb610cc2cd856520121294535896902ea45145b8d31d07b929ae2528f5b0a7a14ec2199009025e05840148a33a28a011c98e83e0945303ac0898049142128869309136942f47ac13849698cb625a2508c59b0ac925a6329855e92cf137460b455f85fa157c17d443b887610b4059455f8abe4b023e8c0ab039d181622284e51cae3dec3e880ff023e41ba2c0c4db09c23efc57a4071a6d21b3c9b486c700e2285c50884fd0b0218142458e0d037a202c406871f0f861d9c7b289670b4e2ff44d89087250e0c8407f83430476053a4b3c0710b02122c50b8605037a13f4706880b0f863d945088a1912ce421c19086e70e5649542c2458180e213f450b8a110d1a167c2d6825d121606f47068801101636ac3e18f65143625a484383210e5649542c04a17a6d21b1c50882c300e213f450b848b1442169c51484a517ca1b9c6d48321210e424c5fe4a2980e2285c51085a7136128864e88a1780e2254a508c071141f254c4fb85a716ed254e2cf89098b5a274a47fc8ff091613942c248ff84ba1394249457d8afa379412e457d9bca122a27ec4fd0af9122e2458a208c0b24242d389528b1b167c2d6825d09fa48e450d4585941e169c5f24583a22a2fd22c0c25d09fa3954249457d9466169c61044fd8b3e16b451d44938d1a167c508448b8b4e3042241c0ab0a0d08e662a82391a410bb634382f905f6087476b4237920a20cc483417788aa197a038c071095e4da403881770c12181c343848309fa08dc245821b0b060bb42cd80b30cbe50bc6d1448b846e4da4038868d093205dc30486cf09060c8430285e3061e166c97590dd0a86150409c8337002e4434a0c4237a6d21a1c038868d093205dc303860909061814187838120ce1604249848b1dae08dc17e4493858644ba241c68d26d201c424c81770c0a1a1c187848320b6178c5b886070d9e086c97384931d2e508a27ed3690c7205da241c68d00e20c3c343859b05f243ac86d8381046f4f144bb4177a6d201c424c86870b3608dc241864502ee1b3c27e858f0cb21b1c19084db0e5639ac2828a1714524a7447f85f089fb0e148364483887a0e26217906c846f4da4346830f00e21264343859b0d8e08dc058842f070a3ec427e87b9273244dc19b82fb0272005c0759214846f1a349b4807109321b1c18786870b3605dc11b821d07121b3c241858f0a7e4da4363859b0c8a505419b44838d1a4da42cd864500e21264187823705da086c10e83810b0a163417993831d2e3a540fe847300950e260bb936900e21a1c2cd843f07160e3c2c789770cb20c8c23a42378d0e166c87c85912696150c17e9323224619146e08e6a82ef1a349b4807109320c3c343859b0d9e05dc3dc858f05f64c8c82d8977064649120bbc68d0b360c3c0bb807107021614343868d09320c3c11b905b12ed0bce6d1919c846f4f1405782fa82ef1a1c921407180e24da41c484a502ee18142414177a6d208dc10e807102ee0e243638f5f0b361294343833705e60e1420486cf0b1e141432c84d7030e29aa0bbc07126d20e2425286c702ee120e30382f282ef4da41c484a50d8e)))) (q (q (ReplayFast.packedGroup 6 0x257c74b42378916086403690090d8e01c42cd86450c1226dc21e82371d4a12bc89b87e926a611d211bd0e50b3619142f186cf00e208dc04d902d004e09348f59297214d08de872868d00e20c1c2cd8043009248ac24c84af12ca08da21ec071091608642cd86450c1226dc303806d0d9e1a3418386c704ea09bc51f824d087a023c059443d8bc6166c21e809b1b460b2c77484af08bd10f601f868d00e20c1c00b8045093212bc7ae82378eb225b40e688ef027630cc11b400d8cba195c006934a8433122c03890090c8618e489189b7052a0864a1142638032098c7308d611a8e34bc2a885c9045a28b2118c2310e99026e2578113242901b6036809b22b2122a1f4d1370f8236621c8d1290b0501b604d848b0c4601c4346859b087a0c1c0368391239e4ba400b8025162e0f1c2c480b107d21b1c19c910f0afa284473187071ace359464883cf017a18dc212457d8916166c21e806d0722026c8e7802500e2162405886c706724ba400b910f1e82088c346857c8b131b1c245843d00da0e4474b848b0b361a340388f410136473c2c492e9044615f618386450bc615f403883350b4e2cc469782311a9d16260c082cb0d8e36621c8c06d0d1a01c4245843d060e0e4415182ad0d8e0ce47a084fd0d9e01c412e8693101a1d9c2c48327138616b454d45899ace0d0c287872a8723122c2cd86450d8e178c4ef858880db122c21e806d239e18c401283c31d2e122c8e7859b25d218c436380710136191430486210722242604580b28c43009400b910f252e18821fec049033101b6036863b121101b648486090c0e122c346843d0136166c36783fd0166022c13a902d00da2cf24dbc295043e26c60ed826e9213122c363868d00e2166c21e83070c8a0ab43e8838527f20ce42ca906f052a0c644fd8d211ac2154455847d18b36191474b848a8afb1a4c4008dab16ee2aea21ec6430b36122c2be92e900e2026c8e78025162e10bc21e91f9044610fc363862100e20cd434683070b360e3c1ce896514463edc383c9dd15751886012801713ce16360c092468afb190c2be45898e0e4afc4849201284515f621e858904ba01c421784150916026c3638f4109fa1a4c2be84e11016136c47f87c30a2a06dc3e881ef1de2080401383c31dea16345ff86208fa301c4346830704ea09bc0488295147e1f4437e8a0e8fa3163450c45898c86122c217843f013616243e8490b983e508a484c9fb23cd1f462cd862300e21a3418387d105121b1c48489fb066a353c62a8d6d04fe0aac6b04909885e10fc21e89090402076c89149098032508c62680b28fa301c41378295224518860388f410d2620046d587d1037636b431047d180e22d7c5aa9349169a167c5a5462195fe2b8456790cf16290a261c983990b25026e245859b013610fc15780ab01521b1c322862123f2026c245843f0d8e166c15786450bc6242c7ff409b80e224240588289044a122c2cd86c7013610bc19c8623136215947ad86cf0cb61f444db831913da398c02949ed885e3ce41ee49b7a0c209a479c83e093631b1c144807113610a2603889090162166c36383390c0e0e149fc87b9052a0c644bb409b8d9e01c4245859b121226dc4f691cf002e026c4af807109161b1c21787d1239e009400b80b1044a0ce43118a1104ca429c029c98d0d1a01c418389dd1b5e1cac6828c911a5e359c063807500a60a246e249b7891627b48e78017013600942cd92e900e22424058895f044a1b1c7a0842f06721a34367864504e21f442f18411060e459c8fb8e3116f6129471b89b712ca1cb4477823696f726dc0388f410d2620046d58fb093db122c2cd89090d8e01c44af89b093bf166c21780710d8e3d0427e8693100236ac40187ad0d9e191412e85e308164ccc6d6849313be3bdc4f6495f885e02c430393f90c8a087c97693ac92131b1c484490b9b5e0c9c4af490980e2242c3ac848b1212473c5bd86cf16fa279c1908509131a01c42458693100236ac3468307239e00941c6859b25d2088c6d786ab23ee2f7c2b585691a65279e012801713ce429a5bec98d00e21d642cd848b0d9e1a4c4008dab0d1a0c1c19a91cf004a0e349748223002e27746d786ab1f6e178c26d8bdf188e3a5c322843323ea13424eec0711662169c4ee4b7ba3f224224f3c24901650e4629b89e70c122e941c849e7a2ce09c2484c07112161d64484848b0b3625dc74b80b30c120924322826f04e210cc8f54961a26e1352485c6c7091601c4346859b13ce473c974801720123d0411186cf094a0c2c71b81cd12c20b2c74b8d9912ca3c1c0c388ef0e5a26dc11b890b19f12586038868d0616166c8e78017201238dc97482231d2e25944b04b3196622df24f3c48b00e226c40388387182126c67a0890989fa01c434988011b5624242d3859f16f6279a484c909136130462cd8e97016618248f785930a860a54a11493b871e0d6a2c2c59f1275124e2498584953b19a454e4b458cca2d125fbcf5b182219644b48f3297bf2fdc2708bde96ab01c45aa4b5f80e22d742cf8b5e96ab2d542cf8b5296f73cc4514c5f5037527062cf85ad1381122e5bd8a2884bb097424550d5813a291a84dc45b098a454a5bdd1f916f541be3228e250b252dee4dc85ad14a50e4629b8593072219124fdcb7b13f54146024802896f701c44ee85ad165d) (ReplayFast.packedGroup 6 0x24240e689830cd21a3c406876710121b8440182050f921a348138f1b224e34442e283a1072a26242b38c3d1a120aa4030862f068617a41928724921307344778d110b8a0e841cd83950ace30f46868d072756342216ecc5f19ba051465e42418b02090400686690d1e200c1028901001a2c5c4938921123e2d3493e841b122d09065be868d0b020034334868f10121b843eb830d162e090448482a9048a49f4949862f0bc643244858b010e0e2c3434082dc92171a3c4068767100608145a68b79037a106c8b08343159e136c8cc4909801a19a43478803040a2b74588836d84162d3456542418cd21a3c40587c310121b843eb8803040a1f24233849912120fa4154927d252618bc20a85e920f2242c66e83950742334c66a8c3700623a341a387751c921d4c1b4836d079a3ff40f882411e1d0fa61f48ab696fb160400686690d1e202c3e18803040a003458b89cf13ae27440de8b4d16f74dcc4e34b5f9ba244da2c0c6cf16be00342c085c10d1a2dde18681cd224e34425afc6cf16bd2d9608881091e652d7e58b868d0b022d7c0068a1116ca0c3436385c1239e0cd425c806d21c60b4c075907296cb170450891cf25d207e49ba4b5f8b022d5636391cf03020b2c6cc458196aa260c5aa800d0cd21a3c4008dab16be1b1c3678b15160244242c08ab096bf2d5400686690d1e20046d58ae70d8e1b3c58a846f16012d560068b5516be1a34334868f10061f247fe84770d9e07bc18681cd224e34441cd85bd07420e544c28c3d1a82082411a8cf921ce33fa5afc8f716be2d54346830d0d9e0034334868f100608145a68b7b16ee2d945bc4b7b9232082c48b4b7995aa082c5614b65801a19a434788030f9208145a6902710161f0c0de91610a2a136c5b24b779552082c5534b659f7e44dc5b28ac11eca1b1c5674b65879a324c685808b03a12d7e24c8b5596aa1b3c346830d039a23cc893897d024a04f466147098e122b425aac6cf001a19a434788030f923ff40f7800d0cd21a3c4008dab0d1a0c3448486c716aa2d945af891f08de24aa5b2c8011b562b945558af122124c9492d4b5f824a33741d08641220d2d564e789db08de272a385c70b104d08c61188f31164d0b761c382dc969b3f1c2978b4b83de1f42384c205001a3f1c29791bf03de2afc3e88367155517de4918b03156640e40de91610e122bda106c5330bee083259ec7d115212cc678a8ed1009926ae0de89aa962f43544b74289873e0a2251fc28f275128e632b94308bff03242ff4a2d8cce2d924d3c66b134d288e05b933c89eb0fbc27a4003817e000a50cc5bb24a528462e08564941f16ec833483f8a8620fa4fdc025162d27e603b8c0093db0c446fa49df85de455a250c4730941277601793e689b30e9426c49b784fe45a2091c0bd0245269e2d5918892db03149c0495f83523b9227ac1a909e9004e03d80129217049447f8aec92134c3483948ff957e3dac57248f794a61fa61b38a468fa338bc94d90548f832a843e08a908c6f1b2431b47c19e32209a3a6c8f7037a269a39fc989048a2632383cb1515360914588463795962a441228ace8c63006c8a54621983e164a30ece5d25ea20222f8c3271ad51626049804a8b07049451c8ff6887f0cbc059400d801a220c804843e8afb39a46ef8ae2892727e42d68b78891741947ab81b70122144c26d86fc88bf2b148028af4887f00349b4443d9c023d947578ce087d32c1c4938aed037a144c7d184db21de2bea16ec80b0f8606f456b93730a262b1426d80972136474c2238af48573027455842638bce44e212ec5410702118476042458bce36b211cc1bb1fce2c7211bc8e91e36239a118d11f037508b613582b88433164c7328295063101b61c392e90a6e49448334053880a1872006c6c700da014c0068bf7045a13f2029c6c700e20034245859b043201b43118231239e12a497892e9095e159400b8223039a08dc1568e6304720cd4029423984ca005c7bd4237a5e2191489984991c6e2ff2118c00d09fa01b4116c6cf0932097424988ff0dce0cf42f8421992ee190c2458433087e285c1248f5e801b122c10c90090d8e159c038868d060e08dc304800d13f60cd4118400d846e18242f1806d091640241168071001a12642cd82190d8e10f431d82391026091211cd23304710916816820104d2480211cc6cf0eb21a34183801b0122010c9158a2112ca1a4c4008dab1b023ec45024237845a122c10c807107d108b6006848b04321a34038830720121b1c2b3823713f60cd41168609046318ec118422d80e2122c10c86c7001a08dc19a868d060e40244fd8d210c4635b411c8d2f045a1cfc2a88d60847301c4245859b04321b1c036800d046e0cd43468307201227ec6b38d6d07e2191413182af055a12642b38623052a087c9d68e2f1a8e008c01381d30a861f4412283850b9204fc2c78d650caa0f1c93084af09a638dc08e823905b908de11b86070c12242488842378b361b1c32282ad046e10f614a821f06724802118cd670c46353c4db890b019234bc0e9827b04610fa62cd864520de0ab4157838501650036006897684c70ab46b68d212012166c00c82631cc232a46b28593012a47a211bd3f91d2d003611b863b091608dc156806d0d9e166c10c86c700e2003421e84991d4a3dd41f4443d8b36122c0388237055e)) (q (ReplayFast.packedGroup 6 0x2a4c6e58a90893b07d4030800d093a043452285f70be62a5454c8a9115422a3c71f841b1bce2a5a2fbc061093a07d400686c70be71d6454a8a99154a13948a14595830a4a0a0fac1f5037516360fc92148b07111c700858181fe39622bec52f16963ff2240c45b1f7a3dfc94644698d9e2c5a22fc5330bea19ca20ec4471c0239a490183a7097e00ec07281af0e4e040a0fac1f5094a01821b0ce9726aa02ca1aec9fb211e473c368406f80de012a142cf1b25123c3c14287468683443c2c6802883eb018425a8361001a11a40fa86690d2220243eb898920122614949895c83eb07d4234821906c2003458b82bf857e2cc480490790b02274a15fcb0715da2b74222912c83eb11a4334800d08be2c5c234821906c2003403081410d1a0c1c804866909021a4440187990afa3e1407f8ddf10161f0c404874303ea07bc15f8b07156e2c644eb848b1b3a2bec1a092fc857f19a434888090fae10741ae8533057d10765639293138d0d7634888090dc2200c10289a3057f107458141f58ac6196432988710ac614ac2b2854b07360e840fa8c571a4634c40f98d7083eb19a4240854b0d22202c3e1880306ba07d4572841d157d07d63cc8669088a3e143fc803b057e0af408187130e221cd437781f5188a3494061806486bb1e643348887160e2bb44458ab715962c644eb84451f0a0d7410487f901fe312c69b82bf057a122c1e6885f1fc62bea2becae5157e1074576448195aa2af420e8adc88d32c5c1b085c108d24ba48fc868d060e088c4ae900f130911a61b084691eb610cc508853d246641e40fd446986c208642c18669001a1a4440087a310061e643468b17060e16545618abd157e2b045538ab51f0a15f423491cf09ba060407f84810596047c07e45958b8215940f785c10cd2003434888090e8647e46ba8f5b1f7636141e683a715e62bdc4e6882b1b39160e4fd91cf162d160620a927c88bf26244c08979083b106c20e436d847e3c521b0c2d504320034030814106da260c3348691100608142978f9d1f8e3c6c01e86690d22200c3cc880112f620f41b0897c86db0db410c8ae715ae2c04334800d0d22200c3cc8f8501fe111440587c30f5a0ae4558848b225a117a1b6c2190cd200343488803040a1e644008061028214bc7ce8fc71e3600f40f787090b0223dc1b687d116f2107420d8abd10c60d8622283611f0a3a7436c4581843219a40068691100601840a087091f8e07bc7ce803d040a3c6c29788011b561e6447b87d116f211bc2c0844504160d847c286d910c63a722c0c6c715c110764158a2e87d310a41ee432583de1c2a16ac4b500c1091626e8ac8843312bc030410186c637da030c061037501b6326904e80c30184489806d00c22912036c06d00c225d2036c06d001a018408086c913862a84552820d855249aa080c00d0d2a202c3e189c315322a840de927d26e6105483c8a9080db01b40308b55151d01b6006806100da270c080800d15420aa493586c91549040634a880b0f862a6454d8aa1037a14bc7f2937303de1f02036c061001a01b454d8695100608142978fe5152607bc8df8b3c80db0034030869510161f0c36786c7001a2a6455281bd0cc63d945478a970be626d2030c10112de00342c080610202083439f868d061a0864334868f10121f5c346895d252601b44c242198cd21a3c40487d708ce152c80482192526261210cc1cd11de344468383a1072a0e6c61e8d091a1a00c41a38d9326f108362c08989020301840068101041a0864488423187420e546288d5326b2354210cc2450cd21a3c40487d704324a4c93e823104731b24495406d80da12e2118c415201241e44a7841b125d086612286690d1e2024370890f0d92241c95b8415083641e4481420d8202160449341018202083410c823083730c940dc8342846309143648a5c84330834122810107d2018400686690d1e202437087d70d92276c15492930c5e178c00686690d1e20043d18dab047201b45708af1024a2aec86683710b76165410c420d8b02296408080610b021b2400686690d1e20043d187551b5608c45938537221236b426d85e3041a01b4576420d864e04945878583156e0b5457d8371040e4822080c3e9001a16040308b17020219a4347880b0f86202437087d7041a0aa4949927d0c5e178c864841520f22864581841b158d08364e781bd0a2a4dcc20a9079138d0406334868f10161f0c40487d710061eb456e8b071116221c0de89d50a2a136c1f78ab7082a43247df8afb1c36138c080907915961074901817b00da1ca458c820d014917a641388491c5d01b62dd806c87d30034334868f00c20fa42f485f710121f5c94988011b561b2480482388bef0fa40308581001a19a434788011b561b2480482308bd317a41f4c061001a19a4347880b0f8620043d188090fae0fa40068b170c6e4a4c93e841520f219a424c90090bee23fa31bcb17139e27140de86a116f50fa62c0800d0cd21a3c40587c309320fa2030c63700c2160439fc6c90e7d1c1e4fd818524fd18de2c080610c6e1b243834637801a19a4347880300c21604102890906da09143f48b4d001a19a42c0890b041618da485c6c915c10db63478803040a29641b68adc921312a403045e98b02275c12286c913b5090613991b504e9018612088f30d1a003418685810482) (q (ReplayFast.packedGroup 6 0x36be29f83878c164d5c1c38295234d364e04a90229ae3178c41a4d0ba692342c80d4089876e4edc66086590111359e12888350c1e472a4cec4e513392f2e6e58bca810f021c03049f78b5e27da1b2c36500de260a1b2c9791ae201c44bb82c3010e261c2978d9312fa199c6cb8daf13023e7434783651006202c6da87ad040a1f0c4c691c7236205e411f8e6f0ba2359c82391270a2936d64008dab1006081427290931caa44ec82383211f263c3a6d7c0711b2e12a44bd4d9b89d64a2a6cbc6670415364e6b880711b9612644bd4d7f8a7e46726b8c97900c225bc4bb90b304a227ac151897b06c640c44c2935725224f444c685e31312198c9814d6d89762eb26b3c4af12f535963708e44934701c44d145cb9006202410286e10b9535865708dcb159d35362a393fe8d4300843504c118a8630424acc5bd12b128b623b8a2c9093151442446058cda1812176c2c705d9128608484a09a87006ca19488f818e3712444c683273d0226044888f111135060d18fae99ab417c94e4cd1819e47fa614d0271a8630a24f5d36313d6005c00d8f5d195e196c0c58f4a995f4edc7fd83c0968319a45a04ca98bce172a60fc3630ab11d963d68799211229d43b28a4e98074db481f4c01877a44da175c32d20b501be2cb806e825f1b2458b40fd8586291a037cca918060bac6548cd118021a3460f80fd0d064e9c2b18bed0cb614f4037830f195e0be2037c5630a7a196c9d3868300de3ccc0978301195f0cc4964827304de022c15b4c1f99523344600868d01fa0cb48d88c1f00de2ff618789ae81fb1a3407e86d105d71b1c07e8ca927d233448e792df23fa30043468caf0ca6196c1758bfd19a932be34691fd0cb619648e78181195e33563298d4d026a12e2668c0fd274e2c5a0e2c13527f903f636486cf274e32a4600868d01fa07142b1853d17da33441878cd499a3158c29e86530cb601bc7998bfd825e3342037c091021601ba5f6cbfd05d5071652380fda74e32a46008bed0d1a127c6a080fd0ac60c3c38985271ac103f60e280fd0ac63ccc0858d6081fb0b0c0c08105025e36cc07e4d41858635026b0c19b034206040488f329a83297434a88011b56200c1028a571f2e2952685c5e3262d32a64bb8ca91a824e9c60089871a1626121b6c36d236135361878c1a935f1a0c19689af2361351e2f187ce9a831b1c6544cd199a20c02691d0891319342e8d8823f1e2a262266aca1d19a34b24735826e995330049d38bed0d2a200c40082051b56261c4c689771bca2612649c5db17f61b0a61bc4551eba3bbc3f44b658cb22d9423a4c1f849a4b348874c1b8cb245da60bc01702223f72608c2c5281d012e0258028981f085c3264bf98a722fe48ba4a25944a106c5004c0984b24432601c56316ca4262600d3a700c12ffe6908d2f0452353a5fecfed042e4a525fcc57b175a3d1a0ebd3e103ad2fde14882b697e33fb47934bed8b363c940064be1a5c234825efcc49176630725e8c5fd25b64d1414a8bad0b252f3604591cc97934644267894c974b10a41f3432f9e66335a0f6c65f03da368a150c32f04ae0a825bec3b101652de698e8b7896f733447fe4b79a71a177a5acc5bd0c8918463098611016508b6023822c96ab17945a6c3a720192d2e305829525212cf61db930f09aa196435a907a9663166c76c800c8feb1fd49b94b0f8d0a0e1c84d4ac988b6475255ad03f07c92a7e14f833694770d6c0144a1986c636d250ac5dd0bbe15141e049eba6c601149eb49c79d9217721adcc4706b50986436826100511ea601483bf0f5126d643693bb005125c60de8970935b14b42b942bf8c5a105415f49a396b6168c5ac49598bfa255e29f9240929f06f44d64947a43617d497f8818927f21b40bb490f8bc640a2310d1250c41242e783819a9213311c2694907876a10c41ee4903830a11841df84d691ff02c419c445d88ba485a47bcc0b1fbd1d663ac8bc91799221e2ce87cc84c309844244871815202ac30f475997a2446c5e747478eb21d1a1adc3bf06b50df61a8837d2809218e2ce895890bf39b46014849876a178241ec4090bbd1fa68e884d28f83317c688814719b91d665ef8c0909ba2fb23a3cbdf182d174e2e98c1b181e13745f9473f8cae197439ac39509291c9e1da8ec28e2714dc51d45f3921a17cc4f54711852a4fb441047098e1215ac2b68d7e8e1334cc2b48d3c8ce736246ba83d3193119369d985dc8c6f21b42ee45f7927e251c2758956839702a40e545c984ca45422c6cd9b1a9a17246cb44b1896216322f9c125142916365f08c1909d62fe2258c4b117e22fe224ec2930c35120682b9038883b35fc69e856d1b210d7696082fc85ab483c34842bf840a499c94442198586420487d41f59f4242f48ce410f904e38bc146939280c307d454f82d500c1041e84c8563020e043c799406186ba107410c81f500c2003458b8a99057e25d45478a930902461c54b42bf92ea456415f441d80c207d420e82188917163484c441d92ea2c5c086905520f24b747ae913e86bb08640fa800d0d2a200c10287c915362c5c2978ffd03de1f444ba421983ea2a644ba800d03ea1a5440587c310061eb43cc8b170432127403081410d1a0d745478a911526122c20e8a9686bb2c5c07f8a8f15263e147008a9506ba2a5a24ec1f512ea07d4006849d1536) (ReplayFast.packedGroup 6 0x7d6084811105a6018423981f5160a0c8c01485bd24e907d616980610222042423981f50c0e18242a58e551c7e0d845234e5588e60444191919c84bf027412f42d38a7e4b6c16986871caa0964161865f02ee368c42f84332465395616993451caa441c1df885ea20f3954343853f278a05dc42f4e558b7a3952793cf351afd39569a283b50a7e17f483d9029107e1e4c17942d38b7a1b1c96d85fd0d1a0a5408286cf12b243e48918bd10caa19147d084af253a3e4c7ea830d066a0b4c3398a9090bf16f49e9868717a10e4642f839117d12cce0fe86cf280e027494249919322395468c8b329cab264479c8b329c9b39348cb4df59e96196c9db4d19876e395468c86590a3a3c9a443c3630b56466a3d3c5e5110d1c5e29c8f5b201250147688f4688ff111433584e5227237b470b88191036207c3cc87a70f863e1423f8513007604a41b987168f2f13942228796980b022429c936b04a2451c42490a720e20a7c7a58df51b4e301286ec0d10d8e110286dc53f0bba09940fe4dc787a6371c7464c0f900620043d68dab1a151e6e7f68c0f0f35410e1f583cd0ff50fe61898fa48027410c009400f8e2a1dcc23d83f9001e428267dc03100ca250c05f8cfa90bf0e4442f50d390e207425fbd0d313790906120826f019e2fda749c0b11d2509b614a90e704d9435681f83c0941b0a4418c49e593ca049450650d3855229ea862c04f00aa3162659d18b196539ae8628e6a98af31142a88c56a19f4c7c0d04b218caa2c82866cd3307f234e2864c0710eb5426e4c4898d0bd6261260dc653183542667848274a1033fb49608318a0df196429d81c4933b13844ce41c58d1243ec0e28028a0cf19648a38da29f7f1a247df50658a72413c7924a338b8210cc8048a111eb64bc45f786590ca63ccc6f18a32a0c314e4326505788aa48ac9024f7d8a223df48cb504f83b61e6a823c1bd124140b60218161255d3aae21d83e6985b28c42e28d1e9487290c2d08c2c9b6b061418f8db51d5540a634392db1b7a43e2812d3b92019406e7178827051a40168c890789fff4b14711813905f5121e24382f49f8f203c9274fbf858e4ac22a4c0af0a9204e27dbd3c725b93ec681f83c69f5f044c7ae4fa182223d72590c6590cba2c827c9d3231a9928ee7ae8111021221b451d4f2fa29e154a78cc3b520a93b8e22a8cd49bdb37b489c4e4d9c9a154a5e9cbb706c62f4a73ac2c3065a3c8a4f3c38b13cd353622a87e88ecb1d9404e4c17a652247c878891685d71a0c17541f5858607d25a5d2b90bb927068b681ba92a718dc2f0840b0f05242e127887c9127093490047938122305a15fc095203909562f382be820b0954219810504aa021c030854b0f2625341d88e968f27025c41392332059041612a843304aa1b3c0308255020a1b1c043879313824b6c2fe8c4d1daa48cc19c8dd08f2701842cd808712a614fc96d85fd0c8a41ec1468e751bf23cbc0ce410584aa1b3c0824765a46604c61a08dd0820b0414043806104aa1b1c52392330682374494b8ee3026217f45ac4131810e01846e8854b03fa1a341839297053a38dc771890a820b021c0308255148e1b1c08292330261041629f92db0bfa4d140828c4d0762289a098c087095e152c0fe80610eca3c640988dd120e20a746a64765810e0184449868d22320c1c34a880304aa14146398d8d14a2458432081b71aae0cfc3b24341876a0f7212ac08700c209547ba8b4b1f26149c04b84a925c509565a583410a4e09521a0c431169509567778b4b010e0954049901c84ab1e4c5a5808700c2241c77b83dd0762291c364834104aa02ca485cec713711e4e2a581fd0d1a3e4c18682b31696143404383cb0b8a35646888d891a4e14640648d8d07de06a4211878f0f261bdc39980bb0382326475a890b0f813e4e25a8b4a9ef7093c7174f2787c6176c2f0808d21e52d2e346854b1f162d2a5bec3b500512d2e03080870d1a152c7938b7d012e408c7ba8e3f21ca025c18483cb1ef6119c24c86d120aa41e41d88f930c162d2c8914f938b8a0e3464c8d751afa0e741a38c5f1eff02dc9a04f7ba5c63ecc7ee940127953dd604b8e2f104e092c8c883e69ed714fc30593570cfe0a542c84f39967a224a793c08716fa025c03090230d1a1a545be80611e4e14fc79c88690da13ce640486e100c2021c2a58ab720f21c2c97b90e5202e4aac127810b04013c9e346808716fa025c18381410796152c2e28c991e4e3b7c62f4f2782da05c47c64b7d948e3c9c030853f010e3bdc5be4f278a960acc34683070b8a35644dc82a914b1224e72a86591125041673081051cc92cf60c28b3c88e30d8c812847090fb131443e4f19876a151492c4ef7886a38522c8c599072a1642777c68d0a963e2a772ce0115c504160c0810503353b461d8840507b90df61c0837c92173a244854ec19c7e2baa74ec39b20f139b606b8e149ccb3b542ee825900512df695c8b7c9cc3042c83f4e55876e3ef25bec5dd0bb631345be4893876e41ec68c818511253926075927e9c7f009c88b4e3183de0c848008554802b061479f93e5002937466e8910e97972f2c5d7443f84a24f5c04a808f1092429c21f86110762177a668c25121664f5c4248095214e23fc6684e1b92de178c2f58835130937d612891ca9ba309648534dc589b6434a6dac3a52425)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28c3bb800a83674c5486b8579207d028e1a38d308017019c69b80cf1a5617fc69e83ef016a108c1e59035084e188c0668cf90352032c62580ab06ee1f8c23b847b0ace332486b88711a521a8c83a876d09e612ec96383c10cbe0094341813e8003033467c80cb189601540338d3707de02d43c8878d0eee028c4af8001102e002c0a093fb19c60ddc23b93228147033c69580cb1896019c69b80ab04fa09fc13c8d2f1a7a34a42eb80a30786009c1a2903f27461f8c35e856727c1028e0678d2b04f234a413f8d3d0196312c03382991a6d018e0338d371a720fbc0d980631a6a0d440518c7f0196033c6258d2b04fe09e45648d3d1a521e4498a86ed0533023c14c8fd99a623b1c9d740a39a7206cc0318d3500ce34dc1f780a30df21bfc3768795159234ac06c80d519f2312c78f8925029232c2051cd390366018c69a83510146312c06a80d31a5633e413f82791a7a34a498a85d707962e9c05d909f1a2e32c407881dd20a1028e0318d35014602d48b38d2b01b233e47ec8cb1029239467288f1ea2cf0d4413f82791a7a34a498a83cb0fb93f660338d3707de02d449286f30f2a459a492c05f124a3c7a031c0671a6e0fbc8b687910f1e1bb43b7877f0dee018c69580cf01b2035463f8cf918960f3c84f8f1f196224960a093fb091e203a031c0671a6e09f413f82791a5e018c63f8ebd1a6122167ec8c2a80c734a415180671a6e032c0668c4b19f245d469d896500d62214031814127f6345c6588269124945d60338d370b3634c401883cd275e0d24820836b046a2dea8b6c0671a6e02d42119025879a34c20d9c0671a6e34e41f781b318fe032c06780cd189634ac8128ac91a6a410c69850259896013c67c80671a6e0fbc05a878d0002205c0a093fb22ea338a564c0671a6e02d421183cb1591000602787910f1a1bb44af800100c92b265d680671a6e02d421385ff0e96188c69e8d3b0af640d498e8ac910e106ce0338d371a720fbc05a8075204a332402881b30e0245a2812c0671a6e34e41f780b5204a33e40698c4b009e45b440b8ce3189600ac0338d37016a45dc78f91818dd61bdc8bcd161010145de0a09175891e4c8a812c07500ce34dc69c83ef22da40944af516d80ce34dc05a91698f1a459e211916187a634c2812c04f13db0e5c625474982c233222bac5d713da4d4c2ba874880cf02d406880d718fe312c0158067204a01928abc1a9034e069469c8d2f199212349be5153867e34ba06ec157101d019e06b8c4b01a231fc01580db19f20374695814127f60524658880f08ee123c2468d33219a019c37487731d9634c2033c0b500ce0e6c7ec515182824fec0a4848d2035451e1cd8d3a86f7312c67c8f1f02824fec0a48cb1101e11dc247837b1a65409637586f701ae312c0688a2318fd406e4078cb09f4b427c6584e8999f2312c9fd81491d1232c27bdc52f012e0f9c20a9024961f12945874f198c2e36425e4c1851d012836623919f005126ae038908892173ce404e48fb8aaa07bc80d482783ee07e419746a184ea09bc048890a8bd326ac47d42ffa1f60bfa146c5e91f1a4bec0768097051a38bc88a940b0d42063a146ca0d0bd23e3497d80ed012e0a3488a940b20aa40fc18b8fa4851b17a47c692fb01da3c64146920d223d0a36413828d0bd24bec7c680ed141a456478c818517924e4a506c6530ac617a47c692fb01da025c88a940b031e456450682492285283632b85e91f1a4bec07680971c5e405c88a907928164644506818e8bd317a474e8ed89e333c6429c9147222a3dec01445e9a2a245648a985e9012e445490c933aa2a73a7497851519c9e41e2393c0210e4d285e9698a16a29f439431d864324663fca8a5c30f164145161248270a28710a483c513f885225323d4c1870f5144ee2e086d294d7166c5358bef0ac92cce59992da9c6b02fc71a4b2f96fe04145974581888e36a440187990f5a16047c2506989ca41a27dac34907a23ed49328080a26b19948d1902ea183006499f4ed380f23b4a215d0c1085535de312842486f73b2c1bd8d770ade34c2899cef103f544be0888da2a25b00343ad5129a38e417c0c0911f224b4e9c906511f9e66158a88dc5e321911c9e29c91470112094479493b70e4e429c838935d1e96359c6d38d7ea23338fc1e0436d86da0182602ce751809445e71f8caea223003489a510d801a49aa16fc2df0611441e0fc91f29f9f42d489b4ecd84a23b32158d18305623b641e342b1a20e0ac432290350ab90ac62b2910d0d9e1b1c85a9183222213140c28fcf222a0ac41e185390c76177288ac1f903ee00a2888c565230644440fc91f312ed44462b2910d22222fbc0c45111a21a1b3c36390b51db244da182c3050cfa0c3a886c55d0a724a0a883ced92123460c8fa4e559caa3d6c2e0853b0a7247d41d14e55a80e47a25e8c0c7038125a602a807b07e6390247cc27b04524242342c55b21c918260d0819d01da4c822c7c1bd14a10c8e0a088f88277123c09d42d383ea166c00680710a7e4b6c9a285fd05a643e42c781e306a20c8c08293d28647115479a896900510b4e0fa800d0bfa1b3c36392db0caa1a14169811102120c8c94e89b5049e291a191c1f5001a166c038810517a10b4e32a847483eb0b4c0308687095e1b1c0fa868d08ea3d7422986cf0a0a0c3c2de8c731b19) (ReplayFast.packedGroup 6 0x2d400580a319f20f3c698805918960dec67d86e90dd61bbc39186f70e66020c6718ebd038231fc28680cf249234ac25d833f02fe34bc07383a8810734c403380a300b20dec6258cfb0dd21da407b80011a6e03e40c590a90105035625d90ba80b334c40338d37019631fc1e980d51a5603dc000800b014633e41e78ebd0dea1bfc39187950ffa34f41f089df1882376c664805919c50f8606a8d2b0146454c67c40f79a62028c67c80671a6e0f8407b442b872e34ca07bc0f719c634c4000800b014633e41e780671a6e02d4625837b19f63b8437486ef18fe1c8c39980cf038234ac286833f249234bc25d89df084f05fc0738cc881ef34c4000800b014633e41e7865b0cae19740338d37016a02a42138c4b06f6013c67d8ee10dda31fc06780f7011602346958e73207a34a469a83eb270d109e69880a319f2019c69b83e181aa032c6958c7f07a63af437f87950ffa34f42159152879f069c0d28d2f0753277c664437b8146002c000865b0cae050405793fa8147028c69841b38d8a12e2091c7f31895028e05580a91e1231fc0698c4b00ce34dc77080a319c602a40558f0918fe019c69b83d300ea034c625804f1fa234ac00580010cb6195c0a080af199206ac4db8d3d1bfe34bc13e80671a6e0f4c03a804f136e34f400086570cb605040578cc900561f7409191bb0df234cc69a86ed263a15ec44240a3815202ac7848c7f00ce34dc1e980d31896002c3ee86f50ed2146c92491b7010712ec0d9400b80ce34dc23b8d310106002c62589430dd21dcc7b680a2836742ec69a40838106002e00580a3891234ca005cd31019631fc01b80671a6e0f4c23b8f6d0eea1bdc0054083891a11dc69880671a6e312c2448d331eda1dd437b80ab01524fec7848c7f07a60f82040c48906f634ca005c0cb010231fa000c0671a6e02d40418d33075231fc00080d51a5634c41e98037074234ec31593f10f1e1bdc0404001875231fc0338d37010634cc00080ab0152312c1e78cf91fa206cc0058d3103de02ac0548cf91fa234ac0338d3707da028c2cd802b016a0d1c1f086f90dfe1ddc3b787951eda3a341b587fd084a19c44d68f8322150f860158080817711dc7b6400b9a56345c0058e71017506ce1d481b318fd0f3e63f8c4b00ce34dc0db82a51dc234c2040c0b501010ea604180010196033415280f71a610dee23b848d0006332207bc0cd19f2033c69580cb1896019c69b8d3307da015405a80ab015200c407b875100ca159c37486f30dda1da43ca837b0c4618a469e8ebf0c3634bc2e381a726fe410469485d71a690dee0338d370ee63db423b80cd19f2033c69583ed00aa02d45f584271a6a14348db8ce300ee068c4b683a9270e34bc69e85751a510a9667c9151189503de06580670745020e00084db00ce34dc2448d31072a34ec0418c7f0196033c0668c4b12ca34ac67c8eff0c561bc474887b71a6a0cfc98e85670b6216cc2a88071001a1cac0438d17189e29040458b32810702ac00083951a7634c424480671a6e02d41e980831a56036406a8cf918960a9414c8d3d01ee4c741a98d350d762fac3118dc285330fc46bb40f79a62019c69b83d300fa34ec00080b51dd2161c14c8d3507c20fac211850d10ca4924362860b0d8212ec265800d05f2338c5cc80f7167635040938cc8854b33e43c8878f0dda1bdc4928fa485330f9c5fd4083800234c40338d3707a601f405583951a761224151862b072e312c06f89650146146c2818e9107e234d469e931d09923ba2000c0671a6e02ac0548d3907de00042878cf901a63c2406c8c4b18fe34ac0318d3301060e54051c0671a6e02d469d88850c563eaa041c001015202ac0338d371a72143c67c8f0922c231fa031c0a90156019c69b8d390a1e33e47848c7f22c202a405580671a6e143c67c8f0918fe034c625802b009e036469583ef016a1f7437c86ff0eee1bb43ca8c2b084a0a9404184e70531000669c80631a66000463f80a319f209e60698c4b00ce34dc1f780b50366108c3c786f70fb906ce03391611a6d028e03a805500ce34dc1f780b50146257c8b440a38146019c69b83ef06f6312c06a8d2b04f234a40d9878f0dee02160338d37016a458404241b380ce34dc05a8423084e1d2c1e583cf0c4634ec0d98d3486f702d4015837b0df201fa1bdc05f036e019c69b87770dda3c7c0a093fb029232c4407847705333db469840a39a7a028c69580d51896036467c805500ce34dc14c84c70fee1e443c686ed06f61ed478f85f909ea05049fd814908ee406a263c0671a6e0fbc05a85ef1b8e34c21bdc7770dda1f149c88f1f08ee33240a0814920350a6667c81a900ea019c69b83ef016a257c72086e90eee0dea051c07500aa019c69b80b504fe18a42ff888f0f1e33e437b80d3189600ac8bc400180c634cc02a8d3900ce34dc06780cd1a5633e40008d3500f6028c69e827f0c52223a051cd35069e033467c80cf1a56032c625805500ce34dc69c85e31a620fbc0189043079a41243c8878f1692131c11a876f0efe09e41b58b7b2081002e7ec8c4a8003033467c81a9019e34ac02a80671a6e0fbc05a80010dd21bcc37687730f2a4e1c00584230bfe34a41a283cb262a34f2000c0cd19f206a40678d2b00aa019c69b83ef016a000421184270e9617fc1e586231a7634f40d98d29270e)) (q (ReplayFast.packedGroup 6 0x34d406a8502823b002c4a186eb0ea61ba438a80311a66069402780c7000201dc0738adb0ffe19d408e895f0e0234e41f883eb1a7a34d46e78eeb06a234bc168813b0daa074c01480490216345c0be90b682770d2c1a68650823b002c4a186ef0e660694000827717a2143c69c840d0165000e0408157199205a467c8d3702da312c001847b1a720fb41b880c7094a002c0008d31074600c44a183470ea2166c37486eb0dda1c547708c7f023a338c0ca91b707ba4f6a08ec00308f211f40d2804f018e01dc07387ff0daa0af429a87f90fa61d5c9cb82d6810334dc00081450276020408e417d80020f2c1e993db18fd047603581168103002c69889430de61e5437787330dd21c8c38a805f19f2031c03580ff1dc231fc0ca8ce300ee068c0e0850f1a72020440784b919921b2c56d9335023a24d45f58dfc828b34dc698814502ca312a0a2c06b022e002c0cb8ee118fd0476063800b0002312c02789430dd21bbc39981c108321c0413b82a7056e34aa07cc92d1266167c497406b80d634dc233800108e634c4257849901f20f2c08e813b9022312a09bc59f10c5047600580c30062250c37586f30ea61e54056836906de34cc1a28349072a34d469d931d0532154469e8d171dd6161c57540f981f2002c2578499123503e6698806b1a6e119c0058477023a34cc1a381370276312c01880f9128504ee2578001102104de69884af00020f4c63f804527b6065467181371c6e312a09bc4770016250c3748723101e3eb4664411d895a12bc698847308ce002c0008397072a312c69d80c30062250c37486eb0de61c8c3a98795023a0f4c1e68c7f1a6a397c02293db175a0d448f4931d19f2065408484bb1afe338c09b81a3084d0476005893306de0a64006859f0b5234f449785fd126103e665d86ea81a734cc1c98c4a80d734c4069806b095e12641cd84ad1a7603e409d8ed9023904ee69a800b001a24cc4aa83d1074e31fc4a58f2d0a02437208ecd3b0d8e313c51840f981f2444c79640d380d6002c00083ff08820e74257849907360e3c2568e551a7634cc08e8dbf23ea42ac06986c71f26332423d85091a7104761ce8c4b0016119c698806b00020ffc1cd8d3b071e34cc1a389dd1a2e01242208e551d7503e60058505126e34e207bc00d163503d656d8ce2819f3a6c78f406b879601ac0678cf881a724f42c28940819f119c1ce8c4b1a6202fc018800b071e019469986eb0ea602b2035c3cb08ce002c24c8d3102a233241ce839b071e312c69d8d33006202b43b587710ee6003c379936f1a7201ac69e91311a55032e0b28cf8816b12a408b400b801633e40a0800103a2002c2938cf8810b0a1c3824083a74a3322031c3f107de34f48988d3880170504000800b1896018c6648143102232c2033c0011c6d018e0058c4b028201660008edb1a6239fc69c839d072e34dc86680c70a1e028c01aceb518fd002e0db814100be05249fd8cb101d6002c24781388017002c02f81b7054a052465893fb01d6050409c803518fe1264905403599c643346998d39035202fc01580eb027211dc03b804f000234c47658fb50eea1ddc01a8d348017017c0db82a5219a002c69c81a9029232c49fd80eb017e05040008f072646201c031805918fd018e08e81950df60e2c81d93da80b34c8c23b8d330056016469a8d31106e0f44662405980ea4c8c23b804f000234c476587750eee00d637b8e411d7a09dc71e8d368017017c0db82a51a7206a40a48cb127f602fc02781410002197432b865b001631fc03a802b00ce0b3c17782c3058a34bc69880351a664334031805919c638ac9918ef51c7a11dc7818d3680b300ac69c81a9017e3ed402c8d3480c709dc0578e4108ee1ddc76540599a5e00ac69c804f00c6020c694828700b1020e03a93a31a7a01fc1458e46806b03ac247932319c63ed469a8351263a2bac2c88d17274600d46944067801631fc02f81b7054a052465893fb01d602fc0a0930d027611dc69990cd00c734c40158ecb01f21dd2005c05f036e0a9469c81a9029232c405f804f0015016603b84e900ee05f4194872909dd002e022865b0cae0a949fd80eb02823a2405782ef05860b1417f8477091e34bc08e811302320d1469990cd19c6128403b83770eee4dfc7208d2905164e8c69e4001810a31fc0658c4b00c6019c05a87310dda0164000808518fe032c62580cf1a56019c69b800b1a720fbc0318cf9035202d439990751a5207a404180f5015205040a48e8919620b0c022825b0116044a05ac08518fe020c0678d2b0196002c69c806319f206a40338d370a1e000405a81c1067e050469782ef1d1102160058d3900c633e403380f71a6d018e03186f9015202ac784808518fd018e0c58cb1015202ac7848c7f01a6312c0058d3900021bb478f8145199205fc699806304f1062e05480ab1e1231fc0698c4b0056000432b865d00ce34dc077818b06f6077c57583450402152c69883d31d7a4cac1b5437b815202ac7848c7f01a6312c01580d900ce34dc05a8ec7230230aa0c5c0d9015202ac7848c7f01a6312c0338d3700923b1c6988c2b1ce23af20bfc0f5091e4e9207cc6f700fd03de1f780b50a1e34c4051c3d30dae3af2041c0671a6e002c69c80cd19f2143c0658c4b016a33249fd93f30e621bb402cccfb1a61002e00080671a6e) (q (ReplayFast.packedGroup 6 0x34c401a8d351a6e0f340638d331a76019c9f887910f1e1ddc3bf8e8d21761c2425d927a80cf000431586251a564f7c69e4063806a34d401b8cb100161224698838f1a6e0e5c625806b1286143437487230ed203547578ce2806b00d463f8063006500d601a8cf900ce34e40d480b507b634dc0398067813e34cc01a8cf9006e32c42448067072e338c625885b097602ea039c03519f2031c00580731a71019e2448066813f00d467c80b507b634dc0638037196201541f680a319c601dc0d1809f014a1ca4757409f813e000407a40a38146027c05a83db1a6e0fb401a8cf9018e002c00080b304ee14648db8477091a33240d28718814702d41ed8d37006a028c67c409f816a0f6c69b803519f2031c005809e816b00d467c800b00c634dc06380b5013f102404f40b580c634dc01a8cf91a6200dc65880b5017211dc244848d1a6633241f68ecb022b375c3f340b9816a00d467c8037196202e46998bad207a12ec1cb8ce310b6312a05cc0b50a3202e4625803f016a00d401b91b7033502e605a803519f200dc65880b90a1a46dc3868ce28173002c0318d3707da015405a803519f2000405982770172338c28c91b6817301dc0d18e34816b00d467c80631a6e028e063800b013f34e40d480738a1e0704698800b0e621bb44a18c4b08561cbc0058d310e621bb44a18c4b0eee34e401a8cf91eda0204007805980b23322031c03519f20e3c0514035806e32c4698803b0016000405a8c7f006a0ffc1ed8525071e1104699839d073601546258d3b00c609dc31c8d3d22461c249b783fb10fe1d4404f8c4b00161ddc3bd8e410de603040348d2b045a287a031cc39006b000469b81151a66101c0598001001634dc05c8035022a34cc203931d072a34ec0398cc91a62312c4a186ed0186013c13b80631a5618ac15540638002018c1488e991a5e06c46944073a74a057409e8ed700e60bb41c584b30d8a4b6208ac00b1a6200d462589430de61e5437487730dda030c02780b9016a31fc0008e8d022a33249d2815d01a604f400b8ce300ee046c0d781ad1a7234bc204921d06623f7a08dc3ed0002390413b80b3081634f476985ef04fe34a49f88d2b07963f5208ac3ed0172020c0058d31006a312c4a186e90e2a1bb4061804f0002428469c851b236e4874671827700ee06ac7204083806e32c407080e3010502e6698800b01721ba44a18c4b006b05c401a40b988ee34c43b987151eda34cc24480b91a7100d605a803482070e7401940b5806e32c4019839d189634c401d800b018a0f2c05a40f387da0396850847b0e3a1dec76540d381e64e92065d071063d02ee2068602806734dc6988ebd0df21c3c3bb800b1dc2312c01b8cb10066040c01b8cb101c603946648ce302c2412c99180bb1a6502e601b8cb1001611dc247812b199102d6625800b000234c47708d3707fe0e3c29284411a660e6c1a38f1f1a761ba43b98f990c7234f2051c0cf1a6602d43748773000234c41cd8d3b26de34f40518e3c816b02fc01b8cb1005a002c03240a385260a7c8a98d2a810311ec3a44073947e01c44b2890c80d7250c743904280cf103498e9377099a0e54627850a806f000c01b84b5016900de001850d001600dc63f8045032e065467c8ce3034634c40358d37018e070439886ed1286312c0b68066806f00dc698406b8a46000a01bc037016e02e40658c4a806f000c286806b199200dc1ce83971a6e34cc1f680a2806f14340058c4b1dc234dc2928cf9006e4fca035c0030a1a002c00080eb02ae39fc69c807318963b8469b852519f206a472840378e621bb478f40038016000c698808100d60f2c1ed8c7f006e033c062cf1f016e3b72035c00301020ffc000844100d631fc005839d024501ae311806b000634c40cb819519f218fc3218ce3034634ec31c8d2b00ee34f4062827f05561b74069406b8102000c000806b07b64f6a035c00300d6033e1ce8c4a80d731fc001808107fe000403580cf0c7e1102067c00b022901ae63f800301020ffc698806b0276033c005805f000602041ff8001023610cc72a90e4827703b4671800b1e3e1ba438a80eb19922b6c23b80251a761dcc02f800301020ffc6988965189204ec2198e550c7a0f0c69e90db26de4c74699413b8016000c04083ff0002046e08a844080d7017c035813b0236312209dc00301020ffc698806b0236033e69d8c7f0016000468b8551019e04561e58ede819f11041b286230b690206698800300d6000469a808101d601cc625839b02ae34ec09d8115008a01240678c7e827734c4000808100e6312c0188d35001604ec63f8f1f016e0f4476e413b810203ac0ab8e7f1a7234d4001838f1a660fcc1cd8d3b000201cc6258d310016065c0ca8cf919c6135405f84bd0ea2241438485a512ca18f44a4408180060e6c66480811a69033e68b8c490aa23652040cd310006002c1ce838f189634cc1f9813b019e20dc4a88c7f0ef22594624871b0102392a09dc003071e34cc1f9839d189601ec698806b08ee11ec69c8403027633e40b481b30a1104ee20180510016000405f81a51d061ba408ec70101eb09dc0594081832a03d2001cd3700160204252816902da055c67c8c4b1992000c69983951a6234ec4a186e90ed204ec69c80d5023a338a09dc00b12861bbc39980c70a1e4fca06ac40d236e) (ReplayFast.packedGroup 6 0xc3c693852f0d8e24ac72e8803040a20046d580810bc620fc3318f9d120207c441280830642422426d82471b0a434402c8cef09b2004c22180e90db1020e16186c712561a1c6b5905b05f61a942468d8c81033bcc2e68321122a08fc7c7407380ce06ec0f791f9124214bc888806b8d8e24aa034c3370561019e48893d112290196154890080c7199416a8572805f03047cd802f1bb100b60168a3c80af024413840358bca0aa41994011802229645298a5b1f1607f415989b900ae05041548d1b185a347c18382cf1fca4364323853102ea3f0c85780351885015e52c8011137207f4159830f0552346a008ca5900220aa44dc40118022293424f8a5110a6296c5298a591f161a5440486e1236620343b3880b0f8643641598421094a12641878911149635640de89d50f3e17141ca8343036a159c6a9828b0e49004652d8f8b14b2294c3338a2f215e0fc4348880308ee0acc008830f122235642e283a1072a159c6288d511aa64314017854f068e0de43ba877b0de64de40f888530daa04842278ccd0ff24c8c0748ce680233e2c52d86670d22200c3cc8011095e03fc7c28a4a80233e2c52d8a5914a628bc0fe82b300ae17146168d5900220c1a02bca2f215e0fc40a081fd0ace015c031830704623562031ca2f00c63564008c175196a3564167814118a6030c9a180110dd2333c38a812902e6340a031c3a1145e42bc1f8806306e21a1c2b3869110121b8420a85e3028207f425a823114a2391458b853f0b320b8c4b78a471492162409840638d2220043d18567028212d42578231072a29440b98d011496143c98940578d22200c3e481411a36347c2ac8db9060e14c4167803502ea310a01ac56707e2030c3a889431a3a1ba42bf8e39037e3452008c2cf05d20b9469687371ab9003e6638c45028e33da002c4a3002201c44ec8011000a00042518a0f00e22c6c2b6856b001e1a244b2823318b231841c18ed9093a478ca0b4011806a001400082cf001e317c03180111932015c6a44035800a15947df804703190046031800f18be0014507856500020b3c2a58e7919323b646ba802b185617246ca86e90dd635646c28e390ea609ec109820f00220dac1e58e5523d2435c01a406380c604cc002800f12ca317c2b28fbf00ca478c403849905224dec7d98f5f1cc6344465e8c991f92052433980c480cb018c2b2806503c2077c2484065800a283c2b2806503f241bc2ae4065800a003c159896480c7001434493ef05f9015e7168c2a800b40242b281db001e128c23b8feb1fda388c871928100ae018c178813502663704023800500e22762031c56521c6306c2ae40578aba1594871800f03b64a047118fed1fd6128c23b865b25de41bc7a68135008e07e402b800500e22c6c2d28b24800b326462f8d6b1ab235246c88a23000a1bd467787b5178639fc25d84f71b19015e9408fed104211a2007c565001e010c0c6403780ae00d6655841c801f1294007403396fe3412016c5eb0bce28d2007c399214a3efc76c8025141e010c2518eb51c6e02ac06b83e707863ad40308b1b00ae360450182091675002e0fc8b16800300dc6588057189600b4019800f19f200d469a807b001600041c783951a6e34ec69880c3128601ac1e683491df61ba437985510ed21e5468b904121762fac7ed82990b8e12ec2d58d2b1a7a17245d5840f0f0634e469784e30109015e1cb80338066003c67c939500ad00ce0078cf9006631fc69b805700c6030c0324063806a34d40318d33106e1dec379800f19f200cc63f8057006e32c4005905d00cb390c625406388ee003c67c8057006a34d401b8cb10016018c625802d02ba020c0698ce300ca146c2928d391a6e06bc25e80c3107101960078cf900020742031c477001e33e40a98057801e33e402b81711d6a040c63f4059862a4b2202bc0371962312c01680571992038c01a8d351a660d3c1f9800f19f2002c69880e500b234e423b851b00c634dc3af84bb20b21e043bb86ed0ede4cc4034836b0b42451a031c0351a6a0fcc005894301861ba437987510ed21e5482090bb00e62faa02bc0371962332407180351a6a34cc1f9800f19f2002c00083cb00ae34dc698839d1896039469c84030a3e110402c84770711016601d8ecb0ef21dec38d86f30d324b2a02bc035204a34d2007c063001e34dc28780351a6a002c02b8d331a6201ac4f640579a6200d469a834f00c6003c69b850f018e0fd400583cd00d6108c625879100b21ddc02b400f80c606a401a8d35006e32c40058d310076003c1ce838f189634cc05f80650dda25a2007c00f019d0166031847b01020162007c0a1006e32c4698803b006a34d403183f500160194374838f1a661d440078cc90736019c69d8d2b0e8a1c22033c00104fa09fc6978ec51a79018e69c80631a6600d469a80371962027c0338477091a20dc08a8cc8813f00dc6588d31007600d469a80631a660d3c1f9800b0a1a145c25984b51a6e031c1e6806b0846312c3c883a10eee1dbc69d8e8d06d6159c2a58137086e03e2033c0351a6a018c69983f300aa01ec00580011a62019c201839d0736312c69d80bf0ea23a0c38486e922ae0472033cd31006a34d40318d33069e0fcc0058d37018e0f3403383a11896250c3a886e90de61da43ca90bb07564fc4039c4bb0bca141435a8d3c80cf)))) (q (q (ReplayFast.packedGroup 6 0x16bc48040a1922224ac4948663000a249c34780a11202049c10681ba824f20243708005124e24ac0ae818c8143020c0508013125502862518083879624a403381571241004e3668012800b24ac00286cb1252019c49086cf0b82402499480a0800b1b2c49480671242170476c892900ce2484030830f0009004e351932901061b2c49480671242170400980a192462cc476c8a291c41004e00989288107020c490892702a60282041c9270d464ca40338929010624042df89a71245020e49380a11232246c33686a32652247c0938067125224044d3892301061e9440c93132272098c1b885e3037614fc8c64083934e248c2d587ad034606ec0d285e3265e020c77e41a58fe244e20d1c5ab0bce098c48887cd1039049e1e584450cda20a44128921201215744918ed90a5617ac88281bb1bda11fc70b8819244a049c3cc87f906923e1415e803b2499028648c891b0d464ca448f8917182e106c3de8f7d20d21e6449185e723e206ec49080818b763b62039c06700d71b1449440678d1a019c03980a11255019e4888081124e01ac34680668103068c4958081122239d448a40818d1a01840828081122d068e34681a28103020449581a39222019e033891482d3408c22a8f5d013e4c3a040c9290b52020449186c90cca05a2040c9290102247448a88f3122206148e38bc900c10206364891f083624a42d481a30102245441a89108347178c30581bb0a5e2d32050c6c512520206364800d235201840dd800d040a2c5c47987c91ffa07bc813852f0fa2245c1b18919122a12648e3905f0d92246c0bc891d1e26247a039c92900e6248c0dd852f00c2003472e8803100208146d580810bce249c009c5bd002501ce0dd852f125201848178803100208146d58073125617d40404073837614bc00686651b7207bc48880a1009a456c78a40679252019c0d1891700e6248c2cf90311ca642241b181ef09b624641b290ef034901ce128892927a24a4449385e30b5201ca0d2c9290b3e40c48448363128a126448c41a3820a022403890c91356247472e85e309c2200441a891f1b56248c3679141124d063649480670eb5062e969926e82ff07f41b2417d9cea46c48f681ba82e72cc4254816d9236199c48b8169923e1a3c40480651ac9057648b815d123e0194722415d82ba08e20b0cff9037505762f590091245055e48b815391e60a344884145852a389c137413b8bea117c8ee8f30826f0b0c8a44135837617d459441339c3e39dc87041318d12048a095c709271d04863678121121625ba091c2f9213a0c3a090c123023a02540958187026204cc74b826f02424454978863f2579048636786c70262048c08e812102663a5c13780950a12121410041338d8e048c08e8095024210b40588131012e1b2c099821906320c8426d813500e2262a09acd23131504ce19c92bd23e504c6091811d012a04ac0c3824d049200a421d92bc8257135c32e9351188d048e1d78e9702460ecc09084cd02523774014809522c904a613a826f012a0934014412382420ecc1d784cd0046005c165913d063e3e9c124808f1d55048604491371d4904761f192d5228a10ea08dc1850bce4fac944823f074a045644d831e8207179c7bd40f98db2153423540f5a61a49e423a40e9906a06ea072c99116a1038e2728bd881af4ae441a40d3956e030606980d7037629640108988816b034c29c80b515f6030456e8b07019e383206bca590182035c2e3800d0d2a200c3d6806105862c1c05a8afb01a62b744c49309051a2c9c565925f238d035e05a8afb01a629643648b270b8e0184161800d1cba424c57688011b56200c1028f97163214dc8bf8a77222a01ba05ac0b5001a06ec06989d70d2a200c4048801040a1f5c6d58ab720122c6406b8b271312417c03040d79f2e117c1618aa0816b034c05a806f156e296406ac539276e07dc0fc9365077e00a205ac0b501aa0edc38b80d281ab034c55b8989051a01841618d5f210d034e0608add162203545768da910061f243cc820523e22b2c08280711312034c0dd857d14b1034e0698b071312035c58880d515da030456e8da910061e648f88acb1a322ada069c98901ae2c4406a8aed01822b746d488030f3247c4565810500e214340698f39156d035e58880d515da030456e8da910061e648f88acb15f629642c0898881ab035c58892a501a6030456e92a51b962b2c58c902f10061eb43cc80d514b1035e06b859b001a01c44ab8aa10bc6182c6d68b2681af034c0608add16221a5440187ad0f321a346e58acb002203564c48583012e408c57d40d381822b745888695100608143e48dcb159606ec2978ffd03de26243e88a58819f111c60740c181822622062c4af1f5d0306060849915d903062548b071b52202c3e184af124e06f47d1851315f6136c22a8f3f156d02fe0dd800d1f3902ee21c8e148173199c5988de71b6246ba05ac989156e02e405a86c9160e417c8e38afb02f2126435f40b98172200c34a8da500e22a8205ccadd01722bec4c487990f5a160c52c40b9931202e40308b3d156d02e64c4905f156d02d64c481051622028e1468a5881431b1c493409f808a03b40ca8112810b0824000408399b62472033c321064e019a039c9290eb64a9c190806792264c0448a4013922a019c03081bb00e647ec490800d0d1a) (ReplayFast.packedGroup 6 0x1b1435c80fc824714e424340fd8d061cfc0b6400b8d8a017419884a501fa094c12d82e9001642143418dc1024600a2174d1431d29096e341845b09fe0bd439a855c84a70174196897682471974177837f219649c424a405d894a017436280fd8a722c5c29b853d03f20c3c837405d80ba07e436284a5061e03f42488f5280bb1b143418123004e3a8c1bf90cb0586387c02e900904a60bc451c930524e208be146897680bb1b14091837f2196387c2ae825b1d460b0c7ad8683141e0ba425286c3061e0e6c1d084990bc6435c000919505fe25dc04581d115721a5440486e1156e2714317822f00ba01aa17fc271052637240d0897685d31b1424684a52531048e842868321f600a40ed812285cb224c04e42e3968e28b45f942e183b63f4a16ac477133e139416a42d7852a439c13742b5822e3ad40b286088097093415a804a85ab13744d242d18b522c6a0f9cc3d03e633da15ec191022d0ade4b888f0856314e42ee906110e2285a08ac18502290aae0dd800d1ff90a960c0884910da429c40985dc85330aa472240358b4a00d2148c1b90e4d0a1e154827884fb139435640a7889a13ac6f4919710321f243d680a70aa502860508a20805f08d401742798b8e443213bc667235d09b6871826c84c71024600425b8abe38fa121c2cf020908e62a1938a846706ac99a423181a62c92116c60d2761086684a8c2484271954649420f804e0d6a106cbf9189d07c61708bf083d315141be41d3a6c2122a0dfc6df0c9e3c420b9c2c301aa47820a6c0711cb904ee27c8b5680d7273c09d8b01037e06ec0a68b0703a62c2c2f38173055216ac035862f15321fac6d58fe68277074c0df814d160e06ec585813b160614dc4e782a9221a2c242dc855c83a71b1409d8b030cfe06fc0dd814d160e05cc584800d00c201ac580853700de06bc4e781ef10120aa43a186e1047a18bc10385e324c506fe4c08aaf02e62b0c0df8ad503a62c041b1813b160614fc528814d160e3ca49db85e3074a273c2d582a90c5e430c3f681ef0efa396c9eb41d394a2008455741c187164c020dfc4ad14a2053409d8b0303a61b420b9c173139d06c67f38f311ae206ea0bec7990f5a160a0b9c173029a2c1c09d8b030b564024580417382e607040b9817d14a21a5440187990f5a06c456a8981155e160c82f8af2836305340be8173160e06fc580813b160629444c0869510121b840d881bb064a36da0d8d2b30c1606c44348f2727ba1e4c6d141d390d22aba0bec1bf160205f40828b0882fb1b140b9cb0b029a2c1c5288173037626041468103160105ce09d8b0302e6183c0a68a5113022abc04b8251200a09c20b9c13b1606294441a8aae829b294409d8b03029a4f445574069a5b6092c9a293d10d8e16dc034414d83760534580852f14a204ec58186c716161b2c584800d1cba444440181ef0f9208140b98ac30fa226020b9c3cb279e0d941698ad4829b04ec8fc8b02827704ec0a68b09139e16943658b06829b169c4e7413b8ace0534585813b16123de44008dab02e62a6479891090bc6136c5578a5100c209449b592f91e522c0447f8659010e041479f8a1482e7159c09d814d16123de44018205161605cc0dd81d32192178c5578a51058609449b58f291e962c0432c86531ca607bc13989810302024443b41738a6617d42e6875b047e487c557413b829a2c2c2b386cb160e04ec846914115322abc0e982c303763e5c10287ed067605ca09dc13b103a1b840a686cb160e159c0be81bb127205ca0becb0b03a605f209dc14d16161b2c58384ad15aa2a640f48b010b863b644e7813b037507a6193881d0dc220643e48a51212e4fdc0f789810e162b0a0e9ca5106424c04557414d829a1b1c58341c18d8a2c220dfca51051a26020dcc28d180905363628b09155e0534580866514a2273c154804d215e06ec2f1936a829b294455786c51612199443a9031205e394c4018809101620340f787c9040a1b8438f87670ec206fc56193f715aa126491f84af15ca06ec0028e7504a242cc54c8309027a0a8c09291b3145e06e466585ed029a090a0dfc43f0f4e06ea0d9c6c51e3106c63058ed4835f01c434a417da636273a035cac300d605f44c0406b8bce2c2c36285e716162b0c58481af15ca365c56a84af00d62aba0d7c4991d5a2b520bec17d095a2c240d7866709322b920d7c52f0b8e1a442e580be82fb2b549af836314a21f1c6fb87d915e62abc0be811b161506a61569144834b03549d341078932041c2b181a3861e1c4a0c6c5eb0b463ee20b9d2a10c5d05b6187835c82c33d7c5ac412795fa049c577415d895a2bf40b084ad00ce1264257815d02da01ac55c416d95de2a8c24092fc82c312b403384a9037a2c220aec4ad09522c220abc6111fe5049e0b08acc814304845af4083867a3d42039d0011b7101ae18782ea80cf12bc002401390121b844158e44800b004c04186c50009004e002801300e62482009c013124e1b1c0024013800a004c03540659fda46c2009c0050d92004c598816c8027245c48f841b0026019486c4013800a01c400685a30a720e1c4914005800a249c00981271252019c4908157014205ca0abc1270105054e22a84d31eba48ac8904127895a004a050c499002702844908067002624a2050c0a1002724ac25180128143001449389290142)) (q (ReplayFast.packedGroup 6 0x1f6c1348f1d223e08da0f4c0d703d2222a06bc07700f601d447688db11a20f5c7908e6e814f1b2c3628097216a029c1bb834f01ae3eec1e3802506ae063c9138b1f02c722540b181e980f601d41eb81eb0f0a1eac466416380ee236445282c1119d035e1a7818506b9029e0f486c5216a024405384cf10fa1a5c6e940a784221b140f48269038e07bc85a86cb032a024404b80d7112a1b1485a8163014e22ba0b1ce2b175a19ec85c8494814f0bbc5d682690d963a7c053887f0cf24a44306860f0d961b1434d8163146d029e0f79215014e22a206bc09705de065404580910302035c7f9802910fe4d7490a8b1f2602225417480a710cd0ba603b88a111864ab446a40a780f601d4296902106c6231445f80a71181084636281e904d2071c85a86cb0116024404b88b711c2238c46e821111a60bbc557818101ae00a443f8b1f014e232a108c185155d07a610886c5216a1b2c0458091012e0ba436286cb1d3e07a48c742e9867e09bc174887d1d260f02174c08b012e0ba49ee83bd2572370a19fc1930122093c2ec80291b663052108c6c5216a1b2c0ca809706ee0d3c1ae834f00f601d40c283c7259e0d3458f82110f0a3c741ec8add06c6239a108c7ab0fb2084419f88cc86ef01ec03c88df11c2238c7a487db103a3f9c557889f030a19f41618fb086e30d3c1aec8b3116207ac44a434f80f622ec45e88b90c9222d40c288a8869b11d47ae8457078d0d2e8f48e9f22dd0d266418ca70ade327a19fcf1b11a9084603b807b1e1a367c45f41eb80f601d403c8f4307ad03e61288cc11026177a065c65908b2115422b82ef195e1e4c01440b59e2608446cf4039807207ac54a81eb010e018405a80f9019601ac2578a971f460b6e0de800483d701ac04380b501f200e4082806103d60b6c55f8da910021d543d1833f04a20d2216dc1eb0072041455f80f9010e05e40f58061016a032c0828f13158107ae334808700c202d407c80cb007207ac6d488010eaa0d2c257825105b60cfc0bc834d0d8e03021a6cda9100236ac23791a0869707ac6d488010f46021c03080b501f20d2606580672072293a19fc31d063e0c8415d8ff700cd07ae33480f9016a00e40f5833f14f616a420d8bf7145d0cfe04382d30d8e29e453e83450b3e0c9c754908883d719a404380b501f200e40308bc905b62bb436386690d26200457181eb15e10b6e2d4841b0d22202c3e181b19e6e019a07cc03915562a3c55780f9010e02d40d882db0b522adc1698ab285b72abc6d488010f4612bc48a81bd207217ec07f8f5d155906c66d488011b5611bc40587c30f46167c2578915037a40e49b985fb01fe3d745ba86c716e503e60828aa6816b00e408281b10b5a02d44fe8087020a29242d4859f00c20b6c1288bc9067e36a44018799088a200433380f905760c7c5608e0500d50cfe5c293d117110b6e08285ad13dd02d62d485ad0b3e02d416d834913e10b6e4f980b585b60d8c19f8061010e2f241a48363016a278491a8bd68693199c70c91f0867f1b8c4de42db80c22b541a58da9100236ac50380b5067e0d2205ac06110d24f4405a82da86972ee45de93d114e10d2653a86c714e506c601c81b0867f29842378a7083630414030808700d60cfc0d88aa7157e2f245608f1304ee08460bc83a51be906c68038691100236ac0308dcb15a22aa4549846f15c221a4363834c807301841a4834b0932084401c895905b60d3c72e88011b56372c05a8a4b155206c4549434f86920d2c24c8061042200e44ac8eee85b72c9c7568ae0842340c41b18ae115aa40bc4008dab00c2021c549832725e6292c5698bc9155100e624c834b069200e41b18ad8807304142a5803909fa2f2a01cc039167e372c2d689e8807321fc7a08ad91b9611b42d68e0d1b5a200c40087c90f321d54238846b0072193c22584491bc20b6c10881d50db50d2e24c806b069204141a58acf010e04141a7806106ba2e1459a859f064e42242708b8117922d9a1aec10500c2021c70688031002202c3d68dab0f860d7459c889711320dc459b84e12692338491c8f65265a47042fc81ad105d0dc65e48b2a86df4f741ad435d9c1a20046d58087020a018419392f315822f24553435b8d423bc443e434f94de297c193872b09b61384536845b1e7e29921a5c105149201844ac806b069204140438acf1dde14fc72e88011b560d2c27080cf1ee10d2e54883271c0e3cc426d85e3161e20d45b4434980d601841a486c7093236bc1a5834d80c21a3454e8231254a106c6e58a2f15b20a8c72981ef21662aa21a5c061020a0d2436380870d1a152c6d78ba3153a08c456386911ca620240f786e1154e423c12890b3054618bc2f18e9314290d260828a4900c236bc52a859f1b96126452540cb9f42240c0c28c0901950d1622a929c867f292c6e58a48867b1b1c11843338c5a0f7c288432985de0802184c06115710bfe6b1826e85eb39ec13a4033866a00ca178c08713150bbe01382e98a8e0ba20f0c20103c20ba6127812284b701844ca4253805241c49a842419a0e34442a88cf682db48a410041238bba4ad42f040fd929e23f202ec74d0b5617a2005c00b274e28442cb84a50d8a0c3c02e8b170ac62fb450e405d801628449d3832d148e4d84964824080170174196800b26c2291a005c4a500ba002c0918ed92012) (q (ReplayFast.packedGroup 6 0x12645e4886f249621ca174c3b11da2176a158c1a523c1035e06b88530f5a219c079810a852722d45e488a881e701e4044886081af035c429807b00ee1eb44358f0d079603cc148c079001201bc1b288d5179222ba079c3cb0f5a01e443d810b01aa218206bc77d03d21eb4455810b00f2215c5e4884280f301e4004800d037646ac78d40798376002400691ab01ae0024030807901e6225203cc07910fe222c8fc887a80f301ec03c910081af0a4c148887f01ae200c102877d001201e41588f1510b21b2446f8f1d108e0a3445c42b18d8e01ec03c910111d10a4e148887f001201e44728f150d8e239a148d00910f508de12690668423002495d887f1cba256400641e980f601d47b041678f5a042e03b807b0215058e35491410bc64a4443f413f84a20a44158410b90d63c3443940f3801201ec03c912b0299035e004800d0d29002642088910d9a002442940a7a63a04aa004c8610216029c00486c501ae2f8c053810b00121b1436580d700ee01d403c80f318d231dc97d819f04a209244118ba70c6231e46388851027e0ce46cc8e3318da422c63186a508f6234209fc07700ea489c63591d902ce302a079c0a700ea01e407983150d3e3212079c893014e042c00480d7051a03cc6268e2f202e080414992f91a8503ce8a1800881af01ec03a80791912092489f4009814e01ec03a81630012035c1818c9481af029c03a807b001201e4644824d04a227e402c8c9b0216035c26d86cb0d8a141c28282e90806126c1a78ca1069a106c19388a481af002403d8075014e328c03c8c89049a09444fc80590d8a326c0b186cb094e042c25880d7046e0c9c44f400982c6050408580a7001201dc03a8bad04220944938926d1f760f1c89b802506ae489c58f813f03d231c463b8c6f18ea03cc63141e982161b140f4421182c6042c0538df1062e08441aa86c524e20f1c89b8b1f03d30ddc0f4834e84230fe410886c511fd0c5e03a807906063212108c3c521aa4f2c33e86772479058e362821102c6042c0538317069237c41fc833f078a43549e5867d24790cfe053833e86930c54128819918160f1218bc0a7021608441a58bad00ea058c1aa8fbb078e0f141ab840b181622549138b1f03320d7418b8fb10cf221fc6d08c7306910d7603a8079191a322c3528c8686ab4f5c01092f9206a445a1a5c07700ea01e493890b504a231a2108c0a702c61b14108833f98160682108c0a700ea01ec4fc807919120c5464d825102161b2c19f41638216029c03d807500f2058c64489f9062a094464d86cb04221b1419fc07500f601e4644911d0a0e329465186a501ae23b2108c0a713f21b2c03d80750216382c03c8c89062a0604124824d04a20c5c05586c50422443c0888e932835084603a807b0036084485e835510fe185c64e82211901084603d807513f2382c63e845d027214146338ca3126e051c4088c3082c7042c0538211067e1b14204834b1f760f1c1ab8b1f244e067408586cb06ee058c1a7434ba7ae00841dd804903c10cfe1e293d705de0084782421180ee01d403c8e0b181631a412883c48217029c03b807500f221840c28f57179227e40ce8c69049a09241a589fb0216302c19f86c504210cfe0c289f900ee01e403a8c6904920d2c7ab818513f2067403b807900ea31a4126824913f6042c8ca9261067d042e513810b077237521a5c185033a1b141d78a2704220cfc2518508867f06140ce8f57098a134c7d9865d04ea418c18d421189363532053c6c5014d07ae7a582cb02ad029e36580a7012e07ac10880d706962abc03d8075067e1e141bc40d780ee01ec47188db117a035c78e849b0f0a14a4464434b814e07ac108808b0122025c03582371e96094432d82cb12a60c7211bc07b06ba22d432488b8842301dc03d88e111da23644598f3d09c21ec43d987db103e442445282c3209a0c7c7a5832104d208dc996932710fd07ae053821106e207ac45980a70422025c1b881eb11da022c048807b17921bf44fd88e909b6094c912846110fe135c2df834a83d7024404b81eb012e0dec20d88a886f701dc03d807919e23394133882319d233d43138ced0d3a33ca1b8ce9f25ad07ae5e486fd13f64a0c26d825308c2489c44a807b00f207ac45c88990cde0c9c8a641eb9e3a07ac3c2916b114508460538091012e01ec03c88e111c608445578bc90dfa4a0c46f8bfb0bce3d2491387db113e2074798421189ae118c2308253155d029e36286cb014e08440c28aaf03060dec0c2809706e10dee045809110da176c2f0824f21e621f2108c6cb0d8a025c03d807504222abc19f878511660de61eb88a8867f22b43d5807700f63cf444a4211814e1b2c3628091012e01ec0c082c10422136c28384110a0a126c174834f067e0d341ae88e9244a21fc2df924086bb01dc03d807507ae07ac3c292d111ad0d3603b807b00ea23b446d88c907ae3c847e2433f80ee01e485e8f3310fe0cfc47688db11d617946dd433f80f6489447488e5083637a2174c077116e237c47088e31f22234a160c86d276d084605386cb0d8a01dc03d80790422237c47088e311a63d242f387e50c961ecc4658f0d09362b52108c09700ee01ec03a834f03d2126c10888ed11b623241eb8f211e19084610888d703d62362108c181012201dc03d80791e7a13843d88d4b0f12) (ReplayFast.packedGroup 6 0xee73a897680271b2416a86770026198434988030f5a1a0c56a80610cfe1a045688ad90d8e08c42d1803b157a0c8c5698d9f1b62379a01dc8090dc20a644e440138d060b5401c80610cfe1a0433086a30076079431186931012202c37087c3002628ac0358ae7158a4f5472290f126e6178c15184db09ba06dc4c181e906de294a009c2d503ca00ec3308693166201ac009868300c229241848aa68027106c009403b8076079633b833c80771a0c16a8061064600e4340866100d61a4c401880b0f5a1f0c01d8bd503ca091457341e58d060b5401c8af4807701ac34182d500c20c8c1e585c700721a043308b310d1e200c3cc87ad03ca3e146ef803b06a6379c6cf841920890796598868f10061e640f280ff15c62cc434788030f5a111c4be8e5914990d4e35181e88613194c32b83088647194c32a907b0d763d1216ac67705aa0cf218bca69013a25ca16ac67714b619dc55c86530cae0b540dd83099e461af479442d58cee276433f8b1b0d0600d455140e581ca2d82165c15d0971029e0538f4683cb3e1477241d797ea05f456a41c585aa267c4ce89a082eb01d4184413580ea25da019c0fd006501d609a807502ea1b3c2e086c7038a100c283812108b6424426b8187239d07162e086c7212a075c3658075082210342e092e902ea425484081e5061e04ac58d80610d123efc73f82fc82eb079436785c10d8e01d428282cb062e05d40e2850908221b2c1be830f02562c6c0068d1109720c8c03343178d8e01d409a85c125d21b3c2849113081a1044903908085971b3c432850506fa073a0f2c0750d8e1b3c2528505239e118c0c387e8838b164c208850882eb1b3c206850880eb1704974807502ea157432c853b0a6e28440fc90a5038905d62e092e902ea425411141758b8242543658388826b0b2c8e740758b821574329853b00ea04d429b86590cb60c6412481e502ea1b2c4c5417580c204dc883806e826b196c03a8317063501d63638075026a23fc2e08565081e101405580b10a6e14ec3298fe107463a3c0ba902c826b1b1c32c913709a21b2c03a88ff0cb614dc2e0835308020f748e78645026a39ac0c0898b06fe06ba09ac5370a5601bc58d8afd165206ec56681351b362bba1a9c42f082501d632d85370ca6196489b86c70b824ba436793e106a61b2c2688e970c8a01d41958f5e80eb0184a06807487130c1c030800116362a8c10489d8870f04840509137207e0eb48018be286ff20046d58803040a26144c68f97130d0df68ac89fb239d0dee40e86e11e010c5e0c091ce81932af40dd8ff515a5018e2f5859d0a5a0b3c0d780632382063472990c9101223e43eb86e10e7615c491183ed01920c5a1bcca9504122ba21b8c0492409097e22b8eb0802b402400a91e506e10056804868d04be0dc4008832d065616f49a285fd0d9e3d7c13186450a1237e400a4371869204840bf425fa0121a341b890090d1a05fc195832d030a3b3c12f83778d9e00421b8c12100210d7670f8bef08c908be1178a4686ab2a9c14c89c48427182c29b82c3065a084c7cf434f954e01ac0d7880b0f86202437080710c290d364e6828703764c04556434b949a39d455543498d1a004219fc1f900dd0c0e1818738801300244b64339801213c218bc0091fad0c0e00486d4814b002405242d780121c02149d0e305ad0a469488b1a84cb23fc28442118d461b1457f41e995fe07a43638afa83d307a457f415b860205540ad81a083d31b1457e89cd03d22b040cf841b24f907a657e89cd0b5e25fc34a8afd139a16bc40486e10552293c7b48632839710541f3419f8d9201aa0b5cc030781059e1a883590b31058e0b18d5b0c56362a0b1c6250c4e35520a7c5630b89052e6c6856d1af502f657e917b1cd21e743d087890e420f641ea80bd00fa05e4592898b0faa2c2425a8005033a067c0db80ff029e052c015873d1f59053612887a91e95042e8d693d481e714cc2f285a52019037e1b18f672405035e1469017229e38ba06ad289203e1a9a03dc32120b501e68198ff480ef16948af40758ba634fc58d406983963a82004c00900d2200c0d78075109601a44018da5001101d603488030012369403b8075001201a440188a7114a08446d4889c80ef01d40048069100616bc9a38e5d114d01d6004806910064aec43f886100f221a403a934710a901d6363800901822182034c86100d201d44358009010e214c3d6830280eb214c06b8079001239d40a6889480d3214c08580f300d201dc03c885300ea14e40fc81f7108221f435a86b110423d1c4da8269099a35140cf407580f61df403a407b80d21b2403b885300f239d406a816280d301dc429877d00f2042c0b380691792035443381e9108901a60b3877d00d201d645781e9115101a603b816700f601e442980090d1a01d40fc81f700d20a4442081c710fa0994125826909f6148428e80b30342067406f84cd02d63252148d1c9001101a642980d700f20024034888110fd059e079885282171eb4233810a80ef119c429816700f601dc3d68f0d10a61df403c800906ca0a440f4829282cf03cc0b34163801200e443d40d790a6218406b88011b561eb403c800902c601ac4208499179221bc05a887282c701e412880090d1a125c36786c910de08c444a866702c60c84193930110b90c0e03c807700f6))))) (q (q (q (ReplayFast.packedGroup 6 0x25fc1228af48417004c57e807300c207a4a038a7e80272bf4039801303d101ce55681e9041601cc2e380750419047604b811c841b0b0c57e81af100236ac401820500e63e5c57b8af500e62bf40d78803040a1f2403881e912fe0b4c2be8ad326be2b02105c0730b8e07a44bf923714cd01ce0398a4e83e30c8488d407383e22bd455681bb12fe2bf40d788011b5601c4331825102524c04139832103de01ca0f8c1e912fe2ab40f5c02100e907a60f581bb03d22bec57e81eb00c206bc4008dab0cc63dcc1908afd03e207ac1a6806083e307a40f58a8315fa2a0400681f124d507ae4e6825315fa082c11e897f03d62bfc03781ef152e19a47338a4f040e0824146820d15ed07ae351820b149e07ac556425384162a0c4bf8021156d082e57d8af5041607c457e823d007216a49e686c90d222bfc4008dab0552278c798908d0bc6094a105cafd15ea16a411e8af504160042129c9f5106a286a105cafd00721b2457f818d279a42bc2f1820b106a2bda105cafd00724f340828b690952082c5b6423d847a092657a897f149e09160108aac847b152c008823d15f607a457e806303de06bc40486e100e22bdc80a8251155908f62a58afd035e2024370874300e225fc008824515ee273457d86870a7e0aa400e8633047a178c20a82070bb6166483c8bac848b394c57e4133840e45c2091c5391d86048c1dd801b02664e9a11bc2c307160c6412b80b2845f1a1c6bf8d45180d087e2f185eb0521084e859843f04a24f5c66890f724dd080e16191bc83e326fc54141eb8a7215742dd813082ff0d940f781af10061f24038817f1306394c7fe898527a2261a0f0c2cf010d068e24c84af03463d720eec4a90da107661618683236208dc32f417582060d9a07bc56d01ed057e2ce82d081b303640e7415b96ba17ac5ad415784964b4c138407980f23382097c4e1025d055655a933a8263008409f412f888e3fba094c08b01224c04161838b1e963fec0c0886c80cb179c03240d784a2035a032c7e1103643d2025c5c11db205d2009c6cf0071002e364800b025e004c025854b00c206bc40182050f9200344c3935f02ae25e2009c01303b1012e005897a802704bc030815b0d1a004c025832d05860194098404b801625da009c6c9025e2c5c0058013025e1b1c030815b12ee0cb416189af238e0c640f8939f049a04dc0af8301030e0554413832f06ca006c025812883b3002c4c1416b9bde36f4851415ba012002c346815b00760bc20adc00b02b60d940f78061001a06bc40187c9130e3ff44c1415b80161b240978061035e200c1028157962e261c4c189772362092411f8f0f074a0fa2097c00b025e00ee01d896e825f1a3400582f081274f8c101406d85923be2005c00b0d8e01b402180610d1a00441598ed90e220a8409781570302024c1528e77223d024e0498ba482af018459e868d0022055c9f1912482af1a340088eb700dd04be00586c700da010c346801100de387c5f7812f030a37749f18028825f002c363806d00861a34008830700c23b643888001041a03265228a55041226e2021c0610b8e1a340108bc904a221a405893cb04e63fac2e28a2b060e38fc8728d491932000414081d91c76317c02181e1054a094a058c08b012207ac0c0815680db1b240058039156201b400580130d92291c0308539067e01bc0fb887d19ae1ad427f82cd10423d1c8db8d4517c901b6058800b00c2291c14682ef00da087c10686c90d8e1a3406486690d262024370806b11060d5411840c9953a1a4c4048aa111062a9c4e286e1053201aa058c6c90016023601c8ab080db002c03080130162184c036808d019220847a3816b246639dc9d340c980160184309806d011a1b1c1a4408d8162092c83c8a1480db002c03086130d8e1b246108a47051a4f741258e2f0402439402492aa80171b1c005868d00da39d4008800b23621b24626905f1cea471c161832d0d1a004c29c8e73011a01bc1098fe102620d72046c53905860cb4009912905d202cc04691b9156a4b8c7308dd080db03241178aa901921b2403681ef035e20243708071148e1c2c55b406d835e200c3e4807100d62ac45238555012e01b2064caa715521b24064806b001601c40098dcb156206bc40587c310121b840388ab7083643c49b993d51c8a0ccc26d81b70bc60a8c19888211f9a0774134835b206d032603782d480171b1c064812f051a002c364834f156d002e19680c9025e01bc0fb800b0d92004c8d882c3201226bc62682690442056a064c12f035e202c3e188090dc2200c3d680710d92004c363824523620cb48e3905f047e05e418480c90eba2c04199841b158903260d78803040a1b2419181bb0a5e0322191c1af100608143d6807100d606ec6e58ac125463f142f184db1e16495a184c6c9025e1b1c12291b1189a450a16acab100e22aa46e58aa680171b2458b86c70d1a002c16a900917f90b5636481af1006002c196880b0f86202437087c900e2004c16a8ad515ba0ccc56b841b05560c9455e42d58d921a3403881af1006002c82f91c702f246c411f832d10161f0c40486e1040a1eb400986a300d608c40dd8333083607a40be8fc5158a136c6a392a28017002c122cab7035e2024370807115522ac475681e503de1c2c55341e5835e200c3e482aa80171a34364800b0971) (ReplayFast.packedGroup 6 0xbc04f865f16ca02360468a68815b12bc019802f09320184165409f805e1264014868b2012023480480330932141401784af0052174c036c30d165e35a2022c039072100a60198045095200a477b802f08ea4b7432c845900da485404f8097013a37444098e64813f458c6e8825912a501b677b84af03a241fa014c045095200cc084811100da44bc014809f012e02741da834110da24ea04fc045095200cc036808f82220424017916507ca2df4368806102b901b6088802f004e023c8b18259054a01b2047c097032a01b404e4045895200cc24c80450a0a00bc04785d3095e0c3407e81cd1a1d02660f0898e811f00bc01c8033002612640478ea5074a0184a0384af03c21d345a98fe31685023e02286d080d336a46fd80b4808b00cc009802f09321b24034803900c201140dc88690d8e03e40f089a3074a2d4c13b8b42808b1b2403486c7008a0f9c257802f00c200e41c7839b1db22ddc9a7808e808b00bc364806900c2126438184af00ce03d47db830d039a30cc2398045013e41c404c831f06361764359865e811f07844d1406982ba00ce0348033011e02b401782f0815b11547ae8fa10212437c65b408f811e01a4019802f00c219fc12e8f5d09521154056810915d6043c18b40ad811e00bc12d4033811e12a4257802f093202b40ee8121186e00ca078c039132502b625480ad01cb025c8b286d0815b12a448580692012023c017808d062d01a6034808f895e05a2034c06907360f9c7ae84af013e42fc034849909520e6c1ee83af0a1201a424c802f095e3d74254839b07420f741d780ad08aa023c83c8b650ac61ac41b8408f80c20c2c2a580452182088c00086b12672156c18b808f039203f40f98d0c815b171404f906d217d00ce030830d006501a622a8f5d095e12640348eb501ca0e8c98e80ac81cb11547ae84af07b602b604f84d680d312a4033802f093212bc09e830b015a0f9c08386d3025a09248718153000201a43e0800d01ee04ec0de8d08815b00bc257830b22ca126409e84bb1462337403085f31636296c13683e5010a0f9c1d28b6301ca1054079402f895e00bc256830f01e100be056802f086612b4008410787361592078c02f095e12641cd8218815b00bc2198431095e126423383cb073a12b41c7839b061e08640568107012e4154368868301e228c462f8d751afa32641a38f7e81e308e405c80f1202d041e18780ad12ed03c68298620817328fc8c840ad85d61b4204dd2f705e9025603580b9155500be01783e7095e41e47db81891d6a126405684a900ce12b404a80f11b46485404d809f01d60c3c0e693fd0d06353428281c5105903c6257802f07ce12642548067095a41e486080231d6a0c3c0e68139186502b60568013005e0f9c047809507ba0e9483c84af09323edc0c484ad095203c41d8853f1afe0704179844327ba182c0e284bf0f5e20140d7899481e312b475a8ba707920e8c205825301e211d47e0921481e311cc1878a8d0aee4672056c02f07ce023c04a83dd20f212bc24c8f5d08aa12b495e83af09522c1401489e7061e0bb47aa80f0805f053c01784ad1eba041c25680ad0021053e017922b015a3d746f584a9095a115425781fd1c3e07ec82b900907ce0f7453590c10d06027c1d7809d273a136c5348a5d13823882056c02f0242291a017c02f09522c5a017c4ad015a0f741da84af07ce3ad40178475008a35fc09683a3029e18dc2ee80eb061e306a0a7c3b508ea01146bf84a90312175432f868302d618d40a7416b893207f451986d0805f11cc25783e7093200bc023921503b6452a017c3e70cb202b42ee83dd076a06241d8856302d612bc2e383e71d6a02b425481cd056e0044187863b005d05ae32c86551dee48cc90a81ed042e02ca017ccfd19ee30f40178cfe815b02b423a84590caa12b41ee83b1095e12640f1921515f20a040b5830f20b505ae09c816a85030e2c6f741e383c6452a056c3dd0bb20f9c1da8189076212bc75a804508e612b42548d7f0cbe04b41d182810159044e018803d187502b624c84af04a61f7c0228fed00ce38a475a8467079639e408980e1060a0adc7639083015a3422140cfed095e3ad477b82371cf2053c32083051d8e26ea0aac2c3013a025c368868320be05520c4c65d173643ea096c499071e2dc2056cc3d0062330c16780ad0ed61dc438a86f3025a4de441693a11a1903c670890bf01e20622129c80f0272116423a4249873a0f9a122d30104a207046e7883c819f033c009423d801639745a08690824b2e4c4978125167108466198914834b02240d241039cee39e408b824b033a3cac28440e982524f2a009c0130d96004c25680e915f6004c569835315fe179c25b86cd0946001411e806a81d306ec1248013238a27340748a970026084457f897f0b56091478087ed0fd61f246d58aad04a601ac89c8ae30206293c106c251260204a471882728207004c1088aff12fe06ec04e8103204e12641068ac084a71b3400942458026084457f85e7037617ac57b85e3149e20d4556423d8f2e2b8a074c0e9149d082e1288319239623fc14f8a1483d3179c0dd40e983d22bec4e6801304222bfc193931b0416178c2f38af701d22ab2106c36315a5082e1bd8f3083d31b2c009407382524f5a009c01315fe1b1c0f440138416004c57e807300c2)) (q (ReplayFast.packedGroup 6 0x3ff46f292a303de1a941b281f5030a2ba4701801282d72e545ce8e6f00261b944cb41698d4605a41908fcf209905a64d584db226d03f65ca86e7173902fe0178017003a04dc24c80bf26020c844d5875b0bc64f7407e8169002645cc5c741698586053c0a6922b06c904ce5cb86e7173d03f626d86cf09562e5c29384eb002603f44cc40bf8072019636780d2805f00740388032803b007401c86cf1dde00bc00e80390d9e005c01e802f0016005c5678065003a018404381371cba200c3d680bf179203e400983a5025b3c340bc8e80817f00bc00e801716560074017801700721b3c005854b025a27ba032c02f003a04dc01c80610d9e002c00b8b3517122e3495385eb0bc62e1441a8b66805f0074043813700c200e4367800b002e00bc5e4820b0cb63ca42f18065017e08f440488010dc236ac56e91b315c20cec7794065803a0d8c032879e805f007401c86cf0016152c0178b2d16de04b44f840bf803a019601c86cf1ddd00be00e80390d9e3ab455b401d80e200746e5802f003a019405f80c1802e2a9a05fc137035e20046d588030f5a1f24038801705864c041288f4b064205e486490010bc6177c1d28f0d00262f24809836480cb00bc0b4800b026e00740d788030f5a005c5b582c31e9605e44cd8bc901ea49a4009402f802e05a40d7800b003a00bc4028aa7058606ec01e8acf00c7198c032403d81822a9a017c1af10061f2403893cf0c8e0d8c05f401d803a005c0b48b8916ce002c5c68063170a198c0d78805026e0b0c0328b87260207c441a401d82d22b740b4897b155205ac00e80130376002c0d78803040a046c570401d82d225ec554816b0586002c0d78803040a1eb43e48071003a00bc4638bcf0a5e409c1d38ff5007a0d7c11f8285063e1144918402f835e2024370880300e200bc0dd401d82d225ec554816b058606bc40486e110061f24038800b1ffa15547c38bc7179e14ac32390931776282400e81331ccd05ae1618137001606bc40187ad0f9201c47a58073179205e407a81ef00260e9487f855482d301c40d788030f9205ac0f7801702de307c03881af10061f244008dab026e152c16a897902d20834155416f80e206bc40187c902d607bc7fe8137100236ac00b854b05aa25ec0b4820d037505ae3678137002e0d940d7880500e2152c16a82c300e605a403581bb02d6372c0b79273002505be16181af100608148438db506421b9c568416b90161f0c4008dab1006081455e930904fa004c6da8abe82d301c40058d60820b3ff44c340e59b26335a00bc10502d2039400b810502d203940b581370d8e041e035898d020e0c84980897682d71b3c0728169002e04120abc24f27b1005e00b897681cb05a408281af10061f2403881370a96025c07286cf1eea23ec295815720f23bb48c880491cf9039609b868d02d603920b4c105035e200c3e482ab03de08140dd81370a5e01c43e8816901a618744c6816b8052002a0b4c6c702d204140d788030f920aac0f78205037604dc29787d102d604844bb416b8d1a01ac0d78071002625dc161898d06fe4c248b984e10d0e25ec19088150406110c0b7830e82d304140d788030f920aac0f78205037604dc29780710fa2202434681690d9e08c20b4c6c90dc209544c6401781a606bc40486e110061f24038813704a20b0c87b831f011239d44248ecd1b4e005c6bf864d0a5615540f7826f054646cc70d898c82bb18a46ab4107835e20046d580712192384c8b985e3020d054e2688012829f0b0c7ae905f068a04240888689127d04de09b854b02771a341bb4137826e002c52e896f1496291c01c8a51162e01c40d782c31b964c240098f39149104de2548499007225bc5238a4d026e3b8c009413794a200e4523813723b63c4a09bc13714b904e63678a58826f12a44b78a470072294404e8071035e0b0c8b984e121260c8440a8a4d0636110c34481811e6a21da096d347100a090c09c868d002204b409b4139892616a44fb4137859e1a3418383350be22aea096c2cf0d1a1fbc030859b0b8a04b41188137052a405209bc2cf060e0cd455d8231138a0c9c80a8bff17c2092c863412d8cd21a4440187c9059e1a34183833510361fbc03081ef15622aec1188aa7138a3f0c2aa8327055218cc1e9900103fe3242087d0632131041e6e2801280b309c402c819881fb061426290ef24fd03de1c3811c81eb060412882c1276e177c02b853f263102c605893d681e7137400940f18836471c0bc82d90026417c4c140b5801a3882056c68303b20cb45b28136813f068c0ec86d0813743dc94a40959ae635bc25e8cea811f0aa4545406d88ae15049a64045847e0452019c4a9007100be10287c90a5e32a48134029895a12640198013005212a40228095005d01160228029132900be2548045005200bc0788994808b12a402284750cb201b42b1802f095e0c2c80490e300020a34064408da3be1302036c0330052011423a8459005e3f7404b808c808b12bc0148033005e126404d8505011e0114036408f81361264047802f20122d942b1868b03be11cc32f406d866a01b204dc6c7013e023c088810910da02b404b809b20f102b60148a46813f00bc019808f004e4cec0308316811f00cc04f808e808b01142e9409f812e00a4088810904c244bc01782cd015a0cd404b8029015a) (q (ReplayFast.packedGroup 6 0x14fc009800b035e402400b8c0f150d00b6016900900c900b6006853f20563c5c751802c807b26cc685806a805b003429f8caf20120b5200ed3d5230a4a7a006c03d003a00340168045162e01d41468abb154e01ac0dd913b15523fc41be8012808b00f4006802d026a2c5a01ec01d2392003601e8045001a00b400e828d131901160169009003a0134030800d0d9e06bc401820516462c9c58e901922aa263455d83a500890136030802d00260034367801d00321a340d78803040a402402682310376387458e404d97622ed45d782a9009900f6006801d14b9003601e897700c200b401e800d1cba0074161900906fd00f636780d3005a1b3c8048081005a01bc2549009093e12d401e8eb51f96182201ec02d00d21a34187801d0d9e185c030806300de07e40068e5d10061e64293808f25c603fc08c80eb01da39e401e80ef063e004c48a8e010eb2337a047c02d00de003472e88011b56198c00e81a1033639e49918c33122a0b0c3838319255217da040c9c1016901a609c802d003201a4367808f031a4024544406982720a1c00c406380c600b41468019050e295a031c02d0d9e028a016c063003a005c58a8019005a034c14381ba805b1b3c0164065802e294a016c061003a01a40168065010206bc16188011b56029404f8013210e06141908f4f12c1029600b8b14813f201400b84e121264694704809f09322e441d38be6813f2f041d38b828103018416180f680d3005c15c4065802e2c0200ec19f00c206bc40486e100160034346850d003a019480486c7005201bc0348355156d01a60fb82c3013e420405640658d8e018c00584990a1a018400b868d15622b9c06980f102aa2b12031c017130500b600b8ab0803b143458b4019937200644e2801d005a0694010801300d23b642e085bb027e002c24c8962805b018c016800b13b5018e4e2801900ea275c006801d0a1a1a34014849900c6289450980611bce027c0094063938a006403a89d7001a007480480290d2a202440586e10f86185401689c5140a0db44ff402d8032271400e808100ca02940d2800d00ea39744eb88090dc200b489693d500c628240148a00805b02044e28019014a069403a86a30059029600c80810d46271400e801309c2029403a80b5005b402401640a580261384988936a80cb006404089c5003a38340328539034a033a032c1bb0cc638344008dab0102271400c807500ca275a040c9c5003a143404080a50026242c4ad40a5803a138404089c50a1a383491c872b2162200c405841507e20c8414587ad0f863d9406381a707ba0e9425f84c308a205ec39480a50eca20ea040c01d01023834401880110161e643d68dab0f8602fc00984e11cd210f467091c324724d247b2872b0e5206b41fb83cd0516031c42680a4817f006403789c50106256a040c01900de271400e850d12ba272404e80832276004c4eb84e1238202044e94083830a00ca00ec95d002e27444e786cf13ae26e436489c5004200740d788011b56276c0dd866300cb3dcc031c33b04f100f60fc81f70d920a3401282c713f613140c18a0d1cae0ef40e385210206066a019d3e31d6d00bea0386d0803b26e4030801912ba00844e2401993a2005e09b8017003a006432c845708aa00bc01e803300e206bc40187c9002e00bc1b281ef020900be03181ef003204dc00e802f0caa005c22a865d01963ec4019807108a6196413782730122368c0f68c1117da1b1c36786410c7614140dd8c730b1900be11f802f006606bc00e801908aa004c09b80170196200c10280650a5e06ea032cff50375018e00c801d026e005c06581e5006700cc00e4019803a0064019403984de062c1394019803a126401c801700320d94031810d0d1a0c3c03282eb058606bc40187ad100a00bc0dd84a900d63354009925d074e3fe48d28af080cb007400b801906ca018c0868499035e202c3e188090dc201c448a84a900d62aac1aa81bd156e3d443638aba80c711d400e4039803a11d400e84a9026e006400b836500e606bc035801d0d1a0444084886d021a0c3c01c88090dc201c4017854b138a018c55980650106000c5ef822904560e843208c508107081c7f692c3226901964e285c5156e2fb472282a31839018e09b8019002e0d9403981af00d60074346849902220424436880b0f8600bc1698d7f0da22adc1c0820f069603cc8784039826e006400b836500e600740d788030f9201c4017868d1f0e12bc18784a900d6349c1cd8ab31a4a0b4c20d8ab6803306bc40187c900e2007400b81370a961a340f78e3f0aaa14ac0f2803900320804915803d995e25da01cc4a921ca126423a84af1e6a05b4760830f06524f740ed8683029e3e4c54f82f68033006401180c505dd00be0608017003a04dc24c802f0b5200e403081af0586200c40488050f921eb401e8ffd00c607bc1b28acf238e417c0bc80130f9a178c3e784db1c062afa01ec1bb007300bc00e84a9026e188c34680391cea1b42017c02f002e1b1c01e402f805e005c567402f8182019400b801d093202fc0178e5d10161f0c07e8b97173e020c09940fd80c239744008dab100608143518017003a152c24c816902d626ac07e84db1bca3cb40bf81f50e8d05ae00b801d093201840b482c31cba20046d58803040a1eb43e48321209a0c640bc823f02d6) (ReplayFast.packedGroup 6 0x94476492db27ba3fec8408653141500be01d802f061e00bc01b8271062a3ea400c40378d9e00bc00c808b20ed00be01d8019005e0a5c19581a904de015c02580b4805f00dc367802f03a2033436393cb04e20c4494b80bd008a010c24188650b2a40aa021d1371b0100be51386c711fe03a4367803703861b1c0f58a2711fe0b0c05e80bb064206ec04f80bf018a43f400984a500e2360c1d3806f009a010c302802e818b002c26d8dcf0c8a166c060c1610132251c01640bfa43a091a05ec0d7070e253205dc6cf02e24c7a01bc6cf01b6073c01b81eb1ebe0a5c0d4826f00ae02d60c98e84806f1b1c01b8337053618fc4b28016806f3acc36383371e760a6c137839f05120e4c01b80988147006404fc499013e00ec0908505226e415204fc03b008a02ec24c80b5001606ec297806101460d140dd801300e211341d38ee70576027a05dc03b016a06ec005852f01761264161834500e2027e00981bb013e00b402287b10f6619b41d387db103e1aac7ca85d08177126403040b5a27604d2005c00b162502b6005821e814b002c05e40a380160b8a04fc00b024d02660058b1a811f002c521408d80162f4a043c00b1611020e005896a8103002c9ad40718016174a037c00b17b501a60058b4e80cf002c52d406580162232030c00b15dd01360058b8a808b002c566404380162e8201dc00b157100e60058aa28067002c56f402f80162eda016c00b16510066005898a802f002c4ec401580162ca40f4823080230c5479d400d898a004a005c00d0016004400a801915662aec154818c801b003400b85390d1a3d6c1184017802e0044558400b8022291c016800b002a003400c868d09321b1c364802f060e00a41498001095e032c79a8033007601bc59886d303ee00e40e98803072a1eb40358a3b0942004c1d28d9f06f100ee2e28bdf02da4f743578dd2806714e42a385c5006500be0d788030f5a1a0c016800d0016126401480cb1e6a00bc29c86d30cbe067c9e28395041e097c00983a51b3e0d2a017c00b005a1b1c006802901963cd434684af061e1a0c03886c90932005400c85c500ce00bc17f8fed049e00ce1008bde805f50045d98fc70f810046016800d005e1b1c0088e7500850046006802f00161b1c00a868d002214e40378499095e413c187888901920002017c02d001a00ec037802f0042020c019812304b2149c8994033804200cc29c82e9017610c480e8237246639e4152402f8d1a0034017803a807b0a54111829d240100ee032803b005a0034128803d008a0ab415791cb0cb6271a022c251202e42cc02b8bc9065100f634680151462005c2e2803b052600641838b0d201e056c5ad8d91263226a201dc02d002a0034161803d0d9e01145e4825102523d2c87b93cb030200ea022c68d06ee00f60068017002a00b40d788030f5a01941618bc904a204a47a5801321ee4f2c0bc818100763a5c3008ffb1fe6177c32c8f35074a3c342618bc509c22b5201dc64d26323a4c8c8886d2466285201cc1af168a1a42016c017130600344b7802d010e00e436785c11e4a25dc0838172807300b4006896f002a04fc4bb402d810e00ec0064015a01200b409d802d2012003400a89590691005601c802d2012005400680190d1a00f4022836500220c1c96d885f0b7a0a547d084af17bd0116016900903f900f6016900903fa402400b8039001600540068365007a4b6c42f85bd052a43e432a929d156100f601680448073005c8048ab1001a00e4116802d2012005400c868d03fa0c1c00892db0bfa16f421982950c8a4e0c62440398a7e02a412b8b4a805b003400a802d00c220d4307803927a2402400b82131ace439432e86571d823bb404c4039801a018429f93d104a200e400b90091c7e32bc5e48982807300e4006402d801a3dac00ac0150586018200ad009007a0d24026803d005a402400686cf0d0e14fc32f86c7088606bc03485bd002a40a2026c02d001a14fc343865f088606bc40187ad2012005c014800b010217f49a286cf265e0e940268012810300f4022d009069100f60408029001a00f4040802d2012005c29f86870cbe241c15f804508ca03ec0468f4b1325023629f8097045d0206006853f0d0e0184031c65f1ff64edc04692c680c3005c8048ab0807b0034804803d00c2018c040806a811b4edc1288878810300b48048017010213945734081801640240524063801a00f480481af0a7e1a1c32f8443005a0184005801700d2018c2678f4b1561018e40587c3100236ac00b806280d3202c3e188011b56200c3d6801700260e4425f83a500c74d1477e85e320fa304c5d490f1184d018629f86870cbe005c0bb8457019632bc4c9404d872212fa01ec00d005a4024014853f0d0e197c22181af10161f0c40187ad002e002c01e8097156a0134009839103ae3734046404d8a7e01160ab80e4807b005c29f86870cbe110c0d7803d0112264a01ec03d002500b6006802d008a0184026822d0a7e40ac0098f17210a1a1c32f8443035e4024059806304a2063c01e8bcd1c2900f600588011b56200c3d680170079018e006800b0d1a4b6c36840618a7e02a41258b4a809b003401680450a7e3c5c80486cf045a005c5588983042604a479584b525c50116006853f20123c5c81586870cbe110c346804506ee005c5424045801a)))) (q (q (ReplayFast.packedGroup 6 0x3e0400e83211562416c54d403798aa348411a8d4e806b06440e640338d96000a017c4a3000500b63668002805326c4a11402195d213ac4b340038076000c03340178016005c00680130cb20d5c88a8562802f002c00b401d89ca0c9c0df401b80160c7a00ac015002d006625d84648027134c009401789aa004a00ac3b70025002e0c2801280070064001800b0d920054014803300d63d640c2908f01fe4bec0308f85036e1e643df87bd09b6145437e84152465005600c8013002e0054019800300161b24035801302fa1ef404b81cb1e6e12940024017802a00cc001800b0d9201ac03084dd003205f43de851125fa10540db894d1f1a0e9407f8dfc802b00a4005c0210376000c3638231008a0054005801700d6106c00d8013074e007424c923b00c1007602281bb00260e9c01980810149006e001801b211e006200dc01d00c2005c03580150016011400186c70462006c01980811d15006e001801b005a178c010801908aa19fc7de905f21de49848f4816700da0a54017402d80061b1c1188045002e01ac20d802103760054005801d25121f943c587c30faa06c4040401d8006011401081bb074a0e9c009801910621ae487e401b80061b1c1188045002e01ac20d802103760054005852f013228c42f2901116aa40340408013074a1b9400c40178d92000a00ac0152012026200ac045002e000c3638231004206ec2d28015006a00e200ac5e5236208fc3649155021601aa001c015046200ec00180210075005601d802d008a00740098623007e002c00d8021006606ec00a8f8b020100b60168623007e002c01d8021006e06ea00ec01d008a010c044803a808700ec0dd801d008a00b4311803f001600640148033008601843368445008d010e24f86d0803b12ec1e5801d008600ea00ec03b005a02642f5803f0016057c022806500360084019808103760854a018e4d1e5e457420d8417083e06d41418338803701140168623007e002c01081bb002a14bc24c80610cda366c00980430036057c25487eb003a01aa021c045009a188c021849900c200b4254804b00d50136016803f0016011401980210376013424f806b0836221c00b404d806601843368445008e0062025c41b20d1011e297811b0fc21f6c3e5881d0576016c7b940438bc620d400a403f807e08c48048042807f00ec01f85c10006012c0b98f248087026401d802d0c4604c40dd80170bd6188c034803500ee0b0c01c403f851a006201bc0191f1605d2001c0190d8e00b400186cf00d6028c01980371062004c01f831d063205e416192ad007100fe00180371062004c36386cf014600cc172806b037601d4005852f005a08fc626803f007219bc193812f109e0aec0bc939a807f000c01b883100261b1c36780a3006601ac0dd8075001614bc016904d023a05e403c8044806f000c36782e5037601d4005852f0d8e00b41d280a1226e0d641a884db216a489418d831d209a026432b8c4d00724884337890e8043094401082310006006466092f908163a5c8058ec88043006431180210f9200dc01f83a501ea37d2010c0210c461d04021802d10d239d40588099146200e40f780691b3a005a021c7ed0042002c12880ad1e02005a01bc03700261f243d6803f005a475c0308499025a00ca01fc021001621a40589307013100de5e48018805f0c740c28018803736ac3ec80d480071b1c01780030d9e028a001c02f09321b3c01b802f0d8e00a496d809900060b0c18f82b102f2002c296801b27964f5c1578e971fd607bc12289c71d9215142ef8b79074a0ef40098071098634fc3d7859b21d1006e01b802f0052000c161831f065604a44f5803f04d6011c00d8187029a24fc31b81db05ce18d44b28082803700bc36380370052000c09489eb05860ac4195910280071b3c01b802f0d8e00a447f929704ca010c00d8bc901f2000c1e0401ba3d627aa001d2db263a09943458099004e009400d8457077e40fc1138637095e11d4038863505be052c0014043805e1b1c47f8037005206a49eb91cb0cb60c4c2f090bf00964462017c6c7003200dc021802f04de01cc91e4043806e00bc137827300fa0ab41578043037601d400586c7009a004c7678179006601141d380de809b48f41c5801904c60452017c6c7008600dc3678321005e501c01692db0132002c0f7852d010201ac2ab80190f8e2f246d5932d002500be03a8019005e06146ee8049a7c60802017c04303de06ec03a800b002600bc0bc8033008a111c50c402f803200dc017831f009202441fe404980ea0b241004043824200dc367802f00324bec80b83f90c8602f201bc03704ce0c54017819d003100de18a802f006e4bec00c4037803200dc12881bb00ea002c1268315052e08fc367802f0642010c13a808b01221b1c04f804907163d7c32285e31b9e181c951890901321f843ed808700261e1c40e932d011a023c6144049828a0c1c60e8016806f094403a824d005e006401b804384d208040248058806f0064128824d062a0a5c36786c704ea02442cd8075001606ec7af83610c6a030426d8909226e104c1c18070805f00bc01b86c7247900de367802f055a0abc01d80b305860cb430c82a3036e0c8406c81eb006e002c016806b0376027c1a180bf00661d8c08e8f810f5a081402280611b6a48bc00940378586) (ReplayFast.packedGroup 6 0x842004c001000e306c00a8065006600ec001801907420e6c1ca802b0012330c6838c3d1a12044c002834707da30fc6198d45241631ec1e98ebd0df21bfc3bb876f0f2a3db41b487fb08f61efa004c0030076001c03280330002005400c839b00560e8460d801d19a60024002872d18663a747bb8d452416484400d8c64803b000c0008015000a00ec0038065006600641cd802b0742306c0a3872d1866420c7bb8d450012482c74e9211185e006e59083d300d22a9a00cc54b2326090400281470286006401e82b500b9006662b8c5e802b001c03292e5000201c40e6803b183608847f68023004e0b1417d865f25b2006400d4001800e01940198001002a4b94605939502b24e940118025015e50041c683a30d0a275c1108ec6802b4c8c00a801780760032000c03b26460054000800d9c92066a000c0012646005401988f721a64e549d2802b001a5004010815d1b1d00069918015000e019401980030a96005c00e88f725ca302c869939502b24e947848023004a00340578549071a0e8c342804704424f5c0008a5114ba13847c4401d81fe066c00a4017802e007c2f1801d272a0544a008cb2803f00cc00e90d302a232fa00ec0dd1959005e16d806a802b00cc4c48003130a16740e6898d213601ac00f91271a2620cc3fa80730c2e00544bc40098b1e2442001c06b000600cc004892700662c9c0038065007d002603580030012005c00281bd01c606ea004c92b0012017c0198b1d00da06ec2f2806f0072276a00bc06d0011000e0048ae515e2001402f81bd003e2ba40198aed0bd620cc76c8aab0c2e344c0e688f7002e000a004cae7001200cc58688f700e62c540358b110bd6411c689400980122c542728b0080132c540358b0d003a35ec1ba837300aa00cc01b83a1073631740158d73006201046c18b11220a17ac20d881f1b1e0dac3e1931908163ae43b58d571ad2002428940418062030c1ba8373079a0dac3b5876f0ee21da43c886f320b241042128943089a179407181471c2d00de586801d1af600cc0a58d8d000215a40278d8e803b4c741c78d83005635cc1e683dd1589001e017804d027a00b4028800700660074026803b00c240244e7803d14a200dc4b28c49280209ac9714037852a00a41478e2525290076026802f008a00dc00289db139600744e14037805a0144026803b000e018401e9009006600dca00804100720012020c7c1000900de4b28295005224440de80391a224b9401b403d9d6a0ad4867403798be25946ac823521da349a003c02d008201ac00389c3009a00140de85130f7636ac8848074800f00ec01b803d000e2b6201ec03b152500de017807715d22a54003c007006e00f203bc02d000e0104035804d005e00144ea87bd0f323e1407f8c33186a011447b4041805a01ac0178007008200f403ac04513b500f603a8045163a021401e8aba80eb0114552404189ca2ba44e58a95006f082419380370001001e0268051005a3ad48678033073a00ac75a8051005a01040b2802f00760e841cb8e3726423ddc8ca8045015202ac43280e101da00341118e6d000d01460168051201201d201bc29d21ce438c01b4075809a25740e6802f130a25d403582090002011414e8225131a01dc68288f500e90146019804b009a00bc4c4895d130616ac0288cdc80bb073465e805d195901de4c6832712e901d6707829b1ad1013e30b930b009e4a02039ce0f1edd01c617e906b05ed000e6f9800280df06cc001406d8b9e000a034d2270005019e8c6800280cb19f400140618b7e000a02fc5c30005017602e88ee80b72fa42708bdc80b313ac26e89db182616ac60c40578d3e000a028c005277a25d2027c1e70f35013625b80028057000c25b802b0009011e001802304420cdc5df402b8006015c62d802b1a1a0524a128cb909460372015c0030946000c01581412646054425981cd000612cc0a092448057000c02b8c5b00a219f4167804f0282336460684b3095a128c0e692e528023ddc15e81971aaa33b464b80e7005601346bc80590b7e170c0238221068e0004590922d04f60c0c99b81d51a490166026805707450136001805718b630340a08cd9096607340cb8c9700561b2ca008c8f095a0af46768d55072a1b146c48f630476361c4ed804d13ad015e01680571a1a06f40354057828200b498f40518066017c02c8d0d005a016c64b814125ca50046aa805700a1016e0a081cd032e41cc60640598006017c0a08149284a32e4251930c80a3000c0a0805119b2128c09e4051800605040e6802b016e017c08f8c0d032233b4251805080af017c916823521da3492028c141280235540d58c0b00a227944eb82a700fe1bd439182d70466137c8568d86809b0144153807f0dea1c8c40b84ed0465012e34d8002803f19ac3368ae8800f000c362861f003e04ac6c08125000d010e021882c808f000c1cd8560808b1b14001404394ba1384528403980d600e401d80430006166c3628add164e2c642d084a316222bb43cb85e31382419405340438006128c001803900d61b140218aed164e00745504043800619e43628aed164e00fe0de8f8100f62ada01dc4ad000500e600184ad0006128c2d2806b0d8a00e4574803b163a2b643cb89c1156604c452a403b8b56169458640398006128c2d586c50cf2402458a904715ce)) (q (ReplayFast.packedGroup 4 0xe44dd40118012013400380010066014c10e8010802b000400784352571003e0258009009a00040078011800e019417b82f9143a507c057400f8002000c008400b800e0194161905b285a43aa004c04d000e000c000802f00c200247e3800b22fa003c008c58b0745003e0038001005e01840268fc7001645f410d832b00124024001800f1816500478480150022006c024810e803700ac01980931222006462f8d591932364469386730c5209fc11a874e8033058c01c89d6802b4a44014809c801f001c000802f00c201347e3800b22fa086c195803b201200cc007801125220274a11809b24de4b8a007c007000200bc030804d1f8e002c8be80090076000c93f8db3270a0e8a005c007066e1adc10e934b151900260008009000e0cdc35b821d224500260268007000200ec017900900660194161832b0852393c7e39113151a464400486590a8214fc8fa809d02a6506c17f82e100220254002800100c200bc804800300661f04416800f00b2154402d4009800200cc00382c3071e018401d804d0006019453180671b66014c93f80630016010c48840038006013401d803c80070004019804d201201841ce81cd131200ac4c1912718463a9c1204001805e013400380650006152c01d8001002a002471f90e51ffe3ecc32e82c31bc6) (q (ReplayFast.packedGroup 3 0xcc0e690090076018408b895d000a017401c8c5f02923442003c009009a001c032802f20b62454000800b00c2001c0328009009a00bc006932305f61ee41c280330006416c00780110a121f0466f882d26e200e435289da8023500401a891500320b72006c02f009a3f1c026802f001200ec003800100c2003447b94010016003c032905b20120bdc9e182fb00261ee41c090fb246635b477e8fe90052291a006c00700ca49fc00682c705f5003e030802f000e01941c787b905f64e549918016801700240268007000600040198065001e1014005802f0076018405c80110a7e005493b8441015e0344a0d89110f82) (ReplayFast.packedGroup 0 0x2b8045005a013400380030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35178 : (runProg 6 (evenMask 217) (s35178,get4 s35178 0) p35178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h79 h84 h90 h96 h98 h100 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s35178 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5144 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2010 71),Z5825,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2854⟩,⟨⟨(R Z269 u14 14),(R (R Z4297 u26 26) u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1141 7),(R Z5288 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2212 u44 44),Z6965,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u121 Z3056 121)⟩,⟨⟨Z444,(R (R (R Z4752 u26 26) u84 84) u90 90),Z444,Z444⟩,⟨Z1393,(R (R Z5397 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2441,Z7437,Z2441,Z2441⟩,Z3382⟩,⟨⟨Z631,(R (R (R Z4945 u14 14) u26 26) u90 90),Z631,Z631⟩,⟨(R u100 Z1794 100),Z5709,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2651,(R Z7754 u28 28),Z2651,Z2651⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3911 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R Z5172 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2050,Z5856,Z2050,Z2050⟩,Z2877⟩,⟨⟨(R u7 Z305 7),Z4347,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1177,(R (R Z5324 u26 26) u90 90),Z1177,Z1177⟩,⟨(R u108 Z2275 108),Z7022,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u108 Z3117 108)⟩,⟨⟨Z497,(R (R Z4793 u26 26) u90 90),Z497,Z497⟩,⟨Z1553,(R (R Z5413 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u128 Z2490 128),(R Z7522 u28 28),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3439⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5028 u14 14),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5736,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,Z2670,Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4059 u14 14) u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5191 u84 84),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2080,Z6793,Z2080,Z2080⟩,(R u128 Z2922 128)⟩,⟨⟨(R u7 Z340 7),Z4559,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1256 u26 26) u29 29),(R (R Z5365 u26 26) u90 90),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7178 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3257⟩,⟨⟨Z546,Z4874,Z546,Z546⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5472,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u121 Z2547 121),Z7630,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3509⟩,⟨⟨(R Z780 u14 14),(R (R Z5068 u22 22) u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1919 u69 69),Z5775,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u100 Z2704 100),Z3761⟩⟩,⟨⟨⟨Z158,(R (R (R Z4259 u26 26) u29 29) u90 90),Z158,Z158⟩,⟨(R Z1074 u69 69),(R Z5212 u22 22),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2126 121),(R Z6847 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3018⟩,⟨⟨Z387,Z4663,Z387,Z387⟩,⟨Z1369,(R (R Z5381 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2404,Z7286,Z2404,Z2404⟩,Z3335⟩,⟨⟨(R u108 Z581 108),(R (R (R Z4907 u14 14) u29 29) u84 84),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1720,Z5504,Z1720,Z1720⟩,⟨(R (R Z2610 u98 98) u122 122),(R (R Z7733 u28 28) u98 98),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,Z3613⟩,⟨⟨(R u65 Z847 65),(R Z5093 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1973 u98 98) u118 118),Z5799,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,(R (R Z2770 u118 118) u125 125),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3862,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R Z5153 u84 84),Z926,Z926⟩,⟨(R u71 Z2018 71),Z5831,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2858⟩,⟨⟨Z286,(R (R Z4302 u26 26) u90 90),Z286,Z286⟩,⟨(R u7 Z1148 7),(R Z5303 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2220 108),Z6976,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u121 Z3060 121)⟩,⟨⟨Z473,(R Z4762 u84 84),Z473,Z473⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5401 u26 26) u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R Z2452 u79 79),(R Z7446 u28 28),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3390⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R Z4949 u14 14) u26 26) u90 90),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1805,Z5714,Z1805,Z1805⟩,⟨Z2657,(R Z7761 u28 28),Z2657,Z2657⟩,Z3675⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3987 u26 26) u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z971,(R Z5177 u84 84),Z971,Z971⟩,⟨(R u100 Z2057 100),Z5865,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z2888⟩,⟨⟨(R u71 Z321 71),(R Z4379 u29 29),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u32 Z1200 32),(R (R (R Z5330 u26 26) u29 29) u90 90),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z7043 u28 28),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z514,(R (R Z4797 u26 26) u90 90),Z514,Z514⟩,⟨(R Z1579 u29 29),(R (R Z5417 u26 26) u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u128 Z2500 128),(R Z7568 u28 28),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3446⟩,⟨⟨(R u7 Z714 7),(R Z5037 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1893,Z5742,Z1893,Z1893⟩,Z2677,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,(R (R (R Z5197 u22 22) u26 26) u90 90),Z1051,Z1051⟩,⟨(R u57 Z2091 57),Z6807,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z344 7),Z4587,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),(R (R Z5369 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2332,(R Z7217 u28 28),Z2332,Z2332⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨Z557,Z4880,Z557,Z557⟩,⟨(R u1 Z1666 1),Z5480,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2556,(R Z7650 u28 28),Z2556,Z2556⟩,Z3524⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R (R (R Z5078 u26 26) u84 84) u90 90),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R Z1923 u69 69),Z5780,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2735,Z3776⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4274 u26 26) u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1108,(R (R Z5233 u22 22) u29 29),Z1108,Z1108⟩,⟨Z2145,Z6920,Z2145,Z2145⟩,(R u57 Z3022 57)⟩,⟨⟨(R u1 Z404 1),Z4711,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1375,(R (R Z5385 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2412,Z7348,Z2412,Z2412⟩,Z3351⟩,⟨⟨(R u108 Z585 108),(R (R Z4916 u14 14) u84 84),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1734 u36 36),(R Z5534 u29 29),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2619,(R Z7738 u28 28),Z2619,Z2619⟩,Z3620⟩,⟨⟨(R u65 Z854 65),(R Z5097 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1977,Z5806,Z1977,Z1977⟩,Z2829,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,(R Z5160 u84 84),Z940,Z940⟩,⟨(R u71 Z2023 71),Z5838,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2865⟩,⟨⟨Z290,(R (R Z4307 u26 26) u90 90),Z290,Z290⟩,⟨(R u71 Z1163 71),(R (R Z5316 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2225 108),(R Z6992 u28 28),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z484,(R (R (R Z4768 u22 22) u26 26) u90 90),Z484,Z484⟩,⟨Z1484,(R (R Z5405 u26 26) u90 90),Z1484,Z1484⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7451 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3417⟩,⟨⟨Z679,(R Z4964 u14 14),Z679,Z679⟩,⟨(R u100 Z1850 100),Z5719,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2661,(R Z7768 u28 28),Z2661,Z2661⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4018,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z977,(R Z5181 u84 84),Z977,Z977⟩,⟨(R u100 Z2067 100),Z6725,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u71 Z332 71),(R Z4407 u29 29),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5334 u26 26) u29 29) u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u108 Z2284 108),(R Z7097 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,(R u128 Z3243 128)⟩,⟨⟨Z523,Z4856,Z523,Z523⟩,⟨Z1597,(R Z5426 u29 29),Z1597,Z1597⟩,⟨(R u57 Z2516 57),(R (R Z7589 u28 28) u98 98),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3471⟩,⟨⟨(R u7 Z722 7),(R Z5042 u14 14),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1900,Z5749,Z1900,Z1900⟩,(R Z2689 u36 36),Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4190 u22 22) u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,(R (R (R Z5201 u22 22) u26 26) u90 90),Z1058,Z1058⟩,⟨(R u57 Z2102 57),(R Z6829 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z364 71),Z4619,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1353,(R (R Z5373 u26 26) u90 90),Z1353,Z1353⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7248 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R u128 (R Z3315 u96 96) 128)⟩,⟨⟨Z573,Z4888,Z573,Z573⟩,⟨(R u65 Z1698 65),Z5486,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,(R (R Z7689 u28 28) u98 98),Z2576,Z2576⟩,Z3547⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R Z5082 u26 26) u84 84) u90 90),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1931,Z5787,Z1931,Z1931⟩,(R (R Z2744 u54 54) u61 61),Z3784⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4282 u26 26) u90 90),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5268 u22 22),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6925,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z4734 u14 14) u22 22),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,(R (R Z5389 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2423,Z7383,Z2423,Z2423⟩,Z3357⟩,⟨⟨(R u108 Z590 108),(R (R Z4930 u14 14) u22 22),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1765,(R Z5553 u29 29),Z1765,Z1765⟩,⟨Z2634,(R (R Z7743 u28 28) u98 98),Z2634,Z2634⟩,Z3641⟩,⟨⟨Z868,(R (R Z5105 u29 29) u84 84),Z868,Z868⟩,⟨(R u7 Z1987 7),Z5815,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2833,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z956,(R Z5166 u84 84),Z956,Z956⟩,⟨Z2038,Z5851,Z2038,Z2038⟩,Z2873⟩,⟨⟨(R Z294 u69 69),Z4327,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1171 71),(R (R Z5320 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6999 u28 28),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R u108 Z3107 108)⟩,⟨⟨(R Z490 u90 90),(R (R Z4789 u26 26) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5409 u26 26) u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u128 (R u108 Z2486 108) 128),Z7499,(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,Z3425⟩,⟨⟨(R Z699 u94 94),(R Z5009 u14 14),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1854 100),Z5723,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2665,Z7841,Z2665,Z2665⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4046,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z986,(R Z5185 u84 84),Z986,Z986⟩,⟨Z2071,Z6761,Z2071,Z2071⟩,(R u128 Z2912 128)⟩,⟨⟨(R u7 Z336 7),Z4539,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R (R Z5338 u26 26) u29 29) u90 90),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u108 Z2291 108),(R Z7132 u28 28),(R u108 Z2291 108),(R u108 Z2291 108)⟩,(R u128 Z3247 128)⟩,⟨⟨(R Z541 u79 79),Z4869,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5459,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u121 Z2538 121),(R Z7594 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3500⟩,⟨⟨(R u32 Z764 32),(R (R (R (R Z5057 u22 22) u26 26) u84 84) u90 90),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1908,Z5756,Z1908,Z1908⟩,Z2694,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4239 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1067,(R (R (R Z5205 u22 22) u26 26) u90 90),Z1067,Z1067⟩,⟨(R u121 Z2119 121),(R Z6841 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z368 71),Z4639,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),(R (R Z5377 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2347 u125 125),(R Z7252 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3323⟩,⟨⟨Z577,Z4901,Z577,Z577⟩,⟨(R u65 Z1704 65),Z5494,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7695 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3575⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5793,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2764,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4290 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5280 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,Z6931,Z2204,Z2204⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z430 65),(R Z4746 u14 14),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,(R (R Z5393 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2428,(R Z7413 u28 28),Z2428,Z2428⟩,Z3375⟩,⟨⟨Z599,(R (R (R Z4941 u14 14) u26 26) u90 90),Z599,Z599⟩,⟨(R Z1788 u36 36),(R Z5574 u29 29),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2644,(R Z7749 u28 28),Z2644,Z2644⟩,Z3647⟩,⟨⟨Z909,(R (R Z5112 u29 29) u84 84),Z909,Z909⟩,⟨(R u7 Z1995 7),Z5820,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2843,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z915 u90 90),(R Z5146 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2012 71),Z5827,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2855⟩,⟨⟨(R Z270 u22 22),(R (R Z4298 u26 26) u90 90),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u7 Z1143 7),(R Z5289 u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2213 u44 44),Z6968,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u121 Z3057 121)⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4757 u84 84),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1430,(R (R Z5398 u26 26) u90 90),Z1430,Z1430⟩,⟨(R Z2449 u79 79),Z7442,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3384⟩,⟨⟨Z632,(R (R (R Z4946 u14 14) u26 26) u90 90),Z632,Z632⟩,⟨(R u100 Z1796 100),Z5711,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2652,(R Z7756 u28 28),Z2652,Z2652⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3974 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R Z5173 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2052 u36 36),Z5857,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2878⟩,⟨⟨(R u7 Z314 7),Z4355,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R (R Z5325 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u108 (R u100 Z2276 100) 108),Z7024,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3211⟩,⟨⟨Z500,(R (R Z4794 u26 26) u90 90),Z500,Z500⟩,⟨(R u32 Z1558 32),(R (R Z5414 u26 26) u90 90),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u128 (R u108 Z2497 108) 128),(R (R Z7523 u28 28) u98 98),(R u128 (R u108 Z2497 108) 128),(R u128 (R u108 Z2497 108) 128)⟩,Z3441⟩,⟨⟨(R u7 Z707 7),(R Z5029 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 (R Z1867 u98 98) 100),Z5738,(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,Z2671,Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4083 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1046 u22 22),(R Z5192 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2083,Z6795,Z2083,Z2083⟩,(R u128 Z2924 128)⟩,⟨⟨(R u7 Z341 7),Z4567,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1274 121),(R (R Z5366 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7192 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R Z3263 u125 125)⟩,⟨⟨Z547,Z4875,Z547,Z547⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5475,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R u121 Z2548 121),Z7631,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3512⟩,⟨⟨Z795,(R (R (R Z5073 u26 26) u84 84) u90 90),Z795,Z795⟩,⟨(R Z1920 u69 69),Z5776,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u100 Z2706 100),Z3762⟩⟩,⟨⟨⟨Z162,(R (R Z4269 u26 26) u90 90),Z162,Z162⟩,⟨(R Z1075 u69 69),(R Z5218 u22 22),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u121 Z2128 121),Z6901,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u1 Z389 1),Z4671,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R (R Z5382 u26 26) u90 90),Z1372,Z1372⟩,⟨Z2405,(R Z7322 u28 28),Z2405,Z2405⟩,Z3337⟩,⟨⟨(R u108 Z582 108),(R (R Z4912 u14 14) u84 84),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1729,Z5506,Z1729,Z1729⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z7734 u28 28),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3615⟩,⟨⟨(R u65 Z849 65),(R Z5094 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5800,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2825,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z932,(R Z5156 u84 84),Z932,Z932⟩,⟨(R u71 Z2019 71),Z5835,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2862⟩,⟨⟨Z287,(R (R Z4303 u26 26) u90 90),Z287,Z287⟩,⟨(R u7 Z1149 7),(R Z5307 u22 22),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2221 108),Z6979,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3069⟩,⟨⟨Z477,(R Z4763 u84 84),Z477,Z477⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5402 u26 26) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2453 u79 79),(R Z7447 u28 28),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3412⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z4950 u14 14) u26 26) u90 90),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1808,Z5715,Z1808,Z1808⟩,⟨Z2658,(R Z7762 u28 28),Z2658,Z2658⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3990,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,(R Z5178 u84 84),Z973,Z973⟩,⟨Z2058,Z5866,Z2058,Z2058⟩,Z2897⟩,⟨⟨(R u71 Z322 71),(R Z4383 u29 29),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1205 u22 22),(R (R (R Z5331 u26 26) u29 29) u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u108 Z2281 108),Z7050,(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z515,(R (R Z4798 u26 26) u90 90),Z515,Z515⟩,⟨Z1590,(R Z5420 u29 29),Z1590,Z1590⟩,⟨Z2507,(R Z7578 u28 28),Z2507,Z2507⟩,Z3447⟩,⟨⟨(R u7 Z716 7),(R Z5039 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1894,Z5744,Z1894,Z1894⟩,Z2679,Z3733⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4131 u84 84),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1053,(R (R (R Z5198 u22 22) u26 26) u90 90),Z1053,Z1053⟩,⟨(R u57 Z2093 57),(R Z6808 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z361 71),Z4595,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),(R (R Z5370 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,(R Z7228 u28 28),Z2334,Z2334⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4881,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u1 Z1668 1),Z5482,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2560,Z7675,Z2560,Z2560⟩,Z3525⟩,⟨⟨(R Z806 u79 79),(R (R (R Z5079 u26 26) u84 84) u90 90),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1924,Z5782,Z1924,Z1924⟩,(R (R Z2740 u54 54) u61 61),Z3778⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4275 u26 26) u90 90),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1114,(R (R Z5234 u22 22) u29 29),Z1114,Z1114⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6922 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z415 65),Z4719,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,(R (R Z5386 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2413,(R (R Z7354 u28 28) u98 98),Z2413,Z2413⟩,Z3352⟩,⟨⟨Z586,(R (R Z4919 u14 14) u84 84),Z586,Z586⟩,⟨(R Z1735 u36 36),(R Z5541 u29 29),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2620,(R Z7739 u28 28),Z2620,Z2620⟩,Z3632⟩,⟨⟨(R u65 Z856 65),(R Z5100 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1981 7),Z5809,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2830,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,(R Z5161 u84 84),Z942,Z942⟩,⟨Z2024,Z5842,Z2024,Z2024⟩,Z2866⟩,⟨⟨Z291,(R (R Z4310 u26 26) u90 90),Z291,Z291⟩,⟨(R u71 Z1165 71),(R (R Z5317 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2228,(R (R Z6993 u28 28) u98 98),Z2228,Z2228⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R Z487 u90 90),(R (R Z4784 u26 26) u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1485,(R (R Z5406 u26 26) u90 90),Z1485,Z1485⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7452 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3418⟩,⟨⟨Z680,(R (R Z4973 u14 14) u29 29),Z680,Z680⟩,⟨(R u100 Z1851 100),Z5720,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2662,Z7830,Z2662,Z2662⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4022,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R Z5182 u84 84),Z980,Z980⟩,⟨(R u100 Z2068 100),(R Z6738 u28 28),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z4411 u29 29),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R (R Z5335 u26 26) u29 29) u90 90),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z7118 u28 28),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,(R u128 Z3244 128)⟩,⟨⟨Z529,Z4857,Z529,Z529⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5429 u29 29),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u57 Z2518 57),(R Z7590 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3472⟩,⟨⟨(R u7 Z723 7),(R Z5046 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1902,Z5750,Z1902,Z1902⟩,(R Z2691 u36 36),Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4191 u22 22) u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1060,(R (R (R Z5202 u22 22) u26 26) u90 90),Z1060,Z1060⟩,⟨(R u121 Z2112 121),Z6837,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z365 71),Z4623,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1358,(R (R Z5374 u26 26) u90 90),Z1358,Z1358⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7249 u28 28) u98 98),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3317⟩,⟨⟨Z574,Z4889,Z574,Z574⟩,⟨(R u65 Z1700 65),Z5488,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7690 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3560⟩,⟨⟨Z811,(R (R (R Z5083 u26 26) u84 84) u90 90),Z811,Z811⟩,⟨Z1937,Z5788,Z1937,Z1937⟩,(R Z2745 u61 61),Z3786⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4283 u26 26) u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5274 u22 22),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u108 Z2166 108),Z6926,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4735 u14 14) u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,(R (R Z5390 u26 26) u90 90),Z1384,Z1384⟩,⟨Z2425,Z7390,Z2425,Z2425⟩,Z3359⟩,⟨⟨(R u108 Z591 108),(R (R Z4935 u14 14) u22 22),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1779,(R Z5563 u29 29),Z1779,Z1779⟩,⟨Z2635,(R (R Z7745 u28 28) u98 98),Z2635,Z2635⟩,Z3642⟩,⟨⟨(R Z887 u22 22),(R (R Z5106 u29 29) u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u7 Z1990 7),Z5816,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2834,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R Z5167 u84 84),Z958,Z958⟩,⟨Z2044,Z5852,Z2044,Z2044⟩,Z2874⟩,⟨⟨(R Z295 u69 69),Z4334,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1172 71),(R (R Z5321 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2271 108),Z7003,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u128 (R u108 Z3114 108) 128)⟩,⟨⟨(R Z491 u90 90),(R (R Z4790 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5410 u26 26) u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 Z2487 108),(R Z7512 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3427⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5011 u14 14),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5730,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2666,Z7852,Z2666,Z2666⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4049 u14 14) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,(R Z5186 u84 84),Z989,Z989⟩,⟨Z2072,Z6779,Z2072,Z2072⟩,(R u128 Z2913 128)⟩,⟨⟨(R u7 Z337 7),Z4543,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R (R (R Z5339 u26 26) u29 29) u90 90),Z1235,Z1235⟩,⟨Z2295,(R Z7134 u28 28),Z2295,Z2295⟩,Z3254⟩,⟨⟨Z543,Z4870,Z543,Z543⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5462,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u121 Z2541 121),(R Z7595 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3501⟩,⟨⟨(R u32 Z768 32),(R (R (R Z5059 u22 22) u29 29) u84 84),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1909,Z5757,Z1909,Z1909⟩,(R u100 Z2695 100),Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4254 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1070 u69 69),(R (R (R Z5206 u22 22) u26 26) u90 90),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 Z2121 121),(R Z6843 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z369 71),Z4647,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1365 u28 28),(R (R Z5378 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,(R Z7254 u28 28),Z2401,Z2401⟩,Z3325⟩,⟨⟨Z578,(R (R (R Z4904 u14 14) u22 22) u84 84),Z578,Z578⟩,⟨(R Z1706 u98 98),Z5496,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2590,(R Z7696 u28 28),Z2590,Z2590⟩,Z3579⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,Z5794,Z1954,Z1954⟩,(R (R Z2766 u118 118) u125 125),Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4291 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5282 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,(R Z6936 u28 28),Z2207,Z2207⟩,(R u121 Z3047 121)⟩,⟨⟨(R u65 Z431 65),(R Z4748 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,(R (R Z5394 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2429,Z7418,Z2429,Z2429⟩,Z3376⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z4942 u14 14) u26 26) u90 90),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1790 u36 36),(R Z5576 u29 29),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2645,(R Z7751 u28 28),Z2645,Z2645⟩,Z3651⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5114 u29 29) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z5821,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2848,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5147 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),Z5829,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2856⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z4299 u26 26) u90 90),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u7 Z1145 7),(R Z5292 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2216 108),(R Z6972 u28 28),(R u108 Z2216 108),(R u108 Z2216 108)⟩,(R u121 Z3058 121)⟩,⟨⟨Z467,(R Z4760 u84 84),Z467,Z467⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5399 u26 26) u90 90),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R Z2450 u79 79),(R Z7444 u28 28),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3385⟩,⟨⟨Z635,(R (R (R Z4947 u14 14) u26 26) u90 90),Z635,Z635⟩,⟨(R u100 Z1797 100),Z5712,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2655,(R Z7757 u28 28),Z2655,Z2655⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3985 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u84 84),(R Z5174 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2053 u36 36),Z5860,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2884⟩,⟨⟨(R u7 Z317 7),Z4359,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1189,(R (R Z5326 u26 26) u90 90),Z1189,Z1189⟩,⟨(R u108 (R u100 Z2277 100) 108),Z7026,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3231⟩,⟨⟨Z503,(R (R Z4795 u26 26) u90 90),Z503,Z503⟩,⟨(R u32 Z1559 32),(R (R Z5415 u26 26) u90 90),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u108 Z2498 108),(R Z7526 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3443⟩,⟨⟨(R u7 Z710 7),(R Z5035 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1871,Z5740,Z1871,Z1871⟩,Z2673,Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4099 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1049 u29 29),(R (R (R Z5193 u22 22) u26 26) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u57 Z2086 57),(R Z6796 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2927 u118 118)⟩,⟨⟨(R u7 Z342 7),Z4579,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R (R Z5367 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7199,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨Z548,Z4876,Z548,Z548⟩,⟨Z1659,Z5476,Z1659,Z1659⟩,⟨(R u121 Z2550 121),(R Z7633 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3519⟩,⟨⟨Z797,(R (R (R (R Z5074 u26 26) u29 29) u84 84) u90 90),Z797,Z797⟩,⟨(R Z1921 u69 69),Z5778,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R Z2714 u84 84),Z3763⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4270 u26 26) u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1103,(R (R Z5224 u22 22) u29 29),Z1103,Z1103⟩,⟨Z2131,(R Z6907 u28 28),Z2131,Z2131⟩,(R u57 Z3020 57)⟩,⟨⟨(R u1 Z392 1),Z4679,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R (R Z5383 u26 26) u90 90),Z1373,Z1373⟩,⟨Z2407,Z7338,Z2407,Z2407⟩,Z3339⟩,⟨⟨Z583,(R (R Z4914 u14 14) u84 84),Z583,Z583⟩,⟨Z1731,Z5508,Z1731,Z1731⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z7735 u28 28),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,Z3616⟩,⟨⟨(R u65 Z851 65),(R Z5095 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z5802,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,Z2826,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,(R Z5158 u84 84),Z935,Z935⟩,⟨(R u71 Z2021 71),Z5836,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2863⟩,⟨⟨Z288,(R (R Z4305 u26 26) u90 90),Z288,Z288⟩,⟨(R u71 Z1158 71),(R Z5308 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2222 108),Z6981,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3071⟩,⟨⟨Z479,(R Z4766 u84 84),Z479,Z479⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5403 u26 26) u90 90),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2454,(R Z7448 u28 28),Z2454,Z2454⟩,Z3413⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R (R Z4951 u14 14) u26 26) u90 90),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1817,Z5716,Z1817,Z1817⟩,⟨Z2659,(R Z7766 u28 28),Z2659,Z2659⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3994 u29 29),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z974,(R Z5179 u84 84),Z974,Z974⟩,⟨Z2059,Z5868,Z2059,Z2059⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u71 Z328 71),(R Z4391 u29 29),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1212,(R (R (R Z5332 u26 26) u29 29) u90 90),Z1212,Z1212⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z7072 u28 28),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z519,Z4853,Z519,Z519⟩,⟨Z1592,(R Z5421 u29 29),Z1592,Z1592⟩,⟨(R u57 Z2509 57),Z7586,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3449⟩,⟨⟨(R u7 Z719 7),(R Z5040 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1898,Z5745,Z1898,Z1898⟩,Z2681,Z3735⟩⟩,⟨⟨⟨Z88,(R Z4145 u84 84),Z88,Z88⟩,⟨Z1054,(R (R (R Z5199 u22 22) u26 26) u90 90),Z1054,Z1054⟩,⟨(R u57 Z2095 57),Z6815,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z362 71),Z4607,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1282 u90 90),(R (R Z5371 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2336,(R Z7238 u28 28),Z2336,Z2336⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4882,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u1 Z1669 1),Z5483,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2563,Z7685,Z2563,Z2563⟩,Z3545⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R (R (R Z5080 u26 26) u84 84) u90 90),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1925,Z5783,Z1925,Z1925⟩,(R (R Z2741 u54 54) u61 61),Z3780⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4278 u26 26) u90 90),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1123 u94 94),(R Z5260 u22 22),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6923,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z418 65),Z4727,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,(R (R Z5387 u26 26) u90 90),Z1378,Z1378⟩,⟨Z2415,(R Z7357 u28 28),Z2415,Z2415⟩,Z3353⟩,⟨⟨(R u108 Z587 108),(R (R Z4920 u14 14) u84 84),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1736 u36 36),(R Z5543 u29 29),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2623,(R Z7740 u28 28),Z2623,Z2623⟩,Z3633⟩,⟨⟨Z859,(R Z5101 u84 84),Z859,Z859⟩,⟨(R u7 Z1984 7),Z5810,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2831,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R Z5163 u84 84),Z943,Z943⟩,⟨Z2030,Z5845,Z2030,Z2030⟩,Z2868⟩,⟨⟨Z292,(R (R Z4311 u26 26) u90 90),Z292,Z292⟩,⟨(R u71 Z1167 71),(R (R Z5318 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2241,(R Z6995 u28 28),Z2241,Z2241⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z488,(R (R (R Z4785 u26 26) u29 29) u90 90),Z488,Z488⟩,⟨Z1487,(R (R Z5407 u26 26) u90 90),Z1487,Z1487⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7490,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3422⟩,⟨⟨Z683,(R (R Z4977 u14 14) u29 29),Z683,Z683⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5721,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2663,Z7831,Z2663,Z2663⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4030,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,(R Z5183 u84 84),Z982,Z982⟩,⟨(R u100 Z2069 100),Z6745,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u128 Z2909 128)⟩,⟨⟨Z334,Z4523,Z334,Z334⟩,⟨(R Z1231 u84 84),(R (R (R Z5336 u26 26) u29 29) u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z7126,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,(R u128 Z3245 128)⟩,⟨⟨Z535,Z4865,Z535,Z535⟩,⟨(R (R Z1602 u79 79) u96 96),Z5454,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u57 Z2522 57),(R Z7591 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3495⟩,⟨⟨(R u7 Z725 7),(R Z5049 u14 14),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1903,Z5751,Z1903,Z1903⟩,(R Z2692 u36 36),Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4195 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1062,(R (R (R Z5203 u22 22) u26 26) u90 90),Z1062,Z1062⟩,⟨(R u121 Z2115 121),(R Z6839 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z366 71),Z4627,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1362 u28 28),(R (R Z5375 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7250 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3319⟩,⟨⟨Z575,Z4899,Z575,Z575⟩,⟨(R u65 Z1701 65),Z5489,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7692 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3572⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5790,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2757,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4285 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5276 u22 22),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z6927,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z427 65),(R Z4742 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1386,(R (R Z5391 u26 26) u90 90),Z1386,Z1386⟩,⟨Z2426,Z7391,Z2426,Z2426⟩,Z3372⟩,⟨⟨(R u108 Z592 108),(R (R (R Z4937 u14 14) u26 26) u90 90),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1782,(R Z5565 u29 29),Z1782,Z1782⟩,⟨Z2640,(R (R Z7746 u28 28) u98 98),Z2640,Z2640⟩,Z3644⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5107 u29 29) u84 84),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u7 Z1992 7),Z5817,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2836,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,(R Z5169 u84 84),Z961,Z961⟩,⟨Z2045,Z5854,Z2045,Z2045⟩,Z2875⟩,⟨⟨(R Z296 u69 69),Z4335,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1174 71),(R (R Z5322 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2272 108),Z7016,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u128 Z3115 128)⟩,⟨⟨(R Z492 u90 90),(R (R Z4791 u26 26) u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5411 u26 26) u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u128 Z2488 128),Z7515,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3430⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5021 u14 14),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5734,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,Z2667,Z3712⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4057 u14 14) u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z992 u28 28),(R Z5187 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u100 Z2073 100),(R Z6783 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2914⟩,⟨⟨(R u7 Z338 7),Z4551,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1250 57),(R (R Z5363 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2310,(R Z7135 u28 28),Z2310,Z2310⟩,Z3255⟩,⟨⟨(R Z544 u79 79),Z4871,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5467,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u121 Z2542 121),(R Z7596 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3505⟩,⟨⟨(R u32 Z777 32),(R (R Z5064 u22 22) u84 84),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1911,Z5758,Z1911,Z1911⟩,(R u100 Z2698 100),Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4255 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1072 u69 69),(R (R (R Z5207 u22 22) u26 26) u90 90),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 Z2123 121),(R Z6845 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z370 71),Z4651,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1366 u28 28),(R (R Z5379 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2402,(R Z7255 u28 28),Z2402,Z2402⟩,Z3328⟩,⟨⟨(R u108 Z579 108),(R (R (R (R Z4905 u14 14) u26 26) u84 84) u90 90),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1717,Z5498,Z1717,Z1717⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),Z7703,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,Z3608⟩,⟨⟨(R u65 Z843 65),(R (R Z5088 u29 29) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z5796,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,(R (R Z2767 u118 118) u125 125),Z3801⟩⟩,⟨⟨⟨Z247,(R (R Z4294 u26 26) u90 90),Z247,Z247⟩,⟨(R u7 Z1137 7),(R Z5284 u22 22),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2209,Z6940,Z2209,Z2209⟩,(R u121 Z3048 121)⟩,⟨⟨Z436,(R Z4749 u14 14),Z436,Z436⟩,⟨Z1391,(R (R Z5395 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2438,(R Z7424 u28 28),Z2438,Z2438⟩,Z3378⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R (R Z4943 u14 14) u26 26) u90 90),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R u100 Z1792 100),(R Z5580 u29 29),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2646,(R Z7752 u28 28),Z2646,Z2646⟩,Z3661⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5139 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),Z5823,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2852,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R Z5152 u84 84),Z917,Z917⟩,⟨(R u71 Z2016 71),Z5830,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2857⟩,⟨⟨Z285,(R (R Z4301 u26 26) u90 90),Z285,Z285⟩,⟨(R u7 Z1146 7),(R Z5302 u22 22),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2219 108),Z6973,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u121 Z3059 121)⟩,⟨⟨Z470,(R Z4761 u84 84),Z470,Z470⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5400 u26 26) u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R Z2451 u79 79),(R (R Z7445 u28 28) u98 98),(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3386⟩,⟨⟨Z644,(R (R (R Z4948 u14 14) u26 26) u90 90),Z644,Z644⟩,⟨(R u100 Z1799 100),Z5713,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2656,(R Z7760 u28 28),Z2656,Z2656⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3986 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,(R Z5176 u84 84),Z969,Z969⟩,⟨(R Z2055 u36 36),Z5861,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2885⟩,⟨⟨(R u71 Z319 71),Z4367,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u32 Z1191 32),(R (R (R Z5329 u26 26) u29 29) u90 90),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u108 Z2278 108),Z7035,(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z509,(R (R Z4796 u26 26) u90 90),Z509,Z509⟩,⟨(R u32 Z1560 32),(R (R Z5416 u26 26) u90 90),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u128 (R u108 Z2499 108) 128),(R Z7529 u28 28),(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,Z3445⟩,⟨⟨(R u7 Z713 7),(R Z5036 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1879,Z5741,Z1879,Z1879⟩,Z2675,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4107 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1050,(R (R (R (R Z5194 u22 22) u26 26) u29 29) u90 90),Z1050,Z1050⟩,⟨(R u57 Z2089 57),Z6804,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z343 7),Z4585,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),(R (R Z5368 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2321 u61 61),(R Z7205 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨Z551,Z4879,Z551,Z551⟩,⟨(R u1 Z1663 1),Z5479,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),(R Z7643 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3521⟩,⟨⟨Z799,(R (R (R Z5077 u26 26) u84 84) u90 90),Z799,Z799⟩,⟨(R Z1922 u69 69),Z5779,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2719,Z3775⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4271 u26 26) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1105,(R (R Z5227 u22 22) u29 29),Z1105,Z1105⟩,⟨Z2136,Z6911,Z2136,Z2136⟩,(R u57 Z3021 57)⟩,⟨⟨(R u1 Z398 1),Z4683,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1374,(R (R Z5384 u26 26) u90 90),Z1374,Z1374⟩,⟨Z2408,(R Z7343 u28 28),Z2408,Z2408⟩,Z3341⟩,⟨⟨Z584,(R (R Z4915 u14 14) u84 84),Z584,Z584⟩,⟨Z1732,(R Z5532 u29 29),Z1732,Z1732⟩,⟨Z2613,(R Z7736 u28 28),Z2613,Z2613⟩,Z3619⟩,⟨⟨(R u65 Z853 65),(R Z5096 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z5803,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,Z2827,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,(R Z5159 u84 84),Z938,Z938⟩,⟨(R u71 Z2022 71),Z5837,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2864⟩,⟨⟨Z289,(R (R Z4306 u26 26) u90 90),Z289,Z289⟩,⟨(R u71 Z1161 71),(R (R (R Z5313 u26 26) u29 29) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2224 108),Z6987,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z481,(R Z4767 u84 84),Z481,Z481⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5404 u26 26) u90 90),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2463,(R Z7450 u28 28),Z2463,Z2463⟩,Z3415⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4960 u14 14),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5718,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2660,(R Z7767 u28 28),Z2660,Z2660⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4014,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z976,(R Z5180 u84 84),Z976,Z976⟩,⟨(R u100 Z2062 100),(R Z6721 u28 28),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u71 Z329 71),(R Z4399 u29 29),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1224,(R (R (R Z5333 u26 26) u29 29) u90 90),Z1224,Z1224⟩,⟨(R u108 (R u100 Z2283 100) 108),Z7079,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,(R u128 Z3242 128)⟩,⟨⟨Z522,Z4854,Z522,Z522⟩,⟨Z1594,(R Z5425 u29 29),Z1594,Z1594⟩,⟨(R u57 Z2512 57),(R Z7588 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3469⟩,⟨⟨(R u7 Z720 7),(R Z5041 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1899,Z5746,Z1899,Z1899⟩,Z2684,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4189 u22 22) u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,(R (R (R Z5200 u22 22) u26 26) u90 90),Z1056,Z1056⟩,⟨(R u57 Z2099 57),Z6816,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z363 71),Z4611,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R (R Z5372 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2339,Z7246,Z2339,Z2339⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4884,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u1 Z1672 1),Z5485,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2570,(R Z7688 u28 28),Z2570,Z2570⟩,Z3546⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R (R Z5081 u26 26) u84 84) u90 90),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1928,Z5785,Z1928,Z1928⟩,(R (R Z2743 u54 54) u61 61),Z3782⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4279 u26 26) u90 90),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5267 u22 22),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6924 u98 98),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z4733 u14 14) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,(R (R Z5388 u26 26) u90 90),Z1379,Z1379⟩,⟨Z2418,(R Z7360 u28 28),Z2418,Z2418⟩,Z3355⟩,⟨⟨(R u108 Z588 108),(R (R (R (R Z4921 u14 14) u22 22) u26 26) u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1738 u36 36),(R Z5548 u29 29),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2632,(R (R Z7742 u28 28) u98 98),Z2632,Z2632⟩,Z3635⟩,⟨⟨Z864,(R (R Z5104 u29 29) u84 84),Z864,Z864⟩,⟨(R u7 Z1986 7),Z5812,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2832,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,(R Z5164 u84 84),Z954,Z954⟩,⟨Z2033,Z5846,Z2033,Z2033⟩,Z2872⟩,⟨⟨Z293,Z4325,Z293,Z293⟩,⟨(R u71 Z1169 71),(R (R Z5319 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2269 108),(R Z6996 u28 28),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u128 (R u108 Z3103 108) 128)⟩,⟨⟨(R Z489 u90 90),(R (R Z4788 u26 26) u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1490,(R (R Z5408 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u108 Z2485 108),(R Z7491 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3424⟩,⟨⟨Z689,(R Z5008 u14 14),Z689,Z689⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5722,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2664,Z7840,Z2664,Z2664⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4034,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z983,(R Z5184 u84 84),Z983,Z983⟩,⟨Z2070,(R Z6754 u28 28),Z2070,Z2070⟩,Z2911⟩,⟨⟨(R u7 Z335 7),Z4527,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z5337 u26 26) u29 29) u90 90),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z7128 u28 28),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R u128 Z3246 128)⟩,⟨⟨(R Z540 u79 79),Z4868,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5456,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u121 Z2535 121),(R Z7592 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3498⟩,⟨⟨Z758,(R Z5050 u14 14),Z758,Z758⟩,⟨Z1905,Z5752,Z1905,Z1905⟩,Z2693,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4215 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1064,(R (R (R Z5204 u22 22) u26 26) u90 90),Z1064,Z1064⟩,⟨(R u121 Z2117 121),(R (R Z6840 u28 28) u98 98),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z367 71),Z4635,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1363 u28 28),(R (R Z5376 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7251 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3321⟩,⟨⟨(R u108 Z576 108),Z4900,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u65 Z1703 65),Z5492,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7694 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3574⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5791,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2761,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4286 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z5277 u22 22),Z1129,Z1129⟩,⟨Z2189,Z6929,Z2189,Z2189⟩,(R u121 Z3045 121)⟩,⟨⟨(R u65 Z428 65),(R Z4745 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,(R (R Z5392 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2427,(R Z7401 u28 28),Z2427,Z2427⟩,Z3373⟩,⟨⟨Z593,(R (R (R (R Z4938 u14 14) u26 26) u29 29) u90 90),Z593,Z593⟩,⟨(R Z1787 u36 36),(R Z5572 u29 29),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2643,(R (R Z7747 u28 28) u98 98),Z2643,Z2643⟩,Z3645⟩,⟨⟨Z897,(R (R Z5109 u29 29) u84 84),Z897,Z897⟩,⟨(R u7 Z1993 7),Z5818,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2838,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R Z5170 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2046,Z5855,Z2046,Z2046⟩,Z2876⟩,⟨⟨(R u7 Z304 7),Z4343,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R (R Z5323 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z7019,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R u128 (R u108 Z3116 108) 128)⟩,⟨⟨Z493,(R (R Z4792 u26 26) u90 90),Z493,Z493⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5412 u26 26) u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2489,Z7520,Z2489,Z2489⟩,Z3437⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5022 u14 14),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u100 Z1863 100),Z5735,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2668,Z3713⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4058 u14 14) u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z5190 u84 84),Z1023,Z1023⟩,⟨(R u100 Z2075 100),Z6790,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u128 Z2921 128)⟩,⟨⟨(R u7 Z339 7),Z4555,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1251 57),(R (R Z5364 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7136 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3256⟩,⟨⟨(R Z545 u79 79),Z4872,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 Z1614 32),Z5468,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 Z2544 121),Z7615,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3506⟩,⟨⟨(R u32 Z778 32),(R (R Z5065 u22 22) u84 84),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1914,Z5759,Z1914,Z1914⟩,(R u100 Z2700 100),Z3760⟩⟩,⟨⟨⟨Z141,(R (R (R Z4258 u26 26) u29 29) u90 90),Z141,Z141⟩,⟨(R Z1073 u69 69),(R Z5211 u22 22),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u121 Z2125 121),(R Z6846 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z386,Z4659,Z386,Z386⟩,⟨Z1368,(R (R Z5380 u26 26) u90 90),Z1368,Z1368⟩,⟨Z2403,(R Z7256 u28 28),Z2403,Z2403⟩,Z3333⟩,⟨⟨Z580,(R (R Z4906 u14 14) u84 84),Z580,Z580⟩,⟨Z1718,Z5502,Z1718,Z1718⟩,⟨(R (R Z2608 u118 118) u122 122),Z7730,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3610⟩,⟨⟨(R u65 Z845 65),(R Z5092 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1972 u98 98) u110 110),Z5797,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,(R (R Z2769 u118 118) u125 125),Z3803⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4295 u26 26) u90 90),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u7 Z1139 7),(R Z5286 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2210 u44 44),(R Z6961 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u121 Z3055 121)⟩,⟨⟨Z440,(R Z4750 u14 14),Z440,Z440⟩,⟨Z1392,(R (R Z5396 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2439,(R Z7434 u28 28),Z2439,Z2439⟩,Z3380⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4944 u14 14) u26 26) u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u100 Z1793 100),(R Z5586 u29 29),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2649,(R Z7753 u28 28),Z2649,Z2649⟩,Z3663⟩,⟨⟨(R Z913 u84 84),(R Z5143 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2007 71),Z5824,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2853,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35178 ok35178)
