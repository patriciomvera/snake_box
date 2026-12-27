import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s34920 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 88858040197222780681601030) (lf 9150611967044938924060) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040845519) (lf 1026943873765376072) (lf 16040845519) (lf 16040845519)) (node (lf 62129856929871) (lf 882786896194338836) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 614411) (lf 900814492534374444) (lf 614411) (lf 614411)) (node (lf 62126769446953) (lf 125359358771240) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002144061571222) (lf 1080987070501879898) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 909815091028377632) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 1026937269984591879) (lf 10537312389) (lf 10537312389)) (node (lf 140750441873584) (lf 1035951071141085228) (lf 140750441873584) (lf 140750441873584)) (node (lf 6376054815) (lf 828743704423596040) (lf 6376054815) (lf 6376054815)) (node (lf 3244303) (lf 7969885249331675054128) (lf 3244303) (lf 3244303))) (node (node (lf 990879889489035404) (lf 1008900885000323100) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8486466157489704943750) (lf 9150639002936354357302) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608643239) (lf 7969876220142187741192) (lf 128108608643239) (lf 128108608643239)) (lf 3342667))) (node (node (node (lf 1597573) (lf 109960223064075) (lf 1597573) (lf 1597573)) (node (lf 1333091880732491784) (lf 1116987273641295912) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14295916691) (lf 1008923978502946900) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317913600174) (lf 738672807629848598) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1187975) (lf 123157517230134) (lf 1187975) (lf 1187975)) (node (lf 1080969475564863632) (lf 7896026213243641315372) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 136904298930391) (lf 1053968771675144294) (lf 136904298930391) (lf 136904298930391)) (node (lf 136904835801273) (lf 101166076264484) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805764245) (lf 123159932780551) (lf 10805764245) (lf 10805764245)) (node (lf 15235375299) (lf 8043645207327418089526) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179297) (lf 675614716265152520) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440925) (lf 999907981276201030) (lf 3440925) (lf 3440925))) (node (node (lf 1297054836638056464) (lf 9150404801462079504412) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 128107668906183) (lf 8634031095177303195712) (lf 128107668906183) (lf 128107668906183)) (node (lf 9076843046387410583718) (lf 1071931485487497224) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178841))) (node (node (node (lf 2483200005) (lf 123155772399644) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865974057410572) (lf 1035933474257109032) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 121510599237829) (lf 1117015867118256212) (lf 121510599237829) (lf 121510599237829)) (node (lf 9445818464107210014896) (lf 7453376400973216923670) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3288473609) (lf 981890277923356683) (lf 3288473609) (lf 3288473609)) (node (lf 1107986675685179542) (lf 8855301941074556616748) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1794139) (lf 675614718748180488) (lf 1794139) (lf 1794139)) (node (lf 17249018097) (lf 909828290939273254) (lf 17249018097) (lf 17249018097))) (node (node (lf 14564139169) (lf 131956428824688) (lf 14564139169) (lf 14564139169)) (node (lf 13490495621) (lf 7896161326730020814902) (lf 13490495621) (lf 13490495621)) (node (lf 15504023779) (lf 7305649318299359805448) (lf 15504023779) (lf 15504023779)) (node (lf 3408169) (lf 127556502814788) (lf 3408169) (lf 3408169))) (node (node (lf 2617548835) (lf 8633977032190565351452) (lf 2617548835) (lf 2617548835)) (node (lf 15772246211) (lf 1026943873228505152) (lf 15772246211) (lf 15772246211)) (node (lf 1117020816129425608) (lf 747674509326467084) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424613))) (node (node (node (lf 581639) (lf 117656804573224) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 1026937269984591912) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 1035951073959657558) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023635) (lf 7305658338692754096160) (lf 2023635) (lf 2023635))) (node (node (lf 1237139) (lf 963880280480464968) (lf 1237139) (lf 1237139)) (node (lf 532527) (lf 8855392013067104190508) (lf 532527) (lf 532527)) (node (lf 6241869853) (lf 5903588682303826657288) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 8191327237512327004198) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 819740897712603164) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 8486484158687564480566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132933) (lf 7305703361494888349704) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440961) (lf 999917870841004112) (lf 3440961) (lf 3440961))) (node (node (lf 125905692565667) (lf 8855401011470265925660) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062970471896088716) (lf 8043735289215570313288) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7584194661) (lf 7305586274501646270484) (lf 7584194661) (lf 7584194661)) (lf 3408241)))) (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 127005875364007) (lf 8855491083462813499420) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396716465226540187664) (lf 1117015866312949832) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7584210991) (lf 1044943975133790228) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887652990688889487364) (lf 123156846141484) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91882494649641645491191824) (lf 136354475212840) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1777753) (lf 8855464095949909688410) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 828753601907441700) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 1053958868151468039) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 8634103141776224976940) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195679) (lf 666607517010395144) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178773) (lf 972874282441506864) (lf 3178773) (lf 3178773))) (node (node (lf 253975) (lf 8855211860285916020764) (lf 253975) (lf 253975)) (node (lf 40136939708425) (lf 8043681241621995257920) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805324288199) (lf 7453376393276635529224) (lf 135805324288199) (lf 135805324288199)) (lf 3260753))) (node (node (node (lf 1335443) (lf 131950455947275) (lf 1335443) (lf 1335443)) (node (lf 15772000419) (lf 981884780365135912) (lf 15772000419) (lf 15772000419)) (node (lf 14698569923) (lf 8855401042256591503444) (lf 14698569923) (lf 14698569923)) (node (lf 62129856716849) (lf 1044926383081701398) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302663) (lf 1035927976698888203) (lf 1302663) (lf 1302663)) (node (lf 12349374612) (lf 8486322023603420708908) (lf 12349374612) (lf 12349374612)) (node (lf 16711885015) (lf 1117021365481701482) (lf 16711885015) (lf 16711885015)) (node (lf 1121531562716496056) (lf 7969885242734605287460) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10805764233) (lf 1026940568519524363) (lf 10805764233) (lf 10805764233)) (node (lf 55530236715075) (lf 8633941017687197483062) (lf 55530236715075) (lf 55530236715075)) (node (lf 9445746397716005191840) (lf 6125039683181291503624) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178785) (lf 118759604551760) (lf 3178785) (lf 3178785))) (node (node (lf 123705863954589) (lf 8043645193033766928412) (lf 123705863954589) (lf 123705863954589)) (node (lf 128106595131529) (lf 1008923977160769600) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835916005) (lf 1044957168468213768) (lf 136904835916005) (lf 136904835916005)) (lf 3391835))) (node (node (node (lf 11074084997) (lf 1053928081825431563) (lf 11074084997) (lf 11074084997)) (node (lf 11879686285) (lf 954873077803057192) (lf 11879686285) (lf 11879686285)) (node (lf 990910679573217428) (lf 9150611997831264501844) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1153054011597586608) (lf 8781541974282720559126) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 5436219409) (lf 1026926277217255488) (lf 5436219409) (lf 5436219409)) (node (lf 16711622839) (lf 8043681230626878980140) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154291458122) (lf 792724801734443046) (lf 1558297154291458122) (lf 1558297154291458122)) (node (lf 17248952513) (lf 127555698212902) (lf 17248952513) (lf 17248952513))) (node (node (lf 972878685320429716) (lf 1035953265466703883) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 15369674949) (lf 8486457137089800208438) (lf 15369674949) (lf 15369674949)) (node (lf 15772475619) (lf 6494001586253917896712) (lf 15772475619) (lf 15772475619)) (node (lf 3391789) (lf 8191264204709729747014) (lf 3391789) (lf 3391789))) (node (node (lf 15235063971) (lf 8043735265026314502172) (lf 15235063971) (lf 15235063971)) (node (lf 1053962173398212802) (lf 1117015865776078912) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 61030211084363) (lf 1044931879968833548) (lf 61030211084363) (lf 61030211084363)) (lf 3359079))) (node (node (node (lf 1630343) (lf 125351036780551) (lf 1630343) (lf 1630343)) (node (lf 1433767) (lf 981902372551442472) (lf 1433767) (lf 1433767)) (node (lf 122610110881991) (lf 8486529212276024311894) (lf 122610110881991) (lf 122610110881991)) (node (lf 958565) (lf 792721500716531744) (lf 958565) (lf 958565))) (node (node (lf 1243008891726479364) (lf 1026930672914726919) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1432179869500162078) (lf 8412679162496524402732) (lf 1432179869500162078) (lf 1432179869500162078)) (node (lf 1810651) (lf 828739306377019400) (lf 1810651) (lf 1810651)) (node (lf 3211529) (lf 891813893100847152) (lf 3211529) (lf 3211529))) (node (node (lf 33537319477261) (lf 963856087935942684) (lf 33537319477261) (lf 33537319477261)) (node (lf 118210990497987) (lf 1026943872557416502) (lf 118210990497987) (lf 118210990497987)) (node (lf 1062977070778040484) (lf 1044931879700398088) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3195205) (lf 1071984269159415896) (lf 3195205) (lf 3195205))) (node (node (lf 125905692565637) (lf 8486484144393913319452) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 8855392028460266979400) (lf 6376005711) (lf 6376005711)) (node (lf 15906726117) (lf 738671708118220820) (lf 15906726117) (lf 15906726117)) (lf 3359091)))) (node (node (node (node (lf 286731) (lf 3383707) (lf 286731) (lf 286731)) (node (lf 1035927981531652230) (lf 864785690750451752) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5839167571) (lf 9150611991234194735176) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090831) (lf 127553281589268) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10537246853) (lf 1053936877918584843) (lf 10537246853) (lf 10537246853)) (node (lf 132504104607917) (lf 1117018059967332392) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426865737) (lf 9150621008329054142554) (lf 66526426865737) (lf 66526426865737)) (node (lf 1693419988264583256) (lf 1044926384021225508) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256777044239291965446) (lf 123159664713814) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 13356277955) (lf 8855473077860397006892) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926708973774) (lf 8781316786604770230280) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162391) (lf 1071984266475061296) (lf 3162391) (lf 3162391))) (node (node (lf 10805829783) (lf 7822239228152575868956) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852101) (lf 8633977051981774651456) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143526567) (lf 1044943974328483848) (lf 131407143526567) (lf 131407143526567)) (lf 3424597))) (node (node (node (lf 1089541) (lf 819740903148535836) (lf 1089541) (lf 1089541)) (node (lf 1925283) (lf 1080963973643681832) (lf 1925283) (lf 1925283)) (node (lf 51133264076869) (lf 8486484175180238897236) (lf 51133264076869) (lf 51133264076869)) (node (lf 1657386792661942320) (lf 8781442895090918227990) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1695903) (lf 1116992771199516683) (lf 1695903) (lf 1695903)) (node (lf 30239992635415) (lf 7379562415175108132908) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762026697) (lf 9150621013826612281444) (lf 136903762026697) (lf 136903762026697)) (node (lf 761917) (lf 828759099599880230) (lf 761917) (lf 761917))) (node (node (lf 14564139159) (lf 1117012562409111563) (lf 14564139159) (lf 14564139159)) (node (lf 13490495683) (lf 7896107283534492270646) (lf 13490495683) (lf 13490495683)) (node (lf 1859683) (lf 7305631303900850290696) (lf 1859683) (lf 1859683)) (node (lf 3326241) (lf 127557845844056) (lf 3326241) (lf 3326241))) (node (node (lf 12953329821) (lf 8633941003393546321948) (lf 12953329821) (lf 12953329821)) (node (lf 1044953874296242312) (lf 8855401031261475225664) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136904835915977) (lf 7305586270103599759372) (lf 136904835915977) (lf 136904835915977)) (lf 3539291))) (node (node (node (lf 13221601413) (lf 100064618266664) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 1026930672914726952) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761367) (lf 8855491114249139077204) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 127553415806998) (lf 974947) (lf 974947))) (node (node (lf 10805715081) (lf 1053947874981527616) (lf 10805715081) (lf 10805715081)) (node (lf 1581241) (lf 8633977040986658373676) (lf 1581241) (lf 1581241)) (node (lf 14832853195) (lf 891809491094913072) (lf 14832853195) (lf 14832853195)) (node (lf 3195139) (lf 7453376409769309945894) (lf 3195139) (lf 3195139))) (node (node (lf 10671595667) (lf 1053968763756265483) (lf 10671595667) (lf 10671595667)) (node (lf 8412670170696942895236) (lf 8043744286519220420662) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772442787) (lf 7453232278088559411208) (lf 15772442787) (lf 15772442787)) (node (lf 3522861) (lf 127556637032518) (lf 3522861) (lf 3522861))) (node (node (lf 1351717) (lf 8634031075386093895708) (lf 1351717) (lf 1351717)) (node (lf 14832722061) (lf 9150611986836148224064) (lf 14832722061) (lf 14832722061)) (node (lf 1630362445917470794) (lf 999900281742016524) (lf 1630362445917470794) (lf 1630362445917470794)) (lf 3359083))) (node (node (node (lf 9740061023700435124228) (lf 126450682626059) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941189365801) (lf 1080981565829988392) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976631495) (lf 8634112172065223917654) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147495) (lf 101165807829024) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295408787) (lf 1053952271081603083) (lf 14295408787) (lf 14295408787)) (node (lf 4362477601) (lf 9150548925446248644652) (lf 4362477601) (lf 4362477601)) (node (lf 1810645) (lf 7969624018563054534664) (lf 1810645) (lf 1810645)) (node (lf 3326217) (lf 999900284157935664) (lf 3326217) (lf 3326217))) (node (node (lf 10478164998020038557708) (lf 1035913683047612444) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 127008023060679) (lf 1117015865104990262) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 909828288926007304) (lf 1892455) (lf 1892455)) (lf 3211591)) (node (node (lf 30239321546787) (lf 1026943870812586012) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449731147) (lf 8486466154184659615816) (lf 7449731147) (lf 7449731147)) (node (lf 1974509) (lf 1044926382947483668) (lf 1974509) (lf 1974509)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85770966892555) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 981879282806915112) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839151123) (lf 8855491107652069310536) (lf 5839151123) (lf 5839151123)) (node (lf 131407411994799) (lf 7305631311597431685142) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 385055) (lf 900819990092513334) (lf 385055) (lf 385055)) (node (lf 1080969475564880044) (lf 1117024657037197352) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 119311441764553) (lf 1035953273654001764) (lf 119311441764553) (lf 119311441764553)) (node (lf 136905775456473) (lf 7969786163542802956324) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14429708439) (lf 1053959967663112203) (lf 14429708439) (lf 14429708439)) (node (lf 13624729795) (lf 9150666019036560490540) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926440472734) (lf 6493929528659879837704) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293463) (lf 127556503666756) (lf 3293463) (lf 3293463))) (node (node (lf 14966579351) (lf 8412535038512355262492) (lf 14966579351) (lf 14966579351)) (node (lf 12101460469257547055112) (lf 8043735284817523802176) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 135805189808295) (lf 1044946173351772168) (lf 135805189808295) (lf 135805189808295)) (lf 3359063))) (node (node (node (lf 4630585349) (lf 954848891969896476) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 963875879145439272) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974708232082422267924) (lf 1026943874570682452) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192074417) (lf 999900282413105174) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1140957193) (lf 954868683179196480) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 1008911881190506540) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272265) (lf 8855491124144743727206) (lf 15101272265) (lf 15101272265)) (node (lf 1941725) (lf 1044931881713664038) (lf 1941725) (lf 1941725))) (node (node (lf 12416360585) (lf 126458870685798) (lf 12416360585) (lf 12416360585)) (node (lf 15369543875) (lf 8486403093894271664182) (lf 15369543875) (lf 15369543875)) (node (lf 6778806307) (lf 8191075019440519381000) (lf 6778806307) (lf 6778806307)) (node (lf 3162407) (lf 891820483728162884) (lf 3162407) (lf 3162407))) (node (node (lf 12953329809) (lf 7896107269240841109532) (lf 12953329809) (lf 12953329809)) (node (lf 13893198019) (lf 8486484164185122619456) (lf 13893198019) (lf 13893198019)) (node (lf 136905372803273) (lf 720652911562194956) (lf 136905372803273) (lf 136905372803273)) (lf 3342687))) (node (node (node (lf 1105927) (lf 105557411561483) (lf 1105927) (lf 1105927)) (node (lf 3288719399) (lf 1117002666804314152) (lf 3288719399) (lf 3288719399)) (node (lf 47834326425623) (lf 8412697199984778100822) (lf 47834326425623) (lf 47834326425623)) (node (lf 811059) (lf 1071984264730230806) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 1116998269764829248) (lf 1543675923) (lf 1543675923)) (node (lf 4362575917) (lf 8043735273822407524396) (lf 4362575917) (lf 4362575917)) (node (lf 14698569931) (lf 130854232694894) (lf 14698569931) (lf 14698569931)) (node (lf 3285391) (lf 909818389563260966) (lf 3285391) (lf 3285391))) (node (node (lf 1794205) (lf 1080992560946429963) (lf 1794205) (lf 1794205)) (node (lf 47834058006599) (lf 8855401025763917086774) (lf 47834058006599) (lf 47834058006599)) (node (lf 13134604253569890156580) (lf 1044926382142177288) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244351) (lf 1044957172628963398) (lf 3244351) (lf 3244351))) (node (node (lf 88255274378863047984037892) (lf 1008923974744850460) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129757137682628) (lf 8855491103254022799424) (lf 129757137682628) (lf 129757137682628)) (node (lf 1941613) (lf 7969885229540465754124) (lf 1941613) (lf 1941613)) (lf 3506539))) (node (node (node (lf 9731907717) (lf 136347495235595) (lf 9731907717) (lf 9731907717)) (node (lf 35737416605737) (lf 1035947767908483112) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976533143) (lf 9150666042126304673878) (lf 122609976533143) (lf 122609976533143)) (node (lf 974935) (lf 882793493264105504) (lf 974935) (lf 974935))) (node (node (lf 14295474325) (lf 963886874261880843) (lf 14295474325) (lf 14295474325)) (node (lf 141300197695665) (lf 8634058105779951190060) (lf 141300197695665) (lf 141300197695665)) (node (lf 6376087639) (lf 5534689829625983565832) (lf 6376087639) (lf 6376087639)) (node (lf 3260685) (lf 882802289357127728) (lf 3260685) (lf 3260685))) (node (node (lf 14832345237) (lf 7084324429206577840156) (lf 14832345237) (lf 14832345237)) (node (lf 7896134315035445444742) (lf 9150611981338590085174) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13208400238163494748198) (lf 127555697967112) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342663)) (node (node (lf 56628540153895) (lf 1117015863360159772) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966972619) (lf 1008926176720928840) (lf 14966972619) (lf 14966972619)) (node (lf 1941677) (lf 891813891221798932) (lf 1941677) (lf 1941677)) (lf 3506553))))) (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 8634112140179386712092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843434569) (lf 1035951073020133448) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211047) (lf 7453376399873705295892) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155085) (lf 954857684640038923) (lf 1155085) (lf 1155085)) (node (lf 62125695639569) (lf 126458870415400) (lf 62125695639569) (lf 62125695639569)) (node (lf 9076770979996205891734) (lf 1117015867520909402) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130775) (lf 972865486348484640) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670533) (lf 1026937269984591883) (lf 117108525670533) (lf 117108525670533)) (node (lf 140750441873568) (lf 1053965469650599980) (lf 140750441873568) (lf 140750441873568)) (node (lf 12913148743045081579550) (lf 7231790284410349322248) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260687) (lf 1044943977012838448) (lf 3260687) (lf 3260687))) (node (node (lf 2214846487) (lf 8412490002516081475612) (lf 2214846487) (lf 2214846487)) (node (lf 1646665) (lf 9150666024534118629430) (lf 1646665) (lf 1646665)) (node (lf 135805726957799) (lf 8191237149027105013768) (lf 135805726957799) (lf 135805726957799)) (lf 3178833))) (node (node (node (lf 1204359) (lf 117656804573195) (lf 1204359) (lf 1204359)) (node (lf 1433773) (lf 864791188308672552) (lf 1433773) (lf 1433773)) (node (lf 14698602707) (lf 8412679184486756958292) (lf 14698602707) (lf 14698602707)) (node (lf 1080995317645164718) (lf 828753600967917590) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1302673) (lf 123157516566539) (lf 1302673) (lf 1302673)) (node (lf 12416491669) (lf 8043600165833586163756) (lf 12416491669) (lf 12416491669)) (node (lf 15101272279) (lf 1080990369439416422) (lf 15101272279) (lf 15101272279)) (node (lf 1153058410315186392) (lf 127555698196516) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10134659209) (lf 123159933149274) (lf 10134659209) (lf 10134659209)) (node (lf 8338874188302428700867) (lf 1008911881861595190) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345490593) (lf 7969669054559328321544) (lf 141302345490593) (lf 141302345490593)) (node (lf 3473693) (lf 127556637884486) (lf 3473693) (lf 3473693))) (node (node (lf 1297071879269629968) (lf 7379562406379015110684) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 128106595147913) (lf 8855392024062220468288) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 8191327221019652587528) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277145))) (node (node (node (lf 4630683653) (lf 123155771523083) (lf 4630683653) (lf 4630683653)) (node (lf 11068532865973856010252) (lf 1053947873035026472) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119311307415701) (lf 8486529211176512684116) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367919587504) (lf 891795194960723990) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5435957257) (lf 123158188318784) (lf 5435957257) (lf 5435957257)) (node (lf 135252212498582) (lf 9150449846254446313516) (lf 135252212498582) (lf 135252212498582)) (node (lf 52233044189259) (lf 891787500862357512) (lf 52233044189259) (lf 52233044189259)) (node (lf 17249018081) (lf 101166210482214) (lf 17249018081) (lf 17249018081))) (node (node (lf 14564139145) (lf 131956428636171) (lf 14564139145) (lf 14564139145)) (node (lf 125908377215173) (lf 8043735279319965663286) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772459235) (lf 738665111048454152) (lf 15772459235) (lf 15772459235)) (node (lf 3424553) (lf 1044953873959813188) (lf 3424553) (lf 3424553))) (node (node (lf 6644097059) (lf 8855337961075482624028) (lf 6644097059) (lf 6644097059)) (node (lf 15772377291) (lf 1035951072483262528) (lf 15772377291) (lf 15772377291)) (node (lf 1117024664621465800) (lf 828759097855049740) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3457381))) (node (node (node (lf 1122439) (lf 119852807553035) (lf 1122439) (lf 1122439)) (node (lf 1450159) (lf 1053958868151468072) (lf 1450159) (lf 1450159)) (node (lf 103367511405016791359471638) (lf 1053965472469172310) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1859795) (lf 747685504442744864) (lf 1859795) (lf 1859795))) (node (node (lf 1728659) (lf 123158724673543) (lf 1728659) (lf 1728659)) (node (lf 532511) (lf 9150539918246993887276) (lf 532511) (lf 532511)) (node (lf 6241820701) (lf 6051162634893771505672) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 1044953871946547238) (lf 3482023) (lf 3482023))) (node (node (lf 18143888187405) (lf 864776894657396764) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 8634058111277509328950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132901) (lf 7453277314084833198088) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473729) (lf 127557845057616) (lf 3473729) (lf 3473729))) (node (node (lf 15369281699) (lf 9150548916650155622428) (lf 15369281699) (lf 15369281699)) (node (lf 129757137633420) (lf 1008922878185996360) (lf 129757137633420) (lf 129757137633420)) (node (lf 7584194605) (lf 675621313334919188) (lf 7584194605) (lf 7584194605)) (lf 3441009)))) (node (node (node (node (lf 286727) (lf 3506557) (lf 286727) (lf 286727)) (node (lf 819750800901554310) (lf 9150638988642703196188) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1513271052884099088) (lf 8486529204579442917448) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7449960551) (lf 909808493958610964) (lf 7449960551) (lf 7449960551))) (node (node (lf 9731940485) (lf 123156845395979) (lf 9731940485) (lf 9731940485)) (node (lf 91882494649641645491159056) (lf 1035953265466703912) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48934106603593) (lf 9150612001129799385178) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577650871) (lf 7305658340891777351716) (lf 16577650871) (lf 16577650871))) (node (node (lf 47830836371475) (lf 1053958868151468043) (lf 47830836371475) (lf 47830836371475)) (node (lf 5033730115) (lf 8855464070661142249516) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162959) (lf 7969660047360073564168) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195157) (lf 127555160637488) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 9150359765465805717532) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 1008916280579260480) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805324288167) (lf 891787498379329544) (lf 135805324288167) (lf 135805324288167)) (lf 3342673))) (node (node (node (lf 1597587) (lf 136348502523915) (lf 1597587) (lf 1597587)) (node (lf 1925293) (lf 123157516566568) (lf 1925293) (lf 1925293)) (node (lf 14698569875) (lf 9150548947436481200212) (lf 14698569875) (lf 14698569875)) (node (lf 62129722499121) (lf 7305703369191469744150) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1433735) (lf 1080963975187660854) (lf 1433735) (lf 1433735)) (node (lf 1343636) (lf 8633895976193365557292) (lf 1343636) (lf 1343636)) (node (lf 123709622493385) (lf 1117024664016584816) (lf 123709622493385) (lf 123709622493385)) (node (lf 1153058409375531192) (lf 1044943976207532068) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12416458903) (lf 1035947767908483083) (lf 12416458903) (lf 12416458903)) (node (lf 55531042054213) (lf 8855301946572114755638) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564941984) (lf 6493974564656153624584) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211553) (lf 122058139484240) (lf 3211553) (lf 3211553))) (node (node (lf 12953329823) (lf 1008911880116764700) (lf 12953329823) (lf 12953329823)) (node (lf 1044953874296258756) (lf 8412679173491640680512) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 128108608659657) (lf 1071984263790706696) (lf 128108608659657) (lf 128108608659657)) (lf 3440987))) (node (node (node (lf 13221568645) (lf 1080949679992307723) (lf 13221568645) (lf 13221568645)) (node (lf 11611185293) (lf 963880277192015912) (lf 11611185293) (lf 11611185293)) (node (lf 972894631594852500) (lf 8634112170965712289876) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 974965) (lf 909809593470238742) (lf 974965) (lf 974965))) (node (node (lf 9731940489) (lf 1026926274868150283) (lf 9731940489) (lf 9731940489)) (node (lf 12953526455) (lf 1008916279237083180) (lf 12953526455) (lf 12953526455)) (node (lf 1558296054712647754) (lf 127554489851942) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 17248821441) (lf 1071957877524906022) (lf 17248821441) (lf 17248821441))) (node (node (lf 972878684649324680) (lf 1053967664244621323) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14295801989) (lf 8634031089679745056822) (lf 14295801989) (lf 14295801989)) (node (lf 15504007363) (lf 828753600028393480) (lf 15504007363) (lf 15504007363)) (node (lf 3440941) (lf 1044946177512521798) (lf 3440941) (lf 3440941))) (node (node (lf 1368227) (lf 1008922875233206300) (lf 1368227) (lf 1368227)) (node (lf 14832722117) (lf 8486529200181396406336) (lf 14832722117) (lf 14832722117)) (node (lf 13355938164705535475786) (lf 891813890684928012) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3408231))) (node (node (node (lf 1122313) (lf 125353386082344) (lf 1122313) (lf 1122313)) (node (lf 1958063) (lf 123159664312360) (lf 1958063) (lf 1958063)) (node (lf 135804653084887) (lf 8634103164865969160278) (lf 135804653084887) (lf 135804653084887)) (node (lf 958549) (lf 1044931881311010848) (lf 958549) (lf 958549))) (node (node (lf 10182981046450943836164) (lf 1026930672914726923) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581121) (lf 8486466138791496826924) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 7231754255613330292744) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 909828291610361904) (lf 3227913) (lf 3227913))) (node (node (lf 51129505521677) (lf 981870486713860124) (lf 51129505521677) (lf 51129505521677)) (node (lf 127007083520195) (lf 1035951071812173878) (lf 127007083520195) (lf 127007083520195)) (node (lf 1044961022799544484) (lf 8781442887394336833544) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3227973)) (node (node (lf 15369281669) (lf 8634058096983858167836) (lf 15369281669) (lf 15369281669)) (node (lf 7449747535) (lf 9150539933640156676168) (lf 7449747535) (lf 7449747535)) (node (lf 1941739) (lf 828753600833699860) (lf 1941739) (lf 1941739)) (lf 3391859)))) (node (node (node (node (lf 548875) (lf 3408255) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 900814488306286632) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107603027) (lf 8634112164368642523208) (lf 6107603027) (lf 6107603027)) (node (lf 132507192090799) (lf 1071938082557263892) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11610988677) (lf 1080958476085461003) (lf 11610988677) (lf 11610988677)) (node (lf 132503030833297) (lf 1053968763756265512) (lf 132503030833297) (lf 132503030833297)) (node (lf 1549287205854937160) (lf 8855491117547673960538) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 206716307161204) (lf 828759099465662500) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 84023517546408279781031942) (lf 1026938369496236043) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13624713411) (lf 9150620983040286703660) (lf 13624713411) (lf 13624713411)) (node (lf 8265145767599913156766) (lf 5903633718300100444168) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211543) (lf 891820490707484740) (lf 3211543) (lf 3211543))) (node (node (lf 14966595743) (lf 7896026204447548293148) (lf 14966595743) (lf 14966595743)) (node (lf 44535120437257) (lf 8855337980866691924032) (lf 44535120437257) (lf 44535120437257)) (node (lf 127008828350631) (lf 909801896888844296) (lf 127008828350631) (lf 127008828350631)) (lf 3473749))) (node (node (node (lf 872488965) (lf 819740897712504843) (lf 872488965) (lf 872488965)) (node (lf 128654538801314) (lf 1116992771199516712) (lf 128654538801314) (lf 128654538801314)) (node (lf 48933972254741) (lf 8634058127770183745620) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657386792527724592) (lf 891813891356016662) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1695919) (lf 900825487650652224) (lf 1695919) (lf 1695919)) (node (lf 3691307031) (lf 7822284272944942678060) (lf 3691307031) (lf 3691307031)) (node (lf 14564368585) (lf 8855491123045232099428) (lf 14564368585) (lf 14564368585)) (node (lf 1711431637323710524) (lf 7305703377987562766374) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10805747849) (lf 125359358771207) (lf 10805747849) (lf 10805747849)) (node (lf 117111478853827) (lf 8043681236124437119030) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913040483) (lf 7453205256490795139080) (lf 6913040483) (lf 6913040483)) (node (lf 3178789) (lf 1071975470918910040) (lf 3178789) (lf 3178789))) (node (node (lf 15100813469) (lf 8855301932278463594524) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 9150548936441364922432) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 675616915288408076) (lf 136905372803301) (lf 136905372803301)) (lf 3244383))) (node (node (node (lf 11074183301) (lf 100059182333963) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 1035937872303685672) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775721031) (lf 9150639019429028773972) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 8191327228716233981974) (lf 974931) (lf 974931))) (node (node (lf 11879456905) (lf 1053947873035026443) (lf 11879456905) (lf 11879456905)) (node (lf 16711688377) (lf 8855337969871575646252) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066955) (lf 972874284387729456) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 891803991053746214) (lf 3227907) (lf 3227907))) (node (node (lf 1302685) (lf 1080990361923141643) (lf 1302685) (lf 1302685)) (node (lf 1630279) (lf 1008923976489680950) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 747672310303211528) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 8191327255104513048646) (lf 3178801) (lf 3178801))) (node (node (lf 55528088969251) (lf 8855392004271011168284) (lf 55528088969251) (lf 55528088969251)) (node (lf 15906463885) (lf 8634112159970596012096) (lf 15906463885) (lf 15906463885)) (node (lf 1630363545429098570) (lf 127555697999884) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391851))) (node (node (node (lf 9740205138888510980100) (lf 128649974317067) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416622121) (lf 1117010363385823272) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976631447) (lf 8855473100950141190230) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147479) (lf 999900283084193824) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 1117002667811340360) (lf 10537312403) (lf 10537312403)) (node (lf 35738221944865) (lf 1008926174841880620) (lf 35738221944865) (lf 35738221944865)) (node (lf 14832803997) (lf 8190984947447971807240) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 127555698294832) (lf 3178765) (lf 3178765))) (node (node (lf 10805813397) (lf 1080949679992406044) (lf 10805813397) (lf 10805813397)) (node (lf 118211393151171) (lf 8486529194683838267446) (lf 118211393151171) (lf 118211393151171)) (node (lf 61029808136231) (lf 101164197216264) (lf 61029808136231) (lf 61029808136231)) (lf 3227975)) (node (node (lf 56627600613411) (lf 1035951070067343388) (lf 56627600613411) (lf 56627600613411)) (node (lf 6375989319) (lf 8634040106774604464200) (lf 6375989319) (lf 6375989319)) (node (lf 16175177901) (lf 828759098391920660) (lf 16175177901) (lf 16175177901)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 9060024331) (lf 1106053) (lf 1106053)) (node (lf 1333091880732508196) (lf 123156845396008) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14430150867) (lf 9150639012831959007304) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317913796814) (lf 720658409120333846) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 647199) (lf 954863185621057590) (lf 647199) (lf 647199)) (node (lf 1080961229026328720) (lf 7084369473998944649260) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136903762043093) (lf 1053967672163516516) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905775325369) (lf 8191147092427720228900) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14429905047) (lf 1080981567373705302) (lf 14429905047) (lf 14429905047)) (node (lf 14161600707) (lf 7379562420672666271798) (lf 14161600707) (lf 14161600707)) (node (lf 1004422578034032798) (lf 828744803935240200) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326231) (lf 1071964475802632260) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 8486322014807327686684) (lf 1318945) (lf 1318945)) (node (lf 119310502125765) (lf 1008922877649125440) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870068535266394310) (lf 972852292208951304) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408215))) (node (node (node (lf 1409392645) (lf 954848888546885643) (lf 1409392645) (lf 1409392645)) (node (lf 11068316686594672459788) (lf 981890277923356712) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 102762974726246480931749908) (lf 1035951073825439828) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057856689) (lf 127555698081814) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214731789) (lf 954868679756480523) (lf 2214731789) (lf 2214731789)) (node (lf 101167352037526) (lf 8412580083304722071596) (lf 101167352037526) (lf 101167352037526)) (node (lf 16711950553) (lf 9150639029324633423974) (lf 16711950553) (lf 16711950553)) (node (lf 17181802716) (lf 8781442903887011250214) (lf 17181802716) (lf 17181802716))) (node (node (lf 14563844233) (lf 126458870415371) (lf 14563844233) (lf 14563844233)) (node (lf 125908377182403) (lf 8633977046484216512566) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 1044923083607244808) (lf 7181492323) (lf 7181492323)) (node (lf 3211559) (lf 7969885260326791331908) (lf 3211559) (lf 3211559))) (node (node (lf 15100813457) (lf 8043681221830785957916) (lf 15100813457) (lf 15100813457)) (node (lf 14698537163) (lf 8634058116775067467840) (lf 14698537163) (lf 14698537163)) (node (lf 9150666052579048063176) (lf 738667310071709708) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3514795))) (node (node (node (lf 73735) (lf 109960223064104) (lf 73735) (lf 73735)) (node (lf 401455) (lf 963886874261880872) (lf 401455) (lf 401455)) (node (lf 52232641372183) (lf 8634058128869695373398) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 7305649331493499338784) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 1116998268757737483) (lf 10134659219) (lf 10134659219)) (node (lf 4362575901) (lf 1008922876306948140) (lf 4362575901) (lf 4362575901)) (node (lf 999920078253867210) (lf 127558247948382) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293443) (lf 972868784883367974) (lf 3293443) (lf 3293443))) (node (node (lf 1794207) (lf 1117021358502264843) (lf 1794207) (lf 1794207)) (node (lf 56630151028807) (lf 9150548930943806783542) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076771388835266596) (lf 8781397851398063046664) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277119) (lf 1071984267951456326) (lf 3277119) (lf 3277119))) (node (node (lf 10773348921001831055364) (lf 8412679153700431380508) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120959836651660) (lf 9150639008433912496192) (lf 120959836651660) (lf 120959836651660)) (node (lf 7584194667) (lf 1044943974596919308) (lf 7584194667) (lf 7584194667)) (lf 3539307))) (node (node (node (lf 13490069641) (lf 819749693805658123) (lf 13490069641) (lf 13490069641)) (node (lf 62125695672361) (lf 1053962166686400552) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804653068439) (lf 1026943874973335642) (lf 135804653068439) (lf 135804653068439)) (node (lf 974903) (lf 891800692518862880) (lf 974903) (lf 974903))) (node (node (lf 1220741) (lf 123159530078215) (lf 1220741) (lf 1220741)) (node (lf 141300197695649) (lf 8855419034664868462636) (lf 141300197695649) (lf 141300197695649)) (node (lf 6376087631) (lf 5903624711100845686792) (lf 6376087631) (lf 6376087631)) (node (lf 3326221) (lf 7969876242132420296752) (lf 3326221) (lf 3326221))) (node (node (lf 14832345229) (lf 7379472334386467536924) (lf 14832345229) (lf 14832345229)) (node (lf 8486430125394151096454) (lf 8855473083357955145782) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13208400242012120989734) (lf 1071957875511640072) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3490121)) (node (node (lf 30239724199971) (lf 8486529180390187106332) (lf 30239724199971) (lf 30239724199971)) (node (lf 16040714443) (lf 8412697192288196706376) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 101165002522644) (lf 1957999) (lf 1957999)) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 8855473069064303984668) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62127843385361) (lf 1053965471529648200) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856897071) (lf 891794095449096212) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 80999653353768227677749252) (lf 963864884028997643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91880723694654925561987088) (lf 128657893703720) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076798002144061472918) (lf 8486529214475047567450) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130743) (lf 127554086895648) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295474325) (lf 1035944469373550599) (lf 14295474325) (lf 14295474325)) (node (lf 140750441808032) (lf 1080987067414872108) (lf 140750441808032) (lf 140750441808032)) (node (lf 123710025195735) (lf 7305577260705321746440) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293455) (lf 8781541988576371720240) (lf 3293455) (lf 3293455))) (node (node (lf 270367) (lf 8486276978811053899804) (lf 270367) (lf 270367)) (node (lf 44535120453701) (lf 7822320312737077985344) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777095) (lf 1044942874816839688) (lf 131407277777095) (lf 131407277777095)) (lf 3211601))) (node (node (node (lf 1335431) (lf 15033491467) (lf 1335431) (lf 1335431)) (node (lf 15772016813) (lf 900819985864507432) (lf 15772016813) (lf 15772016813)) (node (lf 14430134467) (lf 8486466160781729382484) (lf 14430134467) (lf 14430134467)) (node (lf 1076488969238724782) (lf 7305658333195195957270) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433745) (lf 1026920777309929483) (lf 1433745) (lf 1433745)) (node (lf 1507492) (lf 1008906383632285740) (lf 1507492) (lf 1507492)) (node (lf 136903762043081) (lf 1117019166458445926) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058410315186360) (lf 882795692287361060) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12416376981) (lf 123159932780555) (lf 12416376981) (lf 12416376981)) (node (lf 1613893) (lf 8412580088802280210486) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942040) (lf 1044917586049024008) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490077) (lf 1071965575314260038) (lf 3490077) (lf 3490077))) (node (node (lf 1297071879269613584) (lf 7822284264148849655836) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 128107668906181) (lf 9150539929242110165056) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870067985174806694) (lf 1044953869933281288) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342681))) (node (node (node (lf 9463472261) (lf 1026906483658555403) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307602444) (lf 1080969471201902632) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510330671253) (lf 8634103163766457532500) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153054011731837104) (lf 7969885235038023893014) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 3288604689) (lf 123158187737099) (lf 3288604689) (lf 3288604689)) (node (lf 12953526455) (lf 7822320301741961707564) (lf 12953526455) (lf 12953526455)) (node (lf 12765570287955625001034) (lf 909801899371872264) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17249018049) (lf 972878685722574886) (lf 17249018049) (lf 17249018049))) (node (node (lf 828750302433935496) (lf 136354475335800) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 117111478853765) (lf 1008922876978036790) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 7969732104954111623176) (lf 15369789635) (lf 15369789635)) (node (lf 3457321) (lf 1071984267817238596) (lf 3457321) (lf 3457321))) (node (node (lf 11208532131) (lf 9150485866255372320796) (lf 11208532131) (lf 11208532131)) (node (lf 129206509461699) (lf 1053965470992777280) (lf 129206509461699) (lf 129206509461699)) (node (lf 1117024664621449416) (lf 7305703363693911605260) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3506533))) (node (node (node (lf 1237127) (lf 15033491496) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 1080980466318344232) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038389123694614) (lf 1080987070233444438) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16510632146) (lf 1044926383752790048) (lf 16510632146) (lf 16510632146))) (node (node (lf 1220629) (lf 123158725189704) (lf 1220629) (lf 1220629)) (node (lf 450607) (lf 8043744281021662281772) (lf 450607) (lf 450607)) (node (lf 15101305051) (lf 6124949611188743929864) (lf 15101305051) (lf 15101305051)) (node (lf 3514795) (lf 8781623047872106397734) (lf 3514795) (lf 3514795))) (node (node (lf 33537319477269) (lf 900805692213231644) (lf 33537319477269) (lf 33537319477269)) (node (lf 98531217821735768159698950) (lf 8855419040162426601526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108474179749) (lf 792708306576998408) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522881) (lf 127558247759952) (lf 3522881) (lf 3522881))) (node (node (lf 11611185285) (lf 1008926173768138780) (lf 11611185285) (lf 11611185285)) (node (lf 5436465227) (lf 8412670170690432434248) (lf 5436465227) (lf 5436465227)) (node (lf 7315693613) (lf 720657309608706068) (lf 7315693613) (lf 7315693613)) (lf 3457393)))) (node (node (node (node (lf 548871) (lf 3539325) (lf 548871) (lf 548871)) (node (lf 1035923583015338118) (lf 9150666010240467468316) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396716465226540187664) (lf 8634103157169387765832) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7449927727) (lf 972858889278717972) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537279629) (lf 1026915279751708683) (lf 10537279629) (lf 10537279629)) (node (lf 132503030849709) (lf 1053967664244621352) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882133) (lf 8634112174264247173210) (lf 66526426882133) (lf 66526426882133)) (node (lf 1117028512710705334) (lf 747687703466000420) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10256632915856606773254) (lf 1080980466318344203) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 6644342851) (lf 9150611975841031946284) (lf 6644342851) (lf 6644342851)) (node (lf 123710025162911) (lf 8191020976244990836744) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227925) (lf 1044953872617635888) (lf 3227925) (lf 3227925))) (node (node (lf 778271) (lf 7084369465202851627036) (lf 778271) (lf 778271)) (node (lf 44535120453641) (lf 8412616123096857378880) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608413863) (lf 7969885227341442498568) (lf 128108608413863) (lf 128108608413863)) (lf 3375445))) (node (node (node (lf 1597603) (lf 85764591550475) (lf 1597603) (lf 1597603)) (node (lf 1433763) (lf 1026920777309929512) (lf 1433763) (lf 1433763)) (node (lf 8043744303020015894674) (lf 1008926177526235220) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1657386792662171728) (lf 792716003158392854) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1695879) (lf 1080963973643681803) (lf 1695879) (lf 1695879)) (node (lf 12349374612) (lf 8855256905078282829868) (lf 12349374612) (lf 12349374612)) (node (lf 136904298930389) (lf 8634112179761805312100) (lf 136904298930389) (lf 136904298930389)) (node (lf 893021) (lf 972867685371740196) (lf 893021) (lf 893021))) (node (node (lf 12416376969) (lf 1053962166686400523) (lf 12416376969) (lf 12416376969)) (node (lf 11953868501719538221060) (lf 9150449851752004452406) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1153045214564909216) (lf 828750301493461000) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244321) (lf 15570763856) (lf 3244321) (lf 3244321))) (node (node (lf 15100813471) (lf 8412580074508629049372) (lf 15100813471) (lf 15100813471)) (node (lf 972888033719779464) (lf 8486466149786613104704) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136905372803303) (lf 7305577262904345001996) (lf 136905372803303) (lf 136905372803303)) (lf 3473755))) (node (node (node (lf 10000375941) (lf 1116978478555529244) (lf 10000375941) (lf 10000375941)) (node (lf 15906218149) (lf 981894675969933352) (lf 15906218149) (lf 15906218149)) (node (lf 990909030104334484) (lf 8855473099850629562452) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958563) (lf 972859988790345750) (lf 958563) (lf 958563))) (node (node (lf 10805715085) (lf 1035933476472012864) (lf 10805715085) (lf 10805715085)) (node (lf 136902151184567) (lf 8412616112101741101100) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275530) (lf 1071947978631921702) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1157561459784024256) (lf 7305793449980110340134) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 972878685320429704) (lf 1080989262411497483) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 15369543813) (lf 8855392018564662329398) (lf 15369543813) (lf 15369543813)) (node (lf 15504007331) (lf 7231871349203642138632) (lf 15504007331) (lf 15504007331)) (node (lf 3457325) (lf 8781560015069509140550) (lf 3457325) (lf 3457325))) (node (node (lf 15235080355) (lf 8412670146501176623132) (lf 15235080355) (lf 15235080355)) (node (lf 15906463941) (lf 8634103152771341254720) (lf 15906463941) (lf 15906463941)) (node (lf 1630363545496281186) (lf 909828289194442764) (lf 1630363545496281186) (lf 1630363545496281186)) (lf 3424615))) (node (node (node (lf 40134925950981) (lf 125351036780555) (lf 40134925950981) (lf 40134925950981)) (node (lf 16040452263) (lf 1026938369496236072) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415303) (lf 8855464093750886432854) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 882806692772347936) (lf 2023543) (lf 2023543))) (node (node (lf 1243039678052057092) (lf 1035937874518523976) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4362575921) (lf 8634040091381441675308) (lf 4362575921) (lf 4362575921)) (node (lf 1843421) (lf 7305541231908302716936) (lf 1843421) (lf 1843421)) (node (lf 3260681) (lf 101166881570864) (lf 3260681) (lf 3260681))) (node (node (lf 10478164982626875768844) (lf 123155771621404) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 118211393167559) (lf 1053965470321688630) (lf 118211393167559) (lf 118211393167559)) (node (lf 1062975421309026468) (lf 882806691161735176) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342661)) (node (node (lf 1026915284114751620) (lf 8855419025868775440412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 1008923977697640520) (lf 5302214727) (lf 5302214727)) (node (lf 15906726061) (lf 7305658332095684329492) (lf 15906726061) (lf 15906726061)) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 954857684640038952) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107619411) (lf 8855473093253559795784) (lf 6107619411) (lf 6107619411)) (node (lf 132507192058031) (lf 1044953870738587668) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11611119757) (lf 1116987273641295883) (lf 11611119757) (lf 11611119757)) (node (lf 132504104607889) (lf 1117019159478976552) (lf 132504104607889) (lf 132504104607889)) (node (lf 1549304248486510664) (lf 9150639022727563657306) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 206716307144792) (lf 7305703376888051138596) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 12282159251) (lf 1035945571099918422) (lf 12282159251) (lf 12282159251)) (node (lf 14161584323) (lf 8855491092258906521644) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708973726) (lf 6051207670890045292552) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227927) (lf 107764488208452) (lf 3227927) (lf 3227927))) (node (node (lf 1302679) (lf 8043600157037493141532) (lf 1302679) (lf 1302679)) (node (lf 48933166948361) (lf 9150485886046581620800) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805726941383) (lf 7969903241739952013320) (lf 135805726941383) (lf 135805726941383)) (lf 3490133))) (node (node (node (lf 1409359877) (lf 864776894657298443) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 900825483422728232) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632900) (lf 8855419056655101018196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 101165136740374) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 927837191354318982) (lf 900825483422728203) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 65424633159703) (lf 7896071249239915102252) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885013) (lf 9150639028225121796196) (lf 16711885013) (lf 16711885013)) (node (lf 2105581) (lf 792724799251415078) (lf 2105581) (lf 2105581))) (node (node (lf 12416458901) (lf 125359359058020) (lf 12416458901) (lf 12416458901)) (node (lf 125907571876035) (lf 1008916279908171830) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181475939) (lf 720650712538939400) (lf 7181475939) (lf 7181475939)) (node (lf 3195173) (lf 127558248497246) (lf 3195173) (lf 3195173))) (node (node (lf 123705863938193) (lf 9150449837458353291292) (lf 123705863938193) (lf 123705863938193)) (node (lf 12175256455500754599946) (lf 1008926176184057920) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132506789388489) (lf 828750301761896460) (lf 132506789388489) (lf 132506789388489)) (lf 3277151))) (node (node (node (lf 13221666949) (lf 105557411561479) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693858444) (lf 1053952271081603112) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775720983) (lf 9150666041026793046100) (lf 52232775720983) (lf 52232775720983)) (node (lf 974899) (lf 1044953870872805398) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 1080969472745799744) (lf 11879587985) (lf 11879587985)) (node (lf 2039993) (lf 9150485875051465343020) (lf 2039993) (lf 2039993)) (node (lf 14967070931) (lf 127555160940592) (lf 14967070931) (lf 14967070931)) (node (lf 3252619) (lf 7969885243834116915238) (lf 3252619) (lf 3252619))) (node (node (lf 1286291) (lf 1117019160485757030) (lf 1286291) (lf 1286291)) (node (lf 47833655337027) (lf 8412679167994082541622) (lf 47833655337027) (lf 47833655337027)) (node (lf 13134604257418382426180) (lf 7969741112153366380552) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3309873) (lf 1044953874094030918) (lf 3309873) (lf 3309873))) (node (node (lf 55528357437477) (lf 9150539909450900865052) (lf 55528357437477) (lf 55528357437477)) (node (lf 14832672909) (lf 8855473088855513284672) (lf 14832672909) (lf 14832672909)) (node (lf 16040943819) (lf 882782498147827724) (lf 16040943819) (lf 16040943819)) (lf 3441003))) (node (node (node (lf 79791760605864921497911300) (lf 136347495235591) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695688745) (lf 123159932780584) (lf 62125695688745) (lf 62125695688745)) (node (lf 118211661586583) (lf 8855491115348650704982) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 127555698163744) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670547) (lf 963886874261880839) (lf 117108525670547) (lf 117108525670547)) (node (lf 1441187618913386528) (lf 8412697176895033917484) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1810589) (lf 1044912088490803208) (lf 1810589) (lf 1810589)) (node (lf 3195149) (lf 1071957878195994672) (lf 3195149) (lf 3195149))) (node (node (lf 10805813389) (lf 1116978477548240924) (lf 10805813389) (lf 10805813389)) (node (lf 127008023044291) (lf 8634103147273783115830) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400242012121219142) (lf 972878683709308936) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3260743)) (node (node (lf 30239724216359) (lf 1053965468576858140) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731143) (lf 8855401035659521736776) (lf 7449731143) (lf 7449731143)) (node (lf 1941733) (lf 792714903646765076) (lf 1941733) (lf 1941733)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 100064618266635) (lf 1204357) (lf 1204357)) (node (lf 1333088032240467976) (lf 1026915279751708712) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14698586323) (lf 9150666034429723279432) (lf 14698586323) (lf 14698586323)) (node (lf 1080995317913796782) (lf 1044923084546768918) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 647215) (lf 963870384875814966) (lf 647215) (lf 647215)) (node (lf 8855301943827497320592) (lf 7379517379178834346028) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14564384981) (lf 1080989269927788644) (lf 14564384981) (lf 14564384981)) (node (lf 141303956185305) (lf 1044931881579446308) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 118209782145171) (lf 1080981565829988363) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235342531) (lf 7822284278442500816950) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212121) (lf 7231799291609604079624) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375389) (lf 108863999836230) (lf 3375389) (lf 3375389))) (node (node (lf 35736342749213) (lf 8633895967397272535068) (lf 35736342749213) (lf 35736342749213)) (node (lf 128106595147973) (lf 8412670166292385923136) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266394278) (lf 999873890375827464) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424599))) (node (node (node (lf 2483134469) (lf 963856091224653852) (lf 2483134469) (lf 2483134469)) (node (lf 11068532865974057410596) (lf 123158187737128) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 102762974726248130400518164) (lf 1053965472334954580) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303419314353) (lf 7305793441184017317910) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5435957261) (lf 963875882433953856) (lf 5435957261) (lf 5435957261)) (node (lf 135252279746726) (lf 8486367059599694495788) (lf 135252279746726) (lf 135252279746726)) (node (lf 16711885001) (lf 9150666050922397696102) (lf 16711885001) (lf 16711885001)) (node (lf 909407) (lf 882806693175001126) (lf 909407) (lf 909407))) (node (node (lf 14564139157) (lf 128657893941354) (lf 14564139157) (lf 14564139157)) (node (lf 14295834821) (lf 8855337975369133785142) (lf 14295834821) (lf 14295834821)) (node (lf 6913024067) (lf 8781370829800298774536) (lf 6913024067) (lf 6913024067)) (node (lf 3227943) (lf 1044943978355015748) (lf 3227943) (lf 3227943))) (node (node (lf 15101075617) (lf 1008916278163341340) (lf 15101075617) (lf 15101075617)) (node (lf 15772278987) (lf 8855419045659984740416) (lf 15772278987) (lf 15772278987)) (node (lf 1117024664621465828) (lf 828753600296828940) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375461))) (node (node (node (lf 188423) (lf 116557292929064) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 981901273039798312) (lf 7449485359) (lf 7449485359)) (node (lf 65427317907479) (lf 8855419057754612645974) (lf 65427317907479) (lf 65427317907479)) (node (lf 13651122103079349665842) (lf 738678305187987488) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1220755) (lf 954873081225707592) (lf 1220755) (lf 1220755)) (node (lf 4094009373) (lf 8412670155297269645356) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 5460866824533992112136) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 999890383050244134) (lf 3318163) (lf 3318163))) (node (node (lf 1794195) (lf 1117024657037197323) (lf 1794195) (lf 1794195)) (node (lf 56630687899719) (lf 1008926175512969270) (lf 56630687899719) (lf 56630687899719)) (node (lf 13134604257418382180388) (lf 828759097586614280) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3309887) (lf 127556905467978) (lf 3309887) (lf 3309887))) (node (node (lf 10773348923200854310916) (lf 8486466129995403804700) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129755929673868) (lf 9150666030031676768320) (lf 129755929673868) (lf 129755929673868)) (node (lf 7315742821) (lf 999876089399083020) (lf 7315742821) (lf 7315742821)) (lf 3285391))) (node (node (node (lf 900799099506311300) (lf 864785695515344940) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62126769446957) (lf 1080983764853276712) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061571270) (lf 1035951074228093018) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 7969885240535582031904) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295408773) (lf 123159530496084) (lf 14295408773) (lf 14295408773)) (node (lf 141300197630113) (lf 9150566939844758159404) (lf 141300197630113) (lf 141300197630113)) (node (lf 6376087583) (lf 6051198663690790535176) (lf 6376087583) (lf 6376087583)) (node (lf 3162383) (lf 7453376415266868084784) (lf 3162383) (lf 3162383))) (node (node (lf 88521223348365) (lf 7822194192156302082076) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466154191170060422) (lf 9150620988537844842550) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777123) (lf 7305793433487435923464) (lf 131407277777123) (lf 131407277777123)) (lf 3162443)) (node (node (lf 56628540137507) (lf 8634103132980131954716) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966972615) (lf 8634058121173113978952) (lf 14966972615) (lf 14966972615)) (node (lf 62129856929895) (lf 127555698065428) (lf 62129856929895) (lf 62129856929895)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 286725) (lf 286725)) (node (lf 127005875298467) (lf 9150620974244193681436) (lf 127005875298467) (lf 127005875298467)) (node (lf 1513254010252492816) (lf 1080987069293920328) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7584211023) (lf 7969885233938512265236) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887580933094851559428) (lf 981879282806915083) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 91882494582086001678942224) (lf 131956428636200) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798001593970114710) (lf 8634103167064992415834) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 8781623044573571514400) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408773) (lf 1035944469373550603) (lf 14295408773) (lf 14295408773)) (node (lf 1153027619828400288) (lf 1117015864433901612) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025195727) (lf 7453151213295266594824) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326223) (lf 909823887121399856) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 8633850931400998748188) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964805) (lf 7896107289032050409536) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777063) (lf 8781532959386884407304) (lf 131407277777063) (lf 131407277777063)) (lf 3244369))) (node (node (node (lf 1597575) (lf 126452897726475) (lf 1597575) (lf 1597575)) (node (lf 1417379) (lf 954863182198259752) (lf 1417379) (lf 1417379)) (node (lf 14430134419) (lf 8634040113371674230868) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 747680006884605974) (lf 1974385) (lf 1974385))) (node (node (lf 1695889) (lf 1035927978913873974) (lf 1695889) (lf 1695889)) (node (lf 1507476) (lf 8412535047308448284716) (lf 1507476) (lf 1507476)) (node (lf 14564384969) (lf 1080992568462671978) (lf 14564384969) (lf 14564384969)) (node (lf 1153058410315055288) (lf 891802891542118436) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14563860629) (lf 1026940568519524359) (lf 14563860629) (lf 14563860629)) (node (lf 46734143692867) (lf 8486367065097252634678) (lf 46734143692867) (lf 46734143692867)) (node (lf 1013431976714764448) (lf 6051252706886319079432) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522845) (lf 127556906319946) (lf 3522845) (lf 3522845))) (node (node (lf 10805829789) (lf 7896071240443822080028) (lf 10805829789) (lf 10805829789)) (node (lf 119310502109321) (lf 8043744292016778559552) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789404901) (lf 8781623031379431981064) (lf 132506789404901) (lf 132506789404901)) (lf 3359067))) (node (node (node (lf 10000343173) (lf 1035913683047514123) (lf 10000343173) (lf 10000343173)) (node (lf 11879686309) (lf 1116998268757737512) (lf 11879686309) (lf 11879686309)) (node (lf 990910679573217476) (lf 8855464092651374805076) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153054011731804336) (lf 1044943975268007958) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 5436088337) (lf 1026926274868150279) (lf 5436088337) (lf 5436088337)) (node (lf 1515703) (lf 7896107278036934131756) (lf 1515703) (lf 1515703)) (node (lf 1558297154291458130) (lf 792723702222815268) (lf 1558297154291458130) (lf 1558297154291458130)) (node (lf 17248952545) (lf 999900283486847014) (lf 17248952545) (lf 17248952545))) (node (node (lf 972865490509791368) (lf 136354475212811) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 125907571875973) (lf 8412670160794827784246) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 1044925282630533128) (lf 15369789603) (lf 15369789603)) (node (lf 3375405) (lf 7969903275824812474438) (lf 3375405) (lf 3375405))) (node (node (lf 1351843) (lf 7896161312436369653788) (lf 1351843) (lf 1351843)) (node (lf 129207314768067) (lf 1080987068757049408) (lf 129207314768067) (lf 129207314768067)) (node (lf 1925227) (lf 792710505600253964) (lf 1925227) (lf 1925227)) (lf 3539301))) (node (node (node (lf 1368199) (lf 15032713227) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 1117009263874179112) (lf 16040468655) (lf 16040468655)) (node (lf 119311441748167) (lf 1117015867252473942) (lf 119311441748167) (lf 119311441748167)) (node (lf 991349) (lf 7305703374689027883040) (lf 991349) (lf 991349))) (node (node (lf 46731190509587) (lf 123158724673547) (lf 46731190509587) (lf 46731190509587)) (node (lf 450591) (lf 1008923975818592300) (lf 450591) (lf 450591)) (node (lf 14832853205) (lf 6493884492663606050824) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 882806693846089776) (lf 3178761) (lf 3178761))) (node (node (lf 51129505521685) (lf 954848888546983964) (lf 51129505521685) (lf 51129505521685)) (node (lf 113812943986883) (lf 9150566945342316298294) (lf 113812943986883) (lf 113812943986883)) (node (lf 1062977070778040516) (lf 7969786148149640167432) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3547567) (lf 130857453862992) (lf 3547567) (lf 3547567))) (node (node (lf 15369347237) (lf 8412697168098940895260) (lf 15369347237) (lf 15369347237)) (node (lf 5436465223) (lf 8634031099575349706824) (lf 5436465223) (lf 5436465223)) (node (lf 16175177963) (lf 7305649324896429572116) (lf 16175177963) (lf 16175177963)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 1035927981061849222) (lf 819749693805658152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 8855464086054305038408) (lf 1728595) (lf 1728595)) (node (lf 132507192090855) (lf 999880487445594132) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11611021453) (lf 1035922479140667403) (lf 11611021453) (lf 11611021453)) (node (lf 132504104607919) (lf 1080989262411497512) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426882121) (lf 8855473103149164445786) (lf 66526426882121) (lf 66526426882121)) (node (lf 2039929) (lf 7969741127546529169444) (lf 2039929) (lf 2039929))) (node (node (lf 10256777031044682629126) (lf 1117009263874179083) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5033746499) (lf 8634112148975479734316) (lf 5033746499) (lf 5033746499)) (node (lf 122610245099727) (lf 1044916486537379848) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277077) (lf 8781623053369664536624) (lf 3277077) (lf 3277077))) (node (node (lf 1319071) (lf 7379517370382741323804) (lf 1319071) (lf 1319071)) (node (lf 48933166964745) (lf 8486403099391829803072) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526599) (lf 8191246156226359771144) (lf 131407143526599) (lf 131407143526599)) (lf 3391829))) (node (node (node (lf 873787397950718084) (lf 774704900767711243) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1925295) (lf 1053942375476805672) (lf 1925295) (lf 1925295)) (node (lf 1744981) (lf 8412697198885266473044) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171696) (lf 1044931880639922198) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1433759) (lf 1116992772206690358) (lf 1433759) (lf 1433759)) (node (lf 1499191) (lf 9150404810258172526636) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 8855473108646722584676) (lf 15101272277) (lf 15101272277)) (node (lf 892989) (lf 127554355331108) (lf 892989) (lf 892989))) (node (node (lf 14563860617) (lf 1080983764853276683) (lf 14563860617) (lf 14563860617)) (node (lf 11953940559313576148996) (lf 7822320307239519846454) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1153045214430691488) (lf 7231844327605877866504) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3277089) (lf 999917876880851032) (lf 3277089) (lf 3277089))) (node (node (lf 10805813393) (lf 8486367050803601473564) (lf 10805813393) (lf 10805813393)) (node (lf 1044945627757707400) (lf 8634040102376557953088) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404873) (lf 666609716033650700) (lf 132506789404873) (lf 132506789404873)) (lf 3490139))) (node (node (node (lf 11074117765) (lf 1116978477548142603) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 123158724673576) (lf 97318390243469) (lf 97318390243469)) (node (lf 990910679573102740) (lf 9150621005030519259220) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 958547) (lf 999881586957221910) (lf 958547) (lf 958547))) (node (node (lf 11879456909) (lf 1035933474257109003) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 8486403088396713525292) (lf 16711622839) (lf 16711622839)) (node (lf 14967087323) (lf 101166881873968) (lf 14967087323) (lf 14967087323)) (node (lf 3162371) (lf 882796791798988838) (lf 3162371) (lf 3162371))) (node (node (lf 972878685320413320) (lf 1117018059967332363) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 125908377182341) (lf 9150539923744552026166) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442819) (lf 7305658325498614562824) (lf 15772442819) (lf 15772442819)) (node (lf 3506477) (lf 972886377069412422) (lf 3506477) (lf 3506477))) (node (node (lf 1859747) (lf 8486457122796149047324) (lf 1859747) (lf 1859747)) (node (lf 13624713357) (lf 8855464081656258527296) (lf 13624713357) (lf 13624713357)) (node (lf 1630363545496281162) (lf 101164465651724) (lf 1630363545496281162) (lf 1630363545496281162)) (lf 3457383))) (node (node (node (lf 40134926016521) (lf 126452897726504) (lf 40134926016521) (lf 40134926016521)) (node (lf 1450033) (lf 1035945568885194792) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 9150611998930776129622) (lf 119311441649815) (lf 119311441649815)) (node (lf 991351) (lf 891813892027105312) (lf 991351) (lf 991351))) (node (node (lf 1220755) (lf 1035937872303685643) (lf 1220755) (lf 1220755)) (node (lf 4362575905) (lf 8855401020266358947884) (lf 4362575905) (lf 4362575905)) (node (lf 15101304989) (lf 630578719991365640) (lf 15101304989) (lf 15101304989)) (node (lf 3293449) (lf 972878686393663536) (lf 3293449) (lf 3293449))) (node (node (lf 10478164998020239958028) (lf 1026906483658653724) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 127007486189767) (lf 1080987068085960758) (lf 127007486189767) (lf 127007486189767)) (node (lf 1062977070777794724) (lf 891813890416492552) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3162439)) (node (node (lf 1368103) (lf 9150566931048665137180) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 8412679177889687191624) (lf 6375989323) (lf 6375989323)) (node (lf 16175177957) (lf 747678907372978196) (lf 16175177957) (lf 16175177957)) (lf 3375481)))) (node (node (node (node (lf 548883) (lf 3473791) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 963864884028997672) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839151171) (lf 9150620998433449492552) (lf 5839151171) (lf 5839151171)) (node (lf 131407411994831) (lf 828750302432985110) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 774704907479523460) (lf 864791193073483830) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 864788446912544912) (lf 1117021358502264872) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709622509781) (lf 9150666044325327929434) (lf 123709622509781) (lf 123709622509781)) (node (lf 141303956300009) (lf 792723699739787300) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14429642899) (lf 1035945568885194763) (lf 14429642899) (lf 14429642899)) (node (lf 15235326147) (lf 9150638997438796218412) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708908190) (lf 6124994647185017716744) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277079) (lf 972885284000301124) (lf 3277079) (lf 3277079))) (node (node (lf 1826975) (lf 1008906382558543900) (lf 1826975) (lf 1826975)) (node (lf 48933703852041) (lf 7896161332227578953792) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805726941351) (lf 8191264170624869285896) (lf 135805726941351) (lf 135805726941351)) (lf 3539285))) (node (node (node (lf 2483101701) (lf 900805696441352220) (lf 2483101701) (lf 2483101701)) (node (lf 33538393350181) (lf 954868679756480552) (lf 33538393350181) (lf 33538393350181)) (node (lf 102762974726248130400632852) (lf 9150566961834990714964) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363561) (lf 972878684648833046) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1187857) (lf 954868679756480519) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 8043645201829859950636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930377) (lf 9150666049822886068324) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105565) (lf 7969786164642314584102) (lf 2105565) (lf 2105565))) (node (node (lf 14563942549) (lf 125359358771211) (lf 14563942549) (lf 14563942549)) (node (lf 14295802051) (lf 8412616117599299239990) (lf 14295802051) (lf 14295802051)) (node (lf 6778806339) (lf 7969714090555602108424) (lf 6778806339) (lf 6778806339)) (node (lf 3227941) (lf 130857454469230) (lf 3227941) (lf 3227941))) (node (node (lf 123708011454621) (lf 7822320292945868685340) (lf 123708011454621) (lf 123708011454621)) (node (lf 12175328513094792527882) (lf 8412697187890150195264) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136904835899593) (lf 7305631306099873546252) (lf 136904835899593) (lf 136904835899593)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 105562176487464) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 1080973869248479272) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 1008926177660452950) (lf 48934106488855) (lf 48934106488855)) (node (lf 811091) (lf 8781623039076013375510) (lf 811091) (lf 811091))) (node (node (lf 792721505079361672) (lf 1080969471201902603) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16711688377) (lf 7896161321232462676012) (lf 16711688377) (lf 16711688377)) (node (lf 14967070923) (lf 1071953476190060592) (lf 14967070923) (lf 14967070923)) (node (lf 3260675) (lf 1044943976341749798) (lf 3260675) (lf 3260675))) (node (node (lf 14698127507) (lf 1117019159478976523) (lf 14698127507) (lf 14698127507)) (node (lf 56629748359235) (lf 8486466144289054965814) (lf 56629748359235) (lf 56629748359235)) (node (lf 13134604257418382426148) (lf 8191102041038283653128) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3359031) (lf 8781623065464292442182) (lf 3359031) (lf 3359031))) (node (node (lf 10773096719422698307588) (lf 8043744272225569259548) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15906414733) (lf 9150620994035402981440) (lf 15906414733) (lf 15906414733)) (node (lf 1071986469458690250) (lf 891789697402585100) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3457387))) (node (node (node (lf 9740205152083120300038) (lf 136348502523944) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 62126769446959) (lf 1026940568519524392) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804653068487) (lf 9150639020528540401750) (lf 135804653068487) (lf 135804653068487)) (node (lf 974951) (lf 7305793446681575456800) (lf 974951) (lf 974951))) (node (node (lf 1286293) (lf 963886877550231636) (lf 1286293) (lf 1286293)) (node (lf 106115288670369) (lf 8486484153190006341676) (lf 106115288670369) (lf 106115288670369)) (node (lf 1826911) (lf 8781280757807751200776) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 7305793455477668479024) (lf 3244301) (lf 3244301))) (node (node (lf 10537312397) (lf 6715389547731715719196) (lf 10537312397) (lf 10537312397)) (node (lf 127008023109831) (lf 8855464076158700388406) (lf 127008023109831) (lf 127008023109831)) (node (lf 13208400242012121219110) (lf 999900281473581064) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3293511)) (node (node (lf 56628003282983) (lf 1080987066341130268) (lf 56628003282983) (lf 56628003282983)) (node (lf 13893198023) (lf 9150548940839411433544) (lf 13893198023) (lf 13893198023)) (node (lf 15906676909) (lf 7969786154746709934100) (lf 15906676909) (lf 15906676909)) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 105562176487435) (lf 1335429) (lf 1335429)) (node (lf 1333091880732508168) (lf 1035922479140667432) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14295916739) (lf 8043744303011894837332) (lf 14295916739) (lf 14295916739)) (node (lf 8855513644349823500462) (lf 7305649325995941199894) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81605370723245044590002182) (lf 981884780365135883) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080969475564880016) (lf 7822239236948668891180) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 123709622509769) (lf 1117018066946818148) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303956185273) (lf 891813892295540772) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7896026205551422750854) (lf 1117010364392734806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14161633475) (lf 7896071254737473241142) (lf 14161633475) (lf 14161633475)) (node (lf 141302345490649) (lf 7305586267904576503816) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391773) (lf 972886383511928902) (lf 3391773) (lf 3391773))) (node (node (lf 10625612834976808796176) (lf 8855256896282189807644) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 110514274869385) (lf 8486457142587358347328) (lf 110514274869385) (lf 110514274869385)) (node (lf 8781695141208057757862) (lf 127552476282888) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490135))) (node (node (node (lf 4630618117) (lf 981870486713761803) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786243596) (lf 1026926274868150312) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 117112149942421) (lf 1080987070099226708) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153054011731837160) (lf 882787995705966614) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 2214731785) (lf 981890280943468608) (lf 2214731785) (lf 2214731785)) (node (lf 135252279746710) (lf 8633941012189639344172) (lf 135252279746710) (lf 135252279746710)) (node (lf 9150593986187843240136) (lf 9150666053121420951658) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 210014640652382) (lf 891813892429758502) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14563942537) (lf 128657893703691) (lf 14563942537) (lf 14563942537)) (node (lf 15369576645) (lf 9150485880549023481910) (lf 15369576645) (lf 15369576645)) (node (lf 6913024035) (lf 828752500516749320) (lf 6913024035) (lf 6913024035)) (node (lf 3309863) (lf 972885277557784644) (lf 3309863) (lf 3309863))) (node (node (lf 8265006124671624773776) (lf 8412616103305648078876) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14698504387) (lf 9150566950839874437184) (lf 14698504387) (lf 14698504387)) (node (lf 1080992019110461640) (lf 7305658327697637818380) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391845))) (node (node (node (lf 319495) (lf 116553870016523) (lf 319495) (lf 319495)) (node (lf 385063) (lf 123159530078248) (lf 385063) (lf 385063)) (node (lf 65426780905495) (lf 1026943874704900182) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023651) (lf 828753601639006240) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 963880277192015879) (lf 14161191059) (lf 14161191059)) (node (lf 532535) (lf 8634031084182186917932) (lf 532535) (lf 532535)) (node (lf 6241869909) (lf 5534653800828964536328) (lf 6241869909) (lf 6241869909)) (node (lf 3326211) (lf 127554489548838) (lf 3326211) (lf 3326211))) (node (node (lf 119857371906194) (lf 774704900767809564) (lf 119857371906194) (lf 119857371906194)) (node (lf 56630687883331) (lf 8412697182392592056374) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108474425509) (lf 7231916385199915925512) (lf 128108474425509) (lf 128108474425509)) (node (lf 3350935) (lf 1044953874362466378) (lf 3350935) (lf 3350935))) (node (node (lf 11611185315) (lf 8634040082585348653084) (lf 11611185315) (lf 11611185315)) (node (lf 129757137682572) (lf 7896161336625625464904) (lf 129757137682572) (lf 129757137682572)) (node (lf 7315742765) (lf 127552744718348) (lf 7315742765) (lf 7315742765)) (lf 3375473))) (node (node (node (lf 106507) (lf 864785690750451723) (lf 106507) (lf 106507)) (node (lf 62125695672337) (lf 1117012562409111592) (lf 62125695672337) (lf 62125695672337)) (node (lf 8191327264458147414166) (lf 1053965472737607770) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 1044943975939096608) (lf 7986798647) (lf 7986798647))) (node (node (lf 1745045) (lf 123159530078219) (lf 1745045) (lf 1745045)) (node (lf 106115221553312) (lf 1026943871886327852) (lf 106115221553312) (lf 106115221553312)) (node (lf 6376054863) (lf 6124985639985762959368) (lf 6376054863) (lf 6376054863)) (node (lf 3211535) (lf 891809488611885104) (lf 3211535) (lf 3211535))) (node (node (lf 121506572181645) (lf 8043555121041219354652) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489772093574) (lf 8855491097756464660534) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608643271) (lf 882780299124572168) (lf 128108608643271) (lf 128108608643271)) (lf 3195211)) (node (node (lf 56628540203047) (lf 8855464061865049227292) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714439) (lf 8855419050058031251528) (lf 16040714439) (lf 16040714439)) (node (lf 7584211051) (lf 7305793440084505690132) (lf 7584211051) (lf 7584211051)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p34920 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20443e4475f8ebe1ee23d2c75f0f491e2e3af878a8edb1d7c3b647b58fba1ed23d1c7dd0f451cbe3ee872e8da31ffc36847698ffe1da239ac7ff0e691ace40686b29013202c359480390061aca400c8010d65201e40486b28dbf201c35940198dbe006236bc6d700311b4e36980188da31b4400c46cf8d9e00627f9c6c11fe5082e033820a841f019c107420d80ce0832108c06704210dee034837a823f019408f407d80c601f21bec06906f90dfe034837e86f301a41bc4ff78d023fda7e0c3191f813e8e0248fa2a19f17d435d50cd8a9e00ba865c6cd0d751d363f3874c9f2303047c850c98d963e12863c4a5218b1a0c35150c38d963e1a860c5f907b10e0603483808f6f064c28d475d8f6e1d7285fc6b706011e0609182a68e7f1d7c3c046db80321b6c39f50bd81b2043285dc1c503d942e61b88482a16f09ac312470380c6012403e409f8e06027a85ac4b90a5d42ce82b80888e1f1f7438750b18312001a857c2b30db142b63b786e6a1571dc43bfc7ff0efd1dce13180b485270a4c05a475580b642aa380c09f0eaa043a37ec09f0dfa1c043fe87ed0dce1dcc855c07300120d82854c783080d429e1c984068fa71f4c40290a590261afa851c217000f0acc00341138566044a850c0a7053d427e01980888e0f1c1c04f509d80b6043a84dc6eb0f0d426637e809ea12f40cc10147eb820a113232ec8050fd61972825c05b042a00dc0385041817e085c12c800685170b1c15f401585e20a2a003c05b20961edc39f8201002a001c820504b80b61bbc38c904a8eb71f743ad50478032027c82386d0a12b099c312476b8fda1daa849c6391f3d1de63af8778a0af415c04f46ff8dfe027a7cec09f1f3a101a848c09f081a3e767ce86fca11f099c31f470b8e1603a2846c0cf052d422e19a8f96a1131bac37b502b80ce40aa843d06f210b086c3a287f6a0df199c837508385b209e417a5081858e0a9a83fc05b017e060c0cf810d0e2a1cb283ec78b0ebe1bea83dc0cf049e0a5a82dc0cf049e416a83cc1bd0a5d1b86370878aa0ef074415546db8f6e1b6a83ac69320e71acc3f8880510051d163f38744a0e30b4415346e58dca1e52815c265205541be3378692a0db0b44152506b90261ea640287a88fe71fd43f947058e0a027a834c0e5054d1e3e402878ea0cf03dc153506585a20c0a831c1b706094186183902f819a40ba385c70b0ffe1ba282ac0cb20a91cf63f6873ca0bf1cb4375c7ed0dd53e4602f82171f21044e02e809f0eaa044a7c8c03500e11bd63ff86f48fd319743598f910fd1417640787bca0b7013c04b5059836e0c1a82bc6fd0ffa1bca82ac045012d1b8604f86e10e0d414e380809ea0a3027c1b18701209f1fb43b9504d87f2146a825c071000a0432144c289013d40f63aa809e8db31b6404f47158fda1c523aac7150fda1c0236cc6d90e050a2638282890dbb1b743aa502f82fa40b2388c7fd0e211c5e02e8037017e01c404f902f0dcd1b6636c871702191ce681e8738a0931ff439c476f8ffa1dba823c7ff0dfd411639481a0a087028c14b5041821a01c481fc711207b1ff4373503b81d21cac81cc7ff0e1540de36e873ea06b20143e950338e7e027c36e87048dab1bdc36a870d01d140c6142809f0ea640be3fe86fca05b013404b502b838a082a3f2c62f0dc71b8c3f2502987fa146a813c33d204b13c422341cd839a1992811c5b10d451b9637287f8a04302341f1501f8ce21a4280ec0f7028d19f633e835d08c1406e34282c90d4d406634286c5059a1a9a7fbc6c11fed405e08d8482a02b3f0c017501385022c2a808c1c7009e07b2807c0f720151d5e4088756a01b0394805c2d5054d402620d849d200f13cc802c0f90891400e168900181fe0a9a7ffc4e90d753ff634184a90d8a3fee16986a68f231fd43c84ff980a607b23d3c8110f4d3fde2d686a29feb035414b4ff38b721a8a7f8c1b70a5d3fbe3c6879990221e627f6c295051e02d231ac6350d753fae13482329fd313c42fa834907b13f9e25686c30d453f962f584e907860f627f1c5670d72111a7f0c66b0916104421a4fdf87ee0c641e44fdd8d861aaa7edc0a3014e145a7ecc38b1b213f5e034837b0d0e0de27eac009000a00041f3838b08ae0d840878fd38eea3f463ee87169f9f01a41fb8fcd86f615fe2bf85890cc93f2e0c985169f9302b40174fc78cd215747e2c6b30f821fd44034fc38392199223fc68708fe01a41fb837a9f8301a41fb83789f7f0fe41e44fbd8d0614427ddc0df08593ee627683de9f6f197c33184809f6b1b143554fb38d021aa27d8c3e508153ebe27683e29f5b028405481be9f5712dc3554fa98bf21aea7d3c0af037d3e962e285bf0d0219927d1c06301a601f27d0c063075201f27cfc0d505ee0a7a7cec7fd0f053e6e07781df005d14561338622890b1214330847e8a23145405885109f33109421382a51f2f07ac0f1802e9f2b17e47c9c4f50d753e4640888009f1f199c34985571f1b1fc43dfc8050f7d3e2e11e8f898d661d343f388089f0f17e47c2c4ed0d753e0e3308195057d203e408880e9f0319847bfc6c3059e3df625d86a69ef7038c0af4f79987e12346324f7785b60b745604f7593660b644c44f73883e10840174f71882a13127b7cba9091e2e2a7b6cb53091e2cd27b5c27d0bc608f2348c6670d21) (ReplayFast.packedGroup 6 0x245c246843523330c947f247978bb61e5a8b9d173233146ae04081b50996241c2079198a35341bc3f887a91276454481a91a7a2ce1aea8a5d16722a2452c35d51a5883a11328a5c6ad01021b2c36388cf12a61e5c4a8914b0d5a1ac403f9152a2cf02042ec85ef0bd2459c4a951a38b6a159a8d0c1e70555467e04a83e2a33b0b44156518f89d219bc2a183c309b6463c2eb519b83ce15a28ccc3490899465e34582bea32b0d0c22751938d9614928c8c6c70a5d463e2fd84f70d7d462e40387d10ba145e620d84489ebf0d2422747218f921d1a284c5091ebe241c27188470e4205644954f5f8cde1a4c28484dd0d5a1fc481a91471ebe1aea8b4c3490ad93d7e284903512761c84495841d09ba1ab434780810d8e254c3cb8951095e0f0c223902722220d2447785bb122e123c7af47218a12138426f91688a13039403f85090d5e1c840b8918aa2771a2c08d82be8e43461c3904509927644ec28480f7108e0b6c86488ce8a13142449580e50cce020403f880110121e9c39281b502e245a289dc509125624ec333913b12a645e44479181231b1b7c8c3c7f320dd460616e918aa2f31ae435a866f010217b44a887970faa1f643f987af2302132289dc5091256199c040913b0be61f643e8888f0f5e201c16e81b522d1142628491870be2254a284c5091276139407291790d761b2c46782db231703dc42351798cce20243929178a3131fcc34951878d6a142449d84e50cde02042f589510bfe1e5c3ea87d10fe6205c35f918189ee46028c2d15d111d460634884890a4945a64238105120d459e4a887978bfe173a284c0e500fe1abc284840f083a108c4838917091a10dc3cb872722cd14262ec893b09ca039428484db22d2254c36386baa2d3176c8c0450989ee19bc8b488130d7e17ec28385090bb2209c26b9185111e088c05a808f1f7146162ec85e50bbe25244a891838a86175a8c0c3c312a145fe16f88cea2d31abc03f9168a2fb1b2c0db8302a2f713a41e184daa2f301fc8b34fe386863f8a8bbc547005d45d607c8846a2e70204207841d099624aa8b8c79522df1fe4348516d8f2210da8b5c5d112a145a638f916782e2456a8b2c6c90d75458e3288554a2c30c942aa4103820611328afc5470a8a00ba89ac7c910010a4e20e84da851b0a3414941b589be44d20d4c1b5035202d28aec2dd22b70564423515983a2455e08282aaa2ab1aec89dc5d92275454e13e8240a2a3020426e84e509d624ac89a8906a29f1c9c3595073a0e61a428a6c2dd229708ac4475149838e08ca8a3c5eb0bea25444a49145810244e28a1c24303aa21c28a0c7f30fa944fe0cd8302a27b1fcc348513b810217bc2f3894912a244e629a85d0a26f1b2c35d51358826132a008d0530022080a899c31107360de2870c19f21c20212898c3c906263eba3b8c6f50ee144be0b18084a25b096c17882e8a25715242eb512984b60bc4893c7050eba0ba2892c4ef0301448e01c838906c642b68568072a243448478083951ded44861c4838f1df5143e287842309b5447e2fc83e089ab13547bd511d8a92188288dc4b90a5b14b435b8526a233021487081a0a22f3ed47ee81bea22b034c7d0c04b1f41444e0c482b30219444621184e50a0a136a887c31108f2436a866c0bd007e022236dc6db040516562a890cc8b1f163c2ca8664a21b0c7418d8664a21713b41ec510985fa1aea883c2f90d75441620984c48e73070482587390401440e14d86c9060544061ce837aa1ff0fa43be50fd80660e4c87850fb8be243e631e86baa1ef18f434e85c4a1eb150c2b350f384ce0a5a878d0d900e543be2f886baa1db13c435d50eb8be23e4a24cc4990836409a874c30906c1439e30880b4a1cb036c08f50e38342021c870c6f50e55437e7e78350a137426c20350dda0be068286dc3fd06f143562af866481d3435407450d98dd21bd404350d78c4e16fa86ac7110e1141163be9044a1a710cc075503ba0760682868c6eb00e942f61ff831106f542ce06083971f35429e2f087baa13f17ac35d509d9f8a156a84cc5f51f25425e2b28350a0830c441a84fd989da06fa7e7c317062a19927e6c235012d3e6e31483eb08113dde03f90b29eeb017c84b4f6b80d23f3238bc1830e2d11fe23f848090230c647e7480d81f63e6a405c0c3214d20161f4840c802b096c00a48039ede2f223ffc18321791ff60c1909c8feb060c82047ed80fe427a3f3c3971fb101d602d807480e3016c038407380b601ca03bc05b00ed156633485588ab719a42ad420180be0802044c07f01110d8e0308362810b01fc04243b781020eda1b0c06106c10d960308364840b017c102420380be080a087c05d021d044602e8110821b017408643b581020ed2043c07f010d10e63358438887b19ac21e443b8cd610ea21bc66b086d1a4e33386928d2b199c34a44358cd610d23eecf771ee91f5e16c8f6a8abb19a42ae45558cd215522abc6690aad1f363fa87cc8f3b1fd43ce47438fea1d0a3e0c7f50f811eee40288028e9320143a4471f900a1c7a369c7ed0da51cde3f687368e1b1fb4386477d8ffa4262367c7fd0d9d1d9e3fe877c8ecb1d9c3b247518ece1d42393c7670e4d1ebe3dd87ae8f3f1eec3cf47958f761e523bdc7bb0ef51c963dd87248fa31f9c3eb47cf8fce1f3a3e1c7e70f851f2640887d08f73)) (q (ReplayFast.packedGroup 6 0x49060328063037a051a91fc7f10f7e155291ec41b24771a2c3325239865648de29a8554a46b1f4c2e5523387860f8290cc541243145fe2f085ff0a6a45fc2e552318bfa14ec2e5522f866a0d1c017522d8bca0b640ea8279048948ae25791a8a4530c04137862ea44f12f42df52258c1615da3f1c7c10fc5488e0fc8ec8a4431a0490fc6c50d4948762fa8350a43713b4365909ea43316ac2b3521783aa15728f8c2d10d8a47c290ac6810d49484e25091eca42306f418348cf8d960b44467520f8cae0ab4906c0e50875482e3ca8434a41317bc35d520789ea0f7a902c7bb0fe21a52901c4ab088d4806275849722f141d63339074a3ff14d42ab51fd882610da2bec57d0cc947ee40386e30c591f963f28806a3f3201c3e18554a3ef1f442e65135a26a173283cc6cb20f147d67d18306a3e700cc03990890fd947c60d88302a3df1b9421b51ed8d061a9a8f5c6e3100d45b68b686dea2ab455421a51e98cce41ca8f3c269039608328f2c6510cae11828f1c1cf0cc947860e2820ca3bf017c0e086cea2030c4488051dd81aa0bdc14b51db87e20c3c2b98364a3b302041f7877ca3af097c8eac18d20a5474e07d82aca3a3171c11951cf81aa47360c980b4a3973c5c1c98f28a3930ffc1bf51c78bc225428e2c55d23873e3434951c1884a11dc18e8664a36b01948da500589de125c20d90048ab714d42ad51bf80ae437a8dec62f23731b8c3fb50ada15a0d82835d06b098d1e9624a87a50de146d60348484a1a7010c86951af8da21ba2380c05d0e01461602b802ea2d7152c8b3c6890cc9453605380a50c41451e0ca80e1023d4516234903d87fa0dfa438c3f710e10a860c1903d02210a6615080a50531450e27a8095030144fe301862e9fc3203c35f495785ae25224a9c4bb1fb925462998556929306f43628302925715dc483c7b90f79233e0de830291531b1435d488f89d61aea423c4eb226d141e2758446836f1a142d986c10d4905b603f850712ae46d4423892b036e1f6c393888f05b6233c36282d3054e039489f816c911f06dc45487d8836f06dc357888e836f06dc454c725228906de49588a9120e19ac0db888f101106de8a3850712ae02048a181b7229a3f8436089530f2e17844a891b912913f8628389571fc21aaa8a6c50712ae16dc2dc89490bc2254a8a2c92b236a211c283895700fe40368068170a287141c8d7895692771b148a148a98a0e255c25a88a909e2459c8c28948915324ac4478809228e1d3c040864d115245aa447d1b5108e141c4ab82db05ba4534467888f12a20b4c8a282a503ce2522495d1b5108e141c4ab84e309c2241c49d892b095a107481381b69153453403f86690cd625244838543115207440f38243111d22a62838957055615a42b685b7088622a28a6d1b5229a211a8ddc4ef235546e62a1833f0acd451e2ec9146a36b03dc283900b12ad459e0db850712ae459c1a185b72363111c3318566a30b17848c28952a35f12ec49d51ad883a409a8d3c41d088d4616283895723031b0487751738bce1aea0dbc50712ae46e40db48ef8d061992438c31906f506de49d850712ae23bc447887105ba0b6442388cf036e450e1698302922f17dc35d48efa35a3ea2438c8ef235a22a4283895710e2252433485e52286241c8d8832b1fc2455448b5143888e45cc3d6874d22853f8628382d512ad21c68d6850712ae01fc7f086a30b66254c43885e304f609043a387c9234d3f8647791ad115219847f086bb088e459c48387d10cd646c4403517f8aaa45d63e087d4915322a444785f9127646b48d748a9915245d44838fe1230245fa7f0d1ad0a0e255c2ec85e32369245e7f086a70d06245a8bfc32511de141c4ab91852376122c8bf51bb91de22a407291ad127619ac8d891550879461628391b912ad45d62838957088a0d248ba8949230a46e6361893aa30b17948c291438bca01fc8a151858e8e1f248c251b78bde19228bac2dd22e946d64a991b38d821aea8aec8070dc618ca454c93b235a141c4ab86c311521aea8aac795101122a647788a9120e46b40409155036a24ac8d8866b0bb217e48a3888f0fa2457440351b18d5a46bc2f591470bea25443ea89490a6a1f041958554a35f141c4ab91ab8d861aea8aac50712ae1b0c4548907235a19ac3d687d1235624ac8aa86ad230b451c35d51558f5a1f443d7850712ae1b0c040915512a61e5c35d89510bb217b48c28808a2ab141c4ab86c322a946ae3d687d1235a46ac19591a7129146ae26f87ab0f22141c8d58956a35b13b449d51ab9fc245fe48b86831f030b5435348a989e21124330850712ae24ec3618f810d4e22a416b917ea353139c20e8448a2b70f0c88845078a0e452e3f8906e8a0f452c4a490350a0e25448a8c5dd2289141e283893b0d8e1ea48a8903522a9141e3d4850722a224ea283c507127514263c787bf0aaa195c21a4507a29625244a985e1206a1ea43df85090102451c8ad890722e611342248325092e155448b85310cae133449583c30bae136c13585070c4545ce040840f083a106c4958917099b13e4266515b8f5202040da892b0786466404087a9036a24ac8888917091a10443c7843509c6456a8a5c509010241bc3f887ef0e921e3c3d49035101e24ec8a89167229646a43638953235624ac8b989070f2e25448c7840f0846) (q (ReplayFast.packedGroup 6 0x105c03480631c1e3aa447e849125323cee6c68f3b07263d3a94cc06900c604f46b7929325514a36450925d8d160b0a8f2c06900c604f46b74e0f882e3aa40fe894500d2018c47e849123ca383c68651e5870601a4033813d1d7e3c8c84b925d10c93f2e95b88649d5303fc20b4e0f9b1a3c7c6f2c2a3253a1582686c06900ce3b549468ed28ac33aa41cb8ea688333d441cb8f54882f158403480631a0a38147048df9072e381c3508419128a20941c980c31236019c6f680591a1a3f2c1a48911082e24d2686c06900c63414704891b00ce37b41c19097253a379a20cc56100d2018c6828e051c120e5c70380c31236019c6f68383004e006c257909706a234346f344178ce61a443f887ef0f7e1e648f284610ab2105c20c8037038246bc82545618ac20e347088561071a3794707838307120e3c1c68e0125323832955c2b311414a6605680a9255637a494c9096a557019c6f7929d842a21926f2c3830ac20e241c7838d00ce009c00d8e0f1bde380470685211bca02fc257909706a237a4686c5532555342e8d4851a8ac3018c6868561253a2094228806719fe019467c8d0100b234241f3838b1a16050467d80c705414a760328063253a128c0a352cb80c6019c12f8cfea53b148490b456180c634042b08cfb0282485e685838b1a1115860318d0d00ca0e0c0cd8147253a147428f84af1a12246c90b85610d754a76031929d1a194b263ba904f1fa2414c007810ea58f14d42ee8556a58b15042b452c380ce018c6aa813d1a954b06331865f090535a66b48d588ef71dec3fc52bf827a35ca95ec5c50b8615042b652bb8156028431d85c50bee0a6a95cc5330aa94ade75682151db5168e0348e048b3f168c32f859ea56b13c48bc52b39e3a4ac61c48f14a55700dc9555097804e006c84b52a980d23c7274fd25d1d3e00dc82581c125514abe2b2824f03d93f2e056806500c612747a9814723523f2a956c3d50d754aae0e0821520964aa6374873503b54a9e37392a58e22444a951c66f0d7d4a861e185d685430acc12f82a0a53f114428c529b89ae145a8cfc5f9233d4a6624e8518a5030c3c1da527b8d7649ce054802309ea13a40af482180c601fc0408ce9079e35c233ec26104b235ec31c8d5c83fb49cc93c81fd104219f41c186a100d2018c013801b096a12a448892810b5a16cc93d528190ca230c05580a100d2018c4a0829f050235741c68ee8a4f724e41a8835d24c74a4c6b7521f80c635e290bc0631a1d3fbe28c8d389b5301940318d249a07018c69d48ed927249f49314821a4e619f46d49279015a02a425485188cfb07f493c82d524e2208493d867c904312f493c41fd85a649e425a86c503fa1a949408f348cfb12f444c435f8bde159a0fed27103fa49e425480ad0152019c90f929883fb07f40729279097a0d7c33e47938bca485a33ed2790912239447e8935128212a419585ad122224e4208867d1fde10e21afc027003649cc93c81fd097a0d44072848900c6239447e893509520cac2f08911082210e43c9878d0f861e642aa91e5071a35b20fed279097a07f493c9273004e006c472891b06a216a42548069122224e41ae8df883fb340c93c84bd24e601a4013801b03fa16a41a8929311c907f693c8d03006a4a6c03284a9097a49cc061806900b24a747908e39071a0364410807311c223b4373835f0d9e07f494b8898a53b02b40548518a53749e425480ad0152019c94cc5191d8d49de0c1877c9a0749e405680a900c612a493b491b80d2246c1c683931bfd246e03480631a0a0e146814915923616b448a5293871a0e4c789521fa52621922b0c027003615841a84f598d0a0b3490f4da980d2018c7ac838d1b513d4e03480631b460e347a941ffa0961b9c0ff877ca507104421a527990ca4a6416986c50d4e1a0494b928324f14a66032806305aa05340a580f71f594a5e34282c924c949e603392791d8d4a5614082f4a52716a494151238612448a948c06900ce018c6a7928f9d160864759528d80d2019c031838b072e353a746c06700c6354c74682191d694a2e472848b12214a2644b828111554a1e10982151acd4a1603282b31c994a0e45081f912714a0605680a90d06146293fc573042621ba93ec8a1127207e4432527385aa49cc93c8f2a922b245444e81f910c149e605680a900d2019428c85170d06108c24152778a3235da939d2730d4202b405484a90a323caa939c2d524e2228493b80a9015a12a428c84bd24e649d493c927b06ba244293dc2df116549e616f88cca4ef02b4055806900ce1a0435285a10b461b0488e52758d8a0c0c09b900aa4e701a4790527180ce019415d4d69842635a2937c247052d49b603380631b3e3b7c10a8eaea4d7019c0318d4b1d6208647445269842e0854749526783ce0a92932c06700ca0b02931c06900ce0d7476b526180d2019c92fc5410b41497603480631ade085474f525b80d2018c6b782171dd149666b585731ac11d563768775071a1d52896c18522593dd612c8f74a4af0c241c38360a1a3101c8688786a4ab0084013802d1ee6112a929c3ff06f5399673582171cc9494630b85490b35493e05380a50c491c1602e818b0e0949360668175012d492e212924986421992323c0a10626015401746438c861ad4323524789d20eec2875245819601f2921c7d10f59) (ReplayFast.packedGroup 6 0x8d42b281ec99bb018c6844405882e34141f981ff05f2018c1c68d0f19f6018c66e856519fa4b2c0328cf90316016420286e1018e36b2370c6e1081510162028cfe99bb01fc0408cdd079e341a67fc06300ce33fc0e092cb00ca33e40c5805920a61cf468882b30409344631380ad0156018c2b886030c46344267dcd05071a07fc0318d0f05f21a8420b83f30706380c03192cb00ca33e40c58059028233ec063840b0f0647643be8d0700fe0f3c66e4dad828233ea682c1ff05f2105c0348df91c0a01a40318d051c1237ec35080651bc2062c1f480c300ce37b41c180591b5a414c38387370f16379c2058e038c4e17126f3c5530aca379c01b82150382076a100c1c1040137ee033806904be37b26d6c06900fe02046d683cf1c0537e60ff8de5827a0be2696c6030ae9340627c892283ff0be4034806303fe110c6808df9071a37ea0ffc06305f2105c1c1806700ca01646f283f31a5a37ec6b98e351d86062c22d8f2d212e04dc7508e71006e085405f80710dce1dbc38881110ffa003c00b81ff06c934b620b8de500c60be41c68d01026e34b40638063026e34b40328d1b08b620841f9806300ca346c0338d4b00b20a826f2c2f900d237e478e813700c601a46b78e9f1cdd1c163828d6f072a3c4a382c38f070e35b2222c6730d210be617c841709ee01a42948e070a4e11148198de51a19111627b8527236a0e0c031870525160e3c1c58453070e23dc2228d7e8e0b13dc8da806700ca4b541c68edb1c9a0a8c22d8ead042a2182293c1350a590be620b84f7236a019c032806305f214a47038e0d1c1e0fcc2938d671b36348c6aa80c904b2116c41182a30e0a351481b81c104260acc10045279c1e13dc8da84530a4d383e034806309ee46d40328d8d1a3e1154293c5271221383629484f7236a01a40328e0f1a1a3d3c1cb8e431dfe11547064f4f80d2343427b80651e9e3c0472283e9042e096415185610a4e04d473e88250e2d149e09a85269c1f13dc8da806700ca0e3c1c68edb1c9a383c78452178182085c12c877d0e021b9c00280709c1f116c706c21710c10be617c8e0780d2383c7068e07072e3812706c38f071a3832707c06900c6485c68242f985f214a603492c30a520e3c1c68f288a533c7c1cb8f1c85f3105c03480630a520be48fe863d10ee10646c8487780c610f443b838b1b3d14a627b86bb026a14a47078e838be247f221ec38f0879383e1c18063259a3a0c96a838b05ae4aec70752d589ee46d403280631a46116c4884e8387e613dc8da806700ca01641c6838f1d063b6c72680bf08b64b4641182a0a59b0e0c034903308320b5c95d503389ee46d4034806500c6363468f84551221383e1c78d9e90ef018c6d2443d871a3d8a20bc43d09da21dc9688417087a383c819838f071a4b3479452d1882e10f47078877206601a496a839725a23c7296ac06925a23c7a8f2c26f042e4a42819c6cb0d8e40cc8f2806923fa4b4e77f83971e01479636386cb071a0e3c8fe8f08a067019c819838d071e3b6c7b080650a463a0c72687f585661fd2819cd0d04b2085c69b80c1216134de03480651c8a0e5c72148779c1e10f420b806900ca018c8f292c310ee34346c58d1f054635040e092d10d961b1c29191fd1a623584063821305e240cc20188d490ef4b0c03191e510ee366c1f384ed05463514966806700c635540e080651a461b2c363852323fa34dc6b380c7042640ce12c818300b20acc1788201103e40ca43bd2c300c6479403380650716354c69084570546350c96886cb0d8e1b0c29191fd1a6a35941098877018a0164337906f0fde203c35f83f505e2207c15052d189da4b3609a852ea58701a40318d6f1aea0e2c6b952bf8be61aea95bc259038208e47bb808906b61bdc39e8202a557084c7ba52a98306068a8f2c06900c6368c6c7838b1b39383e707841700c6479409e8d76a3fb02ac050829ea3cb105c21e8e0f23ca0e0c031851d0a3e47f41c2813d095e3aa46b651fd9c1e018c95f8416a3cb383c8f284169e2b137c8fe4e0f882e383c1c983252551383e21e8417070601a4707851d0a3e04f42578ea91e293a7e013801b07060d442a980bf00d2019c1c68f231d7e425c74f4f15a5263c5290ec02700364872867ce71071a39ba795ce77071a39e2707c0691c1e04f47904e0f871a383a754c0270036433c1a84e0f827a3caa21ec41703fa25147078ea909124aac49c835d0ce2244434887f10f1e4adc1c48489093a23f421e84e301ee210295bcea9082e04f40fe8945255624e475484890ce21a443f7880f1c1e019c0318d4b0ae61afa955cea90912383c0fe8825082e0e0c032806300b2009c00d92ab256e4b3409e84432586346c25f813706a2114469685a7128235cc20283e705414b3620b8e0f1d524aac03192cd259f35b41c28d72a59b105c09e8ea8a56f4aac031813d1af14aae1c692ab027a3cb2955c38d0706019c955813d0886425c4328ec3042a3a82955c38d255301a409e92b29d533aa49544fe18d223f843f752a99c1e07f44a2806311fa124495492ab1b020e146cd52ab80ce07f44a288fd0922018c9548d5500ca348c7078069064a1a543f8878f0872103c22c891109061a2c95552a983fa251447e84911c1e0e0c1c692a91ec63f2e03390971f954aa61c49299871a3cfa707c1fd128a)))) (q (q (ReplayFast.packedGroup 6 0x2fc01a838300d2019c032839303421cb4375870d00e21c6c40c8f911c4a3b343cf8ed6903301a40328ef71e0638ac3cfd09701b210bc075428580d2019c92d8ebe828b33b414282b5072e05140ce81ff017e00d41c1879f01b2060c81d479f80d201947228e470d4213d420b4285828a067415a81ff00d2019c0328ed31c86036414282eb056641fa142c0e5015602848a18296828b06740ff80e500ca018c0a2814710320ad405f838301520164011815f050a20e412f88410f3e061c1f49044907301a40338ed709d21c5e3508416850b01940348e4300ce3b4c05f80ab01420a148258ea7048e0b4414b4285830602fc86e419d856a07fc05f80a100d2019400d816102c606747218dd70306025c124806500d2390c0338ed3109a3bfa0cec1ff02c6058415a80bf00d20e0c050806700ca016400d8393072e1c5c7198e251b6238f47228e47012e0f5435083cf046a105c7208e2b04be02041f28f91042e1b9c377877d0dba067414247178046058405481ff056a0e4c0af816300d20e0c03388391a1a3afc6df8ecd1dae1a842748417079e3acc768808107ca23dc38d8e8b04b61c5a41cc18303fe02a40b08023056a057c1cb8163017e01a41c188391b96376c6ec86a109d2105c6e2884d84be428a41ec4e907bd20e615a81ff0142006c04b8249030602fc034825f1a0220f4426883907ca3d2a680c25f03060e4c05f8069079e428c77b484d84be028400d80970bf202a4011815f09d2060c1cb80bf00d21aec41e883907d20fac1f284031e923d347a3851f0c6e250241ec08121463bf241cc183017e00d402c877d0dce01c447b871a8f3f122425784a3097620e441e884d082219cc230879f22dd33b60ff80e51987019403181448ebf42247c846d582c61b543fc471ba3ca01a4948845d842a3a5217dc0ab0142441c14b42b580d2018c0ff8d6f056a0bec6c6845d1a62330c6c5806300d2019468f818301b2043c38a872d0e361d7c05480a10046006c06381a102c2058c676809702be13b42fc84c10d76147c6c783e90a05330e031806900ca347c0ff8d6f056a1174698818301b2043c38a872d1b16031c0d0816102c633b4063806300d2019468f818301b2043c38c86dd1fa2019c6a780a100b2006c04b8cc30492100c6b0882504b2027a661c0a10036025c11a806700d2018c6a788f7049235046b0821304b2031414347f982c61fe247bc0a1003620ae1258096905300ec3fcc0bb010d1176034806305f605046c642fb80c601a41c180a90142122422e842f086612446be88290ff20bec27681bf05ae251217dd21d0d760bec7d685230d8646d448f482987061174217806900c610cc6be921d0922019468f80d909ea20a441580e5030120ae24486bb105613dc8da81b3251520ae03480631b1e148c93c894490530e0c00d84f5243a019c03480631a9e019468f83cf012a36246c580810fce0f9467d8d6104b203243808183249a34c222ec06300d2019424480e50152008c1cc845d19da057c0ba81468ff3018c032848901ca051a22ec03b00c601a40328d1f01b2019c6a780a90046057c0b080eb254a1c221ccc48900d201948d488f7090a141447e42b583fe018c03480651a3e03941c184510732362c15a8d8d08aa0e446c78d7d08ba13b407280ad01521aec685921c88bb01940318523028d0ad6244806300d20e646b784af0976050422e84ed056911760ff806300d235bc1cc814111da362c69880c700ca347c0c184bb091203640338d4f0a3e363c22e83e90ff20684396871522251fe61cc86cb00c601a40328d1f0306362c0338d4f198607fc05580a102ce05943fc829f1ac11fe606382590ff218ac83982f111b11fe602c88290dc10ad60ff806300d20e6469883830142006c29586bb09ee48746be82b502c2058c67685f9012d0ad60ff804300c601a46c580c700ca347c0c180d900ce353c661805903421cb4386871501d61ffc208832705620ad4230879b0f3e19743fc81c30d2a20ac36948ed8d8e13b4877477b82c6438a34dc567096b198c226439980c601a46b780651a3e34446c68383004e006c1cc86a10d3612d41678d0706a24984476439980c601a40ff80651a3e34446c6877b08ba11440728383097e25141cc832509e2113420e8d008ef701a40318451015a02a428c8d8e87331a443bd83989a23115424781fd1289343e31b86ba9a1301a40318d2f1a6a0e146984d0780d2018c6c88d85070a367a675ccef070a33aa202cd5f070a359217cc63b1f3d07fe20281ff00d2018c17c92cf1add246e03280631a3a0e1469042f983fe101417c813d00c6246c6844d059a9a0e146a94cfd89ea11322d1d0dd00e1101667e8393080a34146f285a29a0b33f41c981ff00d24aca67fc239011133f620281ff05f201a4789813d1bfd33e62a08566880b0e340ff806925660be40ff8389071a04f470041ff83fe0be409e840499bb019c0318d53018e34a220bd2bb19f510162028d05082e019466e845b1bc5337620284171a0a0fcc0ff82f900ce019466e8e111bc637bc0c58cf91b5e0f541e783d71c1633ec6fa808100b2485a67dd10721f247f267cc3830d4200cc05c8cf91bea4aec939910700ce37bc05580a100b247f414b8639046a384c1308f7699f302e401980671bde016400d8025042e096495b8f771bd2) (ReplayFast.packedGroup 6 0xf5c1e78cfb1d0239a4040830f235e3e4204cc1c1042a01fc05c904b0dce1c4482491df021e0d5c04c8202828b13b425d84af07060e241c68141028a0b4417b838d0142006c17c8e8505fa05840b18ddf0492025a17ec183017e00d405585a3034249b4395907b0dea1fe46ef42f98706105a17bc0350142019c013801b1cd23c2c77c8eb5017e060c1a890970aa63a5c10a904b0382168c374816102c61cd46e38fcd03b10516257838d07120e0c0a282b584de019c10b8edf1d1a425c7674145818212bc1c68389006a03641c180710dce1c440ce81451e823d9414ed21d04a10516060803500e21ba481c86e7094612bc1c68389028203641c1806700b20514076881b10c23b3c73c835904b249da0a2c0c1006a01c437390490e220364033829d071a0e247678e791d4a09640a2429d81b2030401a80710dce1c440ce838d0706019c90e91131dba094628f86ba828b1ff40e0835d0405044e0ff80d903f6001c072838300ce01940318113071e00d41c4838d028a21dc76d8f3f09da051c1288f0901823e4410b82590dd240e40768ead250a1ce2128c0ab04a10a1e8da8910828b07fc0898007071a0e241c780e5070621dc79f81451f9601940348485015a02a414e4145800e044c1c6838f07123cfc0338edb10ee07fc0728383015a02a4488845b1ec2144c8d49097253a3ab2089c00703fe03940898457050e0514488429da352145a143c00702260e1c1c580631afe019c6a9887703fe115c0fd80e5070602ac2768287053a1b0c29782b524820b3c45e891510c2189c1408f9f1ac90ad603380631aa602b405580270036480484b83511a8616cc2d48f9f0c46359493f8da0853b13b403180e500d2019448f8147090a48042918ea8850f001c08981ff08ae0394248839901ca02a403280630046051c0d9815e84a70b7c44e414580d2019424292b509ee07f447e84911289044e0ff80e500ca018c0a381fb000e07fc03188771b360e141f38d8104a605142768287053a044c06c806300b21b6403f808119e20f3c6ca429d80c602ac0648d6704a30be467d41138706018c0038d9b070a36040a284ed03fe039405680a903163d4c1288112850f018c03382b31aa9051603181ff01ca07ec06c800710ee366c1f38385028a3602129c06700c63554055825904c2359c8498da6828b018c05480a1050e06fc14e80671aaa016412f82b30312094c36c80c91ace051467d429d80fe05d4678428780ce018c6aa805905ee359c12c80c90566062436c82cb1039094e1c1806700ca1ae490e8449114219841614251a43a46a48bc851a8227001c0318d9b07ce21dc0338d5503fe03640fd86bb19f6148c6b391b51b460964064818b08b6208c08941fb800e07fc0328063003600941288d1b01b235cc1c283e7243e35b4129818b08b60a1c6ae81fb0076010467492af1a7d07ee15a806304a20e0c0ff80651a3603642948d73000e0f9c1c28d6d04a6062c22d82871aba07ec38986f519da487c0338d4b0156028402c82fd243a425c69f81c10da20c3c6b883cb079e442467480bd01121c0411a867d05390bf603180651a36019c6a5849d05760acc44e42b584a2018c0038d73070a20846b6428780c6019468d80671a96096406488210e01094e676825100c614a403380651aee1484143806300ca346c03382b31a9507ee128806303fe019468d80d900ce444c6a5410d807601fc06c81830ff202ec37b86f30e2a1b4c3be81fb02190946003838d1e5a09440608007071a3bb412880b9000e0e3403492b31b9e0f5487d8069000e0e3495982510172373c05f90cf0156028414f829b05fa094c9564251800e0e340ff838300d2019c00d8025056a14a49598ec31e5a412c7c88ea11dda425c2b2844103da094487b86ba856b1b9c3888007071a07fc03380651c6a206476141db80ca052a0cec18b08b6043a003c19d056a07fc03280691c66036400381db1e3a030c2b085211e42062c1f4806500d238cc0338ebf00b20aec12f82b3103a1b622b0c19d00d2019471980671d7e0acc143c2bb1141076e0ff8065033a018c072814a833b001c15a80690c762134969884d07061e7c0ff82b5006a01a4013801b018234dc06c819d1072343410b82591f221b9c37486ef209240e439a86dd01da15840e082030ae20a1c1a8855303b50a1e050801b085e0d240758161012e08d486b8286907301a420c419d9a6e036403480671072067476b48399a6e03640608035070601a46868f910dce1ba438886f5207203b441c8dd7072e376241cccff107103b684b842f01d921360a08006810b08e4042483980d2019470f881981b2444a3cfc007056a18ec034806700ca050489080c110320e5471e879f1d992066060806900ce01947228ed50f3f085c12c90b08c7718ec17b8e828e373cf41c98f508c770bdc0a28cfb00d2050420c41458152028427a8fd8800f0ad40ff8069028a39bc38d8e67000e18ec12980691cfe33ec1ea879e8c7701a405580a10036025c27a8e7f19f618ec14d479f9cee0e4c73d400780d236dc05c80651c3203640338e61015602840c4825f0566444c0038719042a1d7472d82e905d649ba38dc1ff00d201940a28e1901b2019c73082b5033b4a9c7c84145833a05140c282b503fe02fc01a806900ce1c6c7698eff042e168a38dc2b503fe)) (q (ReplayFast.packedGroup 6 0x62038d21d07bd006608984af093a0ad2008c00703fe07ec0898011008603b404e83e7070605040338063003233746a88ce51ab202041ea86a100e2105c6a4407180c6019c0a08d2903060364038825b0e0101c61c183d500c6019c05680a908a2116c6ab829d0a3100660ff800703f6044c008804301da02741c1814101b2018c02c810d095e13b490e80711a66340c00c8081061e425c67d835d1a4e34ac02081c10426096436d40718706010c089810d095e07fc00381fb002203b404e921d09da128c1f3806305420d741aa845b08be116412f82f700e202041288d9680e3031c0c183e701b2018c02c8071028a1b64370877f03460684158862b0c520bcc14081671eea070c17d8cc50fd10bee1da83b7098e490c2e642f783fe001c0fd81130022010c076809d018e060c1f380d900b20bdc04090ae85ef018c6b18cfb1b310a86063805925a1043600381ff03f6044c008804301da02741f3814100b20434228849d0032031c41282a080330e0c1f380d9015a02ac03180591a66340c040830f212e349c02081c100321de439f91db06ca0edc69e85710b8e1892086c10d056b044c0fd81410022001c03180ad0152244422d8fee821b001c0ff81fb0226004402180ed013a209406c805904be031c0c183e7215d02760a0806700c601640868d531a6a00ec03f80d9030602ec04e87f8821b0e0c0a080631a6a33bc1ea810d1aca1c5c6cf429d895e0a72086c18300c6364c1f6808100ce354c06c8059018a096485740ed8226010c00881fb028207fc06c800700ce018c02c83cb079a0f3c0769107056a0bdc17d8d531a6a060c0b180bb1052027637b86f50e2a01c4087809d06aa043217dc1ff0076004408981fb028202f467d8d0303061dea17bc011022607ec0a0800700ce018c02c8cef19c233941f380c7030633d48fe86270c721b841308cf6856b018c03f8cfb19e903b602183cf0706044c008806700c603b403f8ce519ce33d441284af212e338c109881a81db010c1e783cb022600440fd8141000e07fc07280a900c6008c15a8d351a5633841f38d03019203b40c58d3909ae06040af40ed8076018c0338d2904b203641c1805900e23ddc81c823901da349a15ac043079e00440ff80d9000e02a4033806300b2008c0c181f519de339467383e7018e096404c814508b606846798161049f135c0af41f5830607fc0f8c03b01761dea04cc183018a1c02038c71300e21bfa021c0070022018c0218405022607ec0ff80990282342406c911305661c643ae912c828b1cb439487150efa01c61ac810e8087004408981fb0282001c0ff838300c6342468381830d424aec021807123fa4af411a82eb049e33ac01d816301764382021c00700c600440ff81fb0226341c31c81f107ea026435081411a12060c06c8383008635fc0638417028a13b4412414584c201648574043800e018c00881ff03f6044c683863903e20fd404c85730d4209bc06c8383070a0c2420b81450b4e07d4021845b033a3f4c1b24043800e0e14008811300c6367428e804310d60cac278885c83eb018c03f808119de0f446c9404383fe001c0088059008625120f8cda1070a361a0a2c007002207fc0fd81130132341c35081411a12060c031826f01b201641fa857304c2209c4378955008635fc06387011272116c28e8d8280870364184804320de1fdc3a2822103821b5c7e891128133019c0318d0480e302ac050829a8023001c1c6838903fe00d408981fb028203641c180ad0152019c0a2927305ee02fc04c80111dbe3b3c35081f100e2105c75a8e8d056a03b424e87090e22067428c8edc83e30e341c480671d9e036405680a90dce1c443b3819d0ffa3b74228835506b20f3c2898ed901d713041da4011817e0e0c1c4838d00b2004407581f10d420bec0fa84171df10bee825839883eb07c402c8011071a00d406c86e70e221ff41aa83d7079e33ec7838e970102477a0f8c0bf071a0e2401a80d900b23d049368eaf00e2070437386e90e220f3c3fe8f5d06aa020436840eb80b200441c4838d01d63d041eb8f0b049e0bea008c183017e03647c8821704b21b9c375871120921ff41ae8359002103ae0c180bf07060e241c680d900b21a8407584171df23e4410b82590dce1bac40d90530e220d643fe40eb817e0e0c1c6803501b2016407683d70e121c3c67d87110dda0f3c0388f911e0e0204075409987060e241c6803501b2019c04c81f11baa37046ef80ed0d421c3c37684171f22371a0f8c38d071203641c1806703e23b7c17e8ece83e3058c03f80bf006a036402c835700e203a4075c183017e00d406c87ff0ffa07d40f8835506b2411a04cc0bf071a00d406c806700b211040758edf01323aba220c0bf071a02b405480671b8236ec82586e70e2206743fe929f1bb903ae35080bf07060e3401a80d902c6110429080710dce1ba438890390ffa03ac228842f097d148620b8e8c88831a8405f8383071a00d406c805901320d5c7c88399882e3a5a1abc163006a0364385409980fe026217bc38307120e3401a80d900d2019c02c8f2b1cc63a1417b8db900fe02e417e8e5d0133070404c904b06aa46ba17ec0b9006a006c012856501da07b438682350dee1fb217bc0671cc600d417b8e5d01da0f5c3878cfb0dda3e4473442f780ce398c01a80590382) (q (ReplayFast.packedGroup 6 0x1eea3e2c7c5246d376e19587390f8b482c3e24dcf89c6373a6ecc4f52041375e10585a49bab137c63f4dcf89be27926e5c05706a1371e3d481b49b8b182c33b86be9b83104c6c74dbf83aa3e3a6ddc66f05b241ca6dcc2d9101136de36085b90d5536ce06680969b63177c55d4daf87f618fa6d6c4ed0a4936a68a085ca8f731ee43f74da38f9e15d26d0c5330ce23e3a6cec56f0ad20d348bb4d99a11e19226cbd0950c91365634482c09b2712a48624d8f8cd645526c6c0cf0c8536262d686a49b0f066c17a4d838b5e1c3a6b8c5af0c7d35be33886929ac70c7c9244d578d8216cc31f4d53891a317a6a8c53b0c16172a6a6c0071131352624890729a873e3434a4d3d8a82169c2b44d3987f6191269bc6870b3534d6209841118b134ce24689d89a6312346314d2f800e2392696c5350bba34ae7e285569a530c7c0718fc9079134760518d1c9a4f1a042d24d23814e0f22690c6870b49347e27c84c49a3b057c053802b0791040e278834b0205346e2478c6291e7001c4794d19800e22ca68bc5e1240919762ed918a804f009c32e4d15884a00ba689c5dd2271344633a86929a1b069c05a465d815a0f22326c53b0ce2197467c447d8d0611f230dc61b0c9a193c2e892430995186e400918b0f4e186a685cced1a13461c40a4d07884e00ba682c4911809340e19f92189a030afc67fc19501c2057a67dc48d20e533e63f8869299ef19bc8c487d499eb492c1e44cf3864a10ea673c5a90a82339a678c5a919f133be81a87e10c5933b633b86030d7d33ae8e3862f042615da671cce318a133a634184a508f9339e340859a99cb2f643018bd299c7180c6254c158bfe182c60a4ce18bfe182c6514cdf8bfe182c6264cdd805e331621386649983472c6ba49558bba2f021e5c3cb029921062ee8535108124ae29d860b0ba5247e2ff8250923716942ce85b106f124561aa8c1891ef12dc29248dda2e210d243bc05707c521be1a083e290d70d34430c1e90ad921762da833f075d21361a683e29083174441cd1750aad20de2ed8cb6905319bc7c7482784d6190a411c007106d20868a08796903b001c46e47ff8cd21ffa40dc26b0c8120660c781be900b176c2ee8c9c8fff177429a918a8ff332fc2f08cb48fdb09ac31047e9818643423f3c0bb22311e7e2f5918e856b030c15a4085818a02123bdc6771a591d5606187548ebf017c8eb475d817e06821ccc67307311ce62ee92388e6713a4919471b817a021a38cc03b225d133620a84cc8e2f1b1c324470f8be21922385c0bd21f91bf60638804802b031400a46ef89d6480a0ffc3e503fd070e0cb81c28dbb065c12746db80761fe236cc4f5233d156e2ee855a8daf176c918467d81721fb231dc6c31f5518ae2f491828c4b1b0c909461d81ee4202022c045248913560cb84d48c37195c26545a38802158613580b48a530ff423491328a47148c44685e91121148e2fb85ed1295148625585248a3b071410544639f12090222fc7c10aad117633c86be88b340d4220c7e10c5d10f62538484883307542f28950882f0994108440b8dfa000c00990ac880b0e5c76f420f838a083a1eac5430bd215a21e8c63323721a5217bc5fb05ed0f363738072879743940a74399891a1044231436589d611221acc68b0d120df21abc38d0e350d5630185ff18250bf6069829e85f70bec6cf87e71b490bee21e841885f311c481442f78bc21574179c7e30c5d0ad61cb840c8543071c0f6429d8a9a00ba128c66f1fc107fe18583b483f7161492941f583963faa0ecd28f042e11720e1c3f92535069636082d50d4905962f5854f0782175a0a2c6c7257d044e30d80b30c3903b629991c70c0624aa04ec051012d01063388533247e1a4a008c8fd091a2442003c065000e0044020809d071e0e34726409d80ca018c691838b1a4101060328063002207ec0038041013a0504689409d871a01940a08e1a80830104032801103f6001c0ff838300ce03b401a838d013a49cc7138e511b661a8420b87f90ebe38b204ec11307aa0272089c0bf071a019405680a900ce016404e8e271ca20f5c1e78cfb1c9638b404083ed061e09647c886e70ece1df41da81870982145c72740ed83fe0044032806301da337c0b1819b00820394420810d89ea0602076c063002201940338d171982010424481fb000e07fc1c1809d1a420f541f38da90d42105c4a28d1904b2043442080ed02ca059c34a89410fe218ac3dd410d80c6004403280671a2e0e0c0fd8007008234846d486a1013a0f5420b8d1904b20f9c04a888901da250413d886481db209406380590c4e0614370408582c60212020c1ff000e07ec008809d01da01940318d211b521a841c184ed00ca018c013801b028212bc2518d1306a2425c2a98d1500820be468c404180c601940338d1703820f9c12c8213021a018c03280671a2e084c0e08041018e028400d86f30e521ccc3c187f903b2102c66f823504fa025c0b081a4821b4124101835d10c103b61c180070022027403281fb03fe02ac03380270036009401a838d1ca2389c0a08e1b017e12bc1a890970aa6388410a81c120961b9c37487670dea1cd43fc81d91b6608d41e78e4b07da0c3c8e883b6813b019448d8389071a38fa038c4f10899010e26f8413086900660e092aa802349cc07680430022020c1c1807103ea) (ReplayFast.packedGroup 6 0x177458b50cf85be2aba863c6c921d543163b386f2a16307447bb50afa3de1a52852c17707b508de2f286691fb208dc3f090a3a06a3fba7c6c1d51f1a1a526efc0f71bbe0aaa84bc5e50bba2b7a84ac6911f1b3e348ff50938d221fc4847c7bf0f1e47fc81c8436a117020c916508985b22a7a3dac09f0f6a140a83fc5dd05020bcc8ff50218a6a177440987bf0e9240d42ad82452042172a83dc2df16b93fce25e8ff2a0e7040482ec091021940ee0ea903a85af16e416b504b8b62431a824c5ff0d7e41748ff504589ea460281dc2790479362636086850592362281cc0e520ed40ce02990baa0530a04317483983a20a92252c4a50d5108de29a862f046e20e47f74b0b876609f416c86690d661d441228083100e1f0c2ad832507b52c2658485db0bbe1774585502181060c941d983daa03f1bfc3bf81fe9fdf14d42e64feb9f8a48da3e3c7510f8d118e13e84629fc31f8c3194fd9900e14d48fb4fd38a7619fc2fe8fcd83f215da728c33d1ca13f2e1fc85129f5b06d492185ca9f5700b42164f9f956e075451d4f91a21a0e02696c6691a593e2605385189b73177c6dc402782b2009a7bbc0f7055533ce26f8413055615b40728cf29eeb09e47c54f65884a3e5a7b0c27d04f628da7a4c2811561371e2f18dc69d4b0ecc1ec4e4586422f126e3c6031d49352613e827b1475196e3178f4d0fc1195627c8910804f009c190c2d120cd009e19084f5067e426442685f50cb61b342da83d9004e195232dc5b70ace15bc2a28f488cab213432d85ef1da215a40aa908a8643371c63f8e451b8e19541908c051a9230f27aec5e31ea709ec11f4edd8d924262722cdc7201e32a26e3c6551b8e39141908a7517f22bcc61685df09221a543fb86e321321b2464085ff1d4f09ec3174e459b8e403c6414df9884a19921e8c27b07a1371e32a83211b8e42643648b051bf22b6c52f8ea7187d38fe2ff8e4a9bf31b246fc8d4989be104c24886950fe21e3c6a484369bf32c145658a4f1d4e301a6e3d00f0caa213484c86c91c4a2c1c4a28cab1512196c7a985ff04f6170c3178edd1c1a1a1c33282d11f31352607290708cab403c19090990d9a19546208adb187a30b45cd86671eca177c16c85a7187638fc6fc4655a01e17d427a8655195231fc3378d05227a1a543d587f10f1e010c1928f608cab403c84c86cd0caa2fe45798c831eba177c2d38e4518f9195684c86cd09be19ac2fa84f51eee19bc6a48f530b4e195455c8b8b1786177c248913d0faa39a232ac41309be19ac7ba85df15962c04248901f0fe219346e38f4f0ca93dd626f866b1f1212447ba8aca9f1319bc26f91e9227a0b643ea8e691601352626f866b1186222447282d90bbe35227bbcb07179225142ef82d91ea620042d387c91cd232927bac2d923193d9640e8f529ec30f641d981b49ebb001c7a9c5f502aa213432d85670ad20ce47cb4f4f87660c941ec4f4da06a39a23f2c27d0fc93d2e16482a69e93078c7454f3f83d60aaa16bc4bd05ae3ed2795c28114313c8619280429e2748bc2b34f0b859e1aa2783c67717e13bf613e862e9ddb044c77a4edd8fc21f7c81a880f0d7e19442e64edb8bfe19ec35f4ed98f764292769c4231c793b462f791a29d9f071c73c456b8a8215aa69bc3711a6d33ee3398cfa9d9b17bc69e4eb589ee4a8a759c5ef0add3abe08d925c9d5b17fc3164ea98a82459a46ec4f71b89196e2a385451d09195632d865511b9213627a85f501222132753c5ff1d4b09ec7254ea184f608f274fc6870a2e11c420085a49d2f2d142488b349d2b137c5da4e3387760f623f5ce951c661faa745ce8b1d093a566108c41091e2f8a719c48d09222fb23f5cc090916319a190c34909e60c8420e87ea864338cc1904e8d8d6a159a719ce331fd13a2e055823286430c8484c90030d990c862f784f31fd20c848b481e303d60414694844c9d0b05540174e83835e060406581469d032cac59486d7164d39fe33a8673163d39ee05980a7053539e613182329cef17fc9514e698a76399e30585cc9cc3398464985df15f539862ed85e315f1389671285df0bb62c6272ec5a90d51396e2ef85db1559394627980f90966113a165c2cb0579117627c845c960b176c2ef8b049c9f17fc3f887ef206a203c3cb84c32545393627c92a29c9746f48374e478c0618b2722c53b0c16390e8378e418fe240d42e64e3fa0de46343f7880f0986371271ec5a10b3a38d61ff83789a0717d46814e3389e617d41a483210d76159c34e844f02ee0f8a716c4f90d7d0c8633183209a3f105468f47618e961d8417a819b0302020c1204e2b897a3eca713d055075d389665f85e3162d38161ae877a88fb106c23e4b099c0a178c2f08b089c0b32cc2f28b14864313c41a4844d0bea009c2a38321079203740588e0502bd388613c8a849c3f09e4843449b859e0af223ec49b08f9386e5b382df177d3866344854d0cc9384e0268e0f819e025a706c4f918cd382e27880911c0f0d2c1f14e0589e2040c017831307c605dc2264e0389f2317a700c325089937fe1928de09bf73e343484df999ee35426fac5ef0a82169c2b34def8d0e19926d8c5dd1b6137b61fd86429bd3139c20e8de780ae014c2264d578bde355a6f2c6850cc9378e61684e1139537862ee91c3246d361e1378d869bbf07447c74ddd8bca))))) (q (q (q (ReplayFast.packedGroup 6 0x22620bac17502fe17bc0a8919f004e150c2b681e3247222043f58489109a011442d88f301ee051c08b802f02f61aec31b816490b717bc0a8919f004e150c2b6923920de1fc43a4885a9ecb3d9491d485b83a217bc8cf80270106426431b816510b605547cb52398bde467c2b380950a86009a440c17f0bde467c0a880270a8615b40aa817b0d7618dc91c88f3110148e601381d101061a543f8874910b622060b28f9690b7220442d8d1924630b649184f65a40e3d92919cd751dde085c762518b8146462a8f2c0f702953bfe1fe837a9a7b122424287ea91670efc1ec479189ea0f041ec474b9aca3be41c48efe82ff079c7bb4151869217bc8cf83cf02a234f412580270c1e18aa0a8c3cf0bde467c04a80270a8618ac308861302fe15a40e8802704620f3c3158051064a0ce4046879102b21d2c3f581510152145c8da474ba4a601143c882fb010618740a8874b11011e4604184890c3a05440ac8881000e1d2e42d88b305b209e411d874b0fe61e4434a82df169e010c70d417f8bde1594687817f055503ce7cb80f3054d34fe8f28d3f24d23a22918c2790475487e13c821aa43b07e4843521781e600ba902c6672409484e0cc814c8c9b199c32651e5a4264792692cd2508b63642717ce2f08b63c0a42dc00710b5054601781510169484e10c82131a95482e6bc8ef3042e3b22903c68b198903d62798f73005e03d4224520389ee34228ffc095240d47f607b82aca3ef2f245cd8491171530b60d9852c9843308427c8c2ca3df30fc632848b180d479675892691ab9477e061840b80c2102a8ebc0df0cc9471e33791c6a31316a434085a0a27b064c28c4d0d835e3432898c4f5223d429654481f91949342668492a2a14713bc89b509584c60a6a849c66f086319a46f0843123192b5e0d9911a87733ee489883b91f7d2b165628491091a2b1a562cad7091e2b12845d08b092212345f9508b97ce123c6134fad970a123c5cb4e8b86563faa0bed1ad02f9388620984df1ba936ee013918901ee0a841554db98d0e16720bec4ef067a409c227841f1b721ad41f183d902fa3efc2964db989de14bc292817d1f7e0f6a440c007110136a609983ac8ba30ecc2e84d1786220df23e2c5350b95142628481050556009c27787c506ca113c20f8057038e3a2a3e2c4af004d142619091cb16121f140ac8da90a12137c6dc8d1719262bec3378fac9a2f137c68b8af90d2a1fc43a48e2114f536e65dd8bbd1a2f17fc34a90a30fe1142684585091a2e0b7c30e8aac9a2f422c3348dba8a13009c8498d1715f2104c3378695227a1fc487e87ab0a1213e4192832b15da36e456850938cd24292845d08b17b22b0433790951489422e013908b17761a5420987f121fa1ea428484f9064a0cac5d78db91721422e86e8ab70cde104c8494fada12a29f25d3c41308222e9a6d4cda918a22e8456f86950fe21d247108a629b5314d48458fad15b22b8448f85ff0d2a130c6d44fada3ae477c3378faca3bf09f48edc5ff237a1a528ebcb991746393c34a508b8cd2422c5708ab3214b17fc90282ed1c95422e3348dbb2115345e16c86691a2d422e86e8ba29f5b42545324e2183aa1f5a6efc4b9232137060d9852e8f8b377c807832121a219a4013815923ae1f1458b8bdb192a0b6426f88011b821e9c192832b183636e624f8b0b8826137c27784c7036a13dc1d9852d02ea0f6a3e2c02721d6475c0ac853521a2009c2778b0b15862bf458c84df082617fc7d683b3144241fc3e281d1064a42941554b0ba1a219a401384ef23b60b6471084df082636e46c788070f2a1ebc192874d086e039415581b503a20ecc5858a9921160f6a710cc970bfe388453f51db977e2f7426f90dca3af2e9401391d721d631528ebcae318a617fc7108a66a3a317fc83f4e2183aa41fa6efd00f064243443348e2118a62c5c63b8bdb05b2377c0ac8c949bbf137c6ef4e21804e43ac71047c78f8e09128e5c5f12387009c8cfc6c72385388686886691c4205648e584df23a22f7458c919f18f1474626f85ff20d608dc57851cb8c3a386a8e3c6790cf62d6a710c02709de30ac5718ba518aa19e416c8159186e13e471081d514cd43ae36390eaa38713bc35d51af8e42090221cc0e50871468e3bf8784a31f1a048c7519f85b2377a8c7c6c3096e408a835c67909f2105483586bea317029c28d5189820202448c3c1b302191d863b0900918bd1d8624787609bbf13e46ef47619ca23002013c761004e0c8430e8bc105be2da28c1c53b0b9945de16f8bb6a2eb0b7c30e8b78a2e3137c5ae50ef8cc6107c71e50218d0e199414ec54b053939162f8833d07b138862ff827d20421afa6efc4151bab20243d784c68ec343bc3378dd51bbe2c0c72281050bca13cc3b0848922f2113c68d833d18091d8616c810509e61a443f98e210ec145be70c802e9bab0c846ef8b030bca30f48778669178a0b640ac8dd52319377e29a85dd1bbe43ba8aaca3d22730b7c515513389f22b9a897c4f921f944b633a90faa2430cdc2265119805a07b2889cd091ced441e20990fd8fe21ea426350958bba075484a50fb8a6a17746df4d439a86155a87cc057054143de5df82d915f9377e3378ddea1df0c848078bc905be18745b850e58be20f8a871c27b04414386212854b1bdd43762ff8236a1af10948b550d18bca) (ReplayFast.packedGroup 6 0x682134c1cb04d2082a81bc3f706320e02818c2c5204f014c1534fd984ce428428a4f058716101a770c26d0421128636184a0894b1a0c2524ebb9ca600ba74dc4eb0d8e1482729c0ef054d3926208848d215d390e07f84b3089538c608291a89c5f180c4a887bf1b7f1f849144d6b83de0af2697c3c709b534960d882fe99df0b14153494583ce244a4a0c2c5054924f62ff853b1c8524e606483e9206124d63e88e44924717fc182826f1c95172e67785ca9223015c44048fd858e44ea472c6c3096e1a8a461c6691fb1016624680590d29228603280e1005d22262b98f2290cb05dc0af4175831611540ba485d87e6495a412c3e708ae495a3aec3ed061e0d8232ac1870eb915662ea87ec8a2f40dc102430d853e34fa129c25311790b5e03380651dc20acc729428988221182142c3891e8109468dc8692804b180c724401190ca00944a29297104a00440128945000e0b5c47240258022094414285f3004a18f493d4025800e239400882510b6a24d41428025127219c434987f10f7e14cc05680a9061a222445092c70ab224f41928fe51246217428b8d0905121952450c06900c6084c10a92589113001c472801104a216d449a8285004a24e433886930fee1f3c299857710bb182c718482591860b7c450430d800e239400882510b6a24d41428025127219c434987f10bf638c4161d0351c890a160128939000e239400882510b6a24d42998671111217946df4251804a24e43388cf90f7e009449c801100ce01941428251126a1064444828909ee34242fd82c311860b7c94642c38be61b24148864084a3001c472825100210a2600388e500d2019421e4285800e2394008828504a224d2142c911000e239401289390d1e0a24142833d22610a2600388e500d2018c1d742858f1e001c472832500821ab4941833d11f90946034806310b90096012801080b31fc43c79282804b189c41280ab00d2019c032806300b2009400388e50b5e167c2fd860f127a41bc68487f1031a40d412888a105be0b9446182850d0e244411984ff1a4a08d41488e2f01820a22142c06700d2167c2fd92611c8a24d2128c06700ca07de34482c283131a249324011850a07dc0c480ad015601a40338011128a1a0488e85a08023004445082511281004614289411a5e24d40fb81890bf601a40338065252e1a2492d894505820b14461801124fd0a160fb81890b060a1445082c724c90a164a081f7000e23942d8894504a334bc49a85e1031217ec33a86930fee1b8c317828111860b444a081890bf6178434987f70dc618b43178275050609bc3f887bf000e23940fb8571104a01a4033806300b234fc14281d107ce47142ab8325061a0eb41b18489209e47541284d2f83ee35ac2d58d2e9ad707dc6b589450a8206242fd8941015a02ac3108d5b0bd2466c4444d6b8a8201a4033918883ef062405680ab0c4506260c4894103ee251400388e51ad624e430180671d3649f41698eca9d37019c03282cd057533ae29985e11026205440b87bf0f9a1b8c6754d6b80d2019c2d8859e83ef25040fb89390ce21a4c3f890350c06356c4448d6b1c6308ac49e4d6b8c06176c8c14d5b84f6178c72541f79282001c47280ad015602a4050806900ce006c012859f0b5624d42f081f71a4214646ad893d1ad6392c35e822b053607b444481d51d3535ae13d822b1111356e83786318fe240d4143c5e10a6a07f62ff85cc83ef19bc00388e500ce01a42cf85ab126a178403185310a923e3c49e85ff1c9608641098d5a8313250446182810312019c034859f000e23942d589350bc216c44a28e4b0bfe24f4942854911421a242d24011800e2394331806900ca12249609027002106264a088c305020284055829f12724a2c75d81f703fa25142e1867107061a4c3fb87ef0dc6203c034806500c633b43018f051c6235ac318818908b60fcc8ef41fd85024a2c034806503fa13dc3018f051dea38c422d86a1050d3aee49c894111860a0405080ab053e019c3018ebaa51701a40338f111e0615cc75c528585be230a93fc5e10d2a0a048de513188a200444a248f789da23da076c67701d9021601d808489431a0c2504fef812a44c23e2c5dd0f8939162ee8fee9bc713c47224dcf9b9e378a435c5f910d548de2ee9236a2d317d48b447338bd61cca38cc0bb0e31493e2fb924ea34f139c8d34f7f8d0a3dfa894c18522510f7602e92c887b70f7435c83daa15b060c0ba4fd1872600e403947558eaa0e347e887fd002e00148564ddd8cd2377293cc6690f7549de2a5837889431284351527381fe49b62578364a4d3099c8e74d979b2e18fa682cd05187949762a2833b0acd165e2cb8664a4b71a242d04e979d2e2dc20a8c17f02a1493e2a381e10ad149067068c829bf31a2c6fc41518bde467c27a8151004e34bc920524d85be2dc27d6cfad091a12445c3524b80fa051a924c33b083e1132662c687198949060aa85ef24822134922c231005d490e9278642a4830ce41f14ed38cc23b4a91fc59f1b723f0291dc42324753b760598edca47307e45dc50f380ae159a821c0af2085419692790f29dbb029c14b471b807e1c6a44cc6c920c92206189802e90b7297c0fc8c3a801f043c007877c82eb036408741519dba17bc0a8817509e604142268663083e10842b68f970c3a05ee0038d1905be)) (q (ReplayFast.packedGroup 6 0x3ce41cb8d7c9e3b498c78e539f89da4e762fa939b867e0f626d6c6c71b594e6688b83caa72f41dc2ae533381fe4cca8cac4b323294e562d98f58a7271a04673925f258a09b428e52218b6248829c8c5fb1a114e3e33b8ceb8c0633ac676516d8cd645b2803c4af200d46f68de86929fe313bc7f8538d9f8243029c5c5e3231b199c8c64ffb8d023fea9c4c5330cfd4e1e16e85e30dbd4e1616d86de8a571b1c276852aa7070d246fa538183f23b5a715c5b11c554cd63649334a6ff16a47ac4ea18bc63a828edc5db23b54df61a880511f71075e0eb8cbd0c1632fa0ebc5ff0c0632ea01ec213038208e401e81d689071a1c241537b8bba179455f5379858e3aec07d82a6a44b14ec91242f384f60bca9bbc54302a24dd619f8ed0a6e7175c13586229d233a4432452d580aa4b5223fc41d2402125c2829111062611fc090852c9bdf15046f753718bde15a29b7c2c905494db616982a4a6d717ac7c9536981ee053a8ecc5e923b14d9e0e8906ca0670a9c81982a48edb00fc196876d010d4d9625491eca6334c642ce47d38bfe1f4a3aac3e70ea94d8e0c181a09d17177474553258bea476439981c7009e092c9925361867e48a29afc2dd05b62ae29aed10d06f14d6e02a90dea6b3014486f535787c613a41e483daa0bf16d41ea47a18b6a15a2249c3f308a60d843d084929a2b0e5432a905f2619037e06f8d148a17142c296516fa2d645ba997d15f03ce4cba9aac0dd02bd4d4e06e818f02bd4d46886837ca69f10ac2148f96a69b1b1c8b950b9894e42e2950c5eb254137ee6fd855ca67700a400e81ec85e7178c30182f308311f1e3e385569187177446150e782024cea842c69305024212309c61321cd4d2e35b83e2a06340c44a05349858e474a9a3c1010555481e7b29207110215b29a2c42506ea120a9a1c2c705494d06029804902954cfe01780ef21014cf61b8925ea677079415553398376446a99bc4e3137547361fc91cc9f97065c7e5533585220c02999c49d22f14cc619e919aa65f17dc2b6512f882a44ba996c5e9046248bc87a532b864a1b62994c2d91bb9041e0838de905554c9e0f2810705554c9604b80a51fca08ca991c9f909c63102990d321005d4c56048931526433dcc19b8cfca63f17ac2fc8026a63b1adc98dc6b507b138863358e20a3ff17e48ff53198cbe0af23bec3e9031a1df2432c0dd10c943fe06390fea62f0f6c2fc8fdf09d20f8a98ac0911d094c4e1de93058bd644aa97bc31106f101d601c839300e9133e267815e8537098c14d526f84c649ba1eec38d00e9004e1f381830716115c1ee801325ed0f761c5818308ae0f728ecc5430ad916660c2930483f70c440fd4597830e47622c9c5930b3219922c8c5910b2d4c46378878b101542460c3909086c70fd42b98362a61f0f94203530d817e01ca1eec3dd06c14c2e039800906c543a61c290e8a6131e2c203503fa07e01da106c58d04190a6e123829a87030ffc1c0530787ca0c2c1db530585e2068a848c3e92121003e3c387830e2a003a981c06301a602d2980c18504b61df28c2cfcf23094bfe05280a70c4501d60618074a4d30fe4934529989ae3f7a6cdc451021d160e26b8fbe8afb160c2be41fb873a07ea6c0cd9b253236026cdc3850712366a97ec46d08ce199297dc4f507b14be61f3838b08194bde38083dd25d7005c1b04e65835a14b269dce651a753ef620a84608c231b042f386bb0c7e4bac35186830c223ef427281970a353ef636085e70d764bac35184e91f794bd60b5922c9e0f19e4783497b85b20b6c4bd52eba5e213a497552f3871a0e146c2404b809601f2978c4bb09521442977c01f005a0d42976c4ed23554bae2f391b2a5d3106c6f752e789de06cc6ef52e583a20aa616382a8a5c70de42cd52e18822123421b488f8d8e223a96fc4eb0956465296ec4ab06c94ad624e80ff256935c62f88d70a5b70b5425252d989ca1aea96bc415098d47ce05c91f2a5ab110c1a84d9d8bea3672969c5ff1ab54b4643883dea59f17d42b344b589e20d2425a9168a59b19cc965cdfb246d4b262ff866f0d224b0e49a87f6a2ff0f8c1ef8325076645fa95fc9ab09c22ed295dc33d07c54ade11392aea5670cdc45952af82ba00ba430c5f7069e2182956c54703c245a2955c9f509c231fa953c5db23d14a9615282a700a63f3294fc5e10c5d4a7624f85050a494a6e0f78576a38b17848e247a18ede1e82101c25904054a4629991f89fa3030c7e84feb8bba3faa947c49118713a46748863ea51b01140a3528b9b7234841b885c49f9b08ac11881ec8cff19fc7e646419dc2105c3205285859206da93fcec9056638ea93ec1d5258d49ee2348fc0a4d30c7c269c4d3079149960358220a4c317dc0f392c49df70e4c77d4fe189e20d242234eb9a40e00ba748c40124d135a67f0855c9a8f3a446b48d469d233a4410b82151d393a4674882191d71405e3459016a4b712bc22752598e7212446fd5257a40213ac24b873580aa111a0ebc73b0e6a075a914c5f50add477e307912aa3ab0efc19151b98cc20af28cdc4f1089d384633584e30f750ae61c38433136d09461288632842300dc03941cd8422083415c81cc9c1338441c68e08a31313040af51838d1e171212fc25f0ef944c618783ed06c544760198072a15f178c2f08acc8edb1db437d50a1818e) (q (ReplayFast.packedGroup 6 0xb7c4574189802202b403380650972076c07280f724e2062424684451c6e3b143f882b30f1e02ac4184189815a12e40ed806300ca05340348189087a094a0c4c2530a0a44a2003ccc301ca001c0328063029a03dc24484a31046238427184450dca4b82056d27102f5016627180588157138c970401ba52e0c3400d8d4c81431a04353401b8032006c2d885b901560624056862301420a7c18688a710a2180c9448ef4861b0b7c00c418985be22aa00dc17b094a02a4050806500c612f48f293988033346400d88cd061a23643388357031216f446a88570156028414f801900d2019c0318d3f03ce21f42f1827b1dd23ac42b991bc861b0624055835701420a7c42b801b119a235400c92970b6e225c46481f924d60744076401b803606261ab801901560284033806310ae0a7c905401b861a0d5c46a80190156028400d85b10b56236442b829f119217842908189112e19d47c785351f9a2342290c01900ce018c69f430d86ae006405580a100ce018c0e8830d10ad13fe8348f14894313ac290449f8bba423a16bd2a10cc645ea012c48d2505006600893f71a32006445e849f0941006668c84b9004a4fdc29388d90c4e02b4055806900ca0b5c00c85710c06188c7ab845b1cad006627f85010cde233400c85fb1171006603480650032395422d8f548033233434887f70dc6346440f806900ce018c2d588c910ae4a7c14183ad064a471400c82198432355245ccd1900d2019c031859f10ae16ac46485e10d7a392c6d382171dc90b5e228802527ee149c46c866f0d221fbc40780ad015201a40338ced0d7e39dc46685fb11a215242d28689112e0b5c950851a8a4f189c68c80ad015601a4032918f096e233431184a10cee180c45e8f571cae116c6758f68804b4fdc3138d19015a02ac03480650912128445e852711b2463c69088cd0c46114c22a80248a4f4fdc24484a1117a123445c904b0cf21a4c3f7880f236a13e445f8527245546d69fb806900ce34246768e770bf6233446885490b4a1984939504ba7ee122425088bd015a02a427b851b1a42236424688b91cb303fc9154d21a7ee122425088bd0c4e346405680ab231e233431186030cf201a40328ceb1eb6115c72c4ceb8b6e23246758856894334640348065236a4b0427b8d2111b21284361904b0b6e215c466938f119134866908d0b119934860348067272234829fbc8d506af23b400842cb8596451a142c3571b3e0a147a852f38b8a16820edc06303b50d5e1ab92f31b211a6e2fa834909e21a6a8d8cfc10c55180619f92ce896316dc1a184b10d461ad435b91b088071804201862ca7eb13cc22753f381a204fc025844e9fc7197c33084b11fc54fc62a381c50ad12b9e573848d15b54fbe023807c9ccb128c73249e593ca13e44ec53eda69201f29f5c4bf27d31fac79853e79ba6058c73a53e582720aaa9f1ce9705be47da9f0cf350d7a3cda9efcf431eaa0e147b14f839f064f2c9aa53dd93de13e44f153dba31614b29ecc27905022c6283ec6690cd63122044c3e5080e41f404453d789564146275844e9d733dcc2264df99bf23ae2096c12d27ae479a1fac06107ea41429ebc26927ab1a2414553d381e2112a9e8c12321014f3e20a8b98a79b0c7c9bc53cb8cca42e621593ca9a0f42e42128d06a79710a4017431f863e45aa9e4c5f91f5d4f1e2468a6aa78b0b4417f412d824604b29d7ca99144209f4523412d825a0a9a8c8c5b7275d3eee29781930a4910fe21f8fba9b5336a48c84e419c821a4a9e1cf7b0cc93de67bc8caaa07f147c05380a308d614627dbd03f021d1dc68748771219936e67db8db88b2f0f94063859721514f062488aca9c3b061c0c58e1ca77f017402f8e28a207108c24048899e6e22247644191815e028c0c8910320851b5606c803b0da94ef619888b29b831ae435a8dc0a157477c855875c8c931b1c276864907be033c04e41e98bee16d40f4924f245d1f1e16c85e504f207543e3409d87be02741ec50d1a1a22c342ef8cb4a7770f0c98253b9a6ba16929dbc4b326614ed625991aca7670f5419f85c29fd719a47f54d718c1e35c29d8c9bd09c22fe29d7c33f21e94eb60688702a757129c0a352c58b564b129d4c975050228320f4c1e90acd4e9e2ee918c83d3457c0f4856e9e27493c78953a58836141a9d1c0bb01114e865cd84e313554d4e61c85dd187925564aa8bc4a63714146d652f996ee17745bf4461882a13e423040f181e203f401752818bc63bf2912c677244942e634390b89a2b00e468a4013818e004a931c1830221495e06392f883fb176c0fe4ed38cc63b4a6ddc5531b7514262a9850882fb12ac0be51df87da4a027fdc6c51ff543a61f390e8a24317e47ff47a18bde1e82808c24b202144762789120a21717c48854559817244721fdc3fb0ab12176229885c91ef1b0c47b429389ce0a4a894c17326a543d62f490f4a16b179c8ef50938836495a824c5dd212533ee3358cfa9d3f108c74f50158bba412248dc68112353f2e06291289da710a476943d18bc60f42459c4e9116538ce27690b49a5313a471944d989b234a279dc08b10dd3ce67e083de8ac3175c1ff85609b17135c7e54d8180a640526bfc4ed263614ba267c19701ba05e4267426b84d617548a44d7d9afa36041c7838b070e35fa6becf3b1afa0e541c88d8a9afb) (ReplayFast.packedGroup 6 0x1a2415e52af89c6137c4f3529fa3164ce294bc68904ce4c6290bc09307c5483685c8f98a2b3138c4f850e7a1020b1c7cbc80d0549341658d898f165e2cce16d8e10841710947df41079a0a082c337810716662b4c60c90fb14ad2cce083906f0fee1f3c3f887490f7e3414468820b0cde36ec3188b3b15a2270416e85c514aa356c13d8b330f2607542fd9087048a0c947c781ef010614c491f83da820f041c735c2d125493456509927112c9341683787f10f7e082c682822b18324b1c0e8906d020d3416083820b20de1fdc115917d0b8a400c2fc90c91a0a2954134906d05a2091c79882a70276482a599c3552712304a49cd159258d082e83787f10e922cdc6078107041624e44688acd231a2ccc68a89bf09c22fec60086cb0a4e30349698a509a2b455c0e88ea114a124e63f88c0f0456439c49c8b3397ca0c8470889be92731fbc40787f1206a2ccc605822b181a17fc76d84f703fa173c29883b325d20a4c5f784f917f5082e083820b159a0b7419089be84171abc83787ef101e1fdc3718b37181e23ac474810705d608d41158c0d0bfe3b6c317862d05ce0b941378939044e088c10585c505a241b49e293ad24152cce3f890351cd222be1158c0c820f22bc68a8b8d172617844d1906f0fe240d459988d5231a384426e84e1170a2e240838287172217ac11892b31d092cce83787f1206a08ac1438b90915f0564457915703a204141539217166619d468a8b93238a0c949fa81411f2d345616f8b32915f485c0b08b3320de1fc43fb87bf0f1e1ea43a282df17262e245c285e10826137c90690fd225e2e2c1928b8701ee0aac45781d11562171451a829904f6128c0d982211e1a3454735520da41a4e5a90bcb3305be2e32599cb3d166e2c6c2f08b33252e2c6c4c782db20de46343fb84dd23521b8c083929f153a4a042fd86030bfe485a94fc5f925663aea94bc98f05b62cf42f0922f165d2cce59b8b3d166619bc082915703a22cd48e28325095e4fd2599c159167a2cdc2f08b330cde2c6c16c8a9d252e0bb48de52978bfe08ac59d452589ee13ac2925289892e4e92292c4970a4949ce2729136917f22fc5f1527185ba3772935c5052205494636392508a57066c295525189da14ba5fcc3c70bad2fb65fc84f917d93e4e3668f92a48b09a491f50638d96418a908c6cb24212cce599918ca45f138c8c6521796764eec59c517d8bfe24d2857c2d122f92f860d985050a59227644e8be1136d2cce59784df1665234646890af181d45be8b789b697c3138c2708be08c33185c30c80b4a40f185c92883f722552326464912aa3f319a48fc51e5a21a3daa8e7c2c720011ef63de87c91c8947364798448a36b03fc97242a981fe0aa28d4c98f09c22cca226c44d0556108420f81e503be00ba873c8d90bb630327d3c0a51f4d3d960aa90e70556077c7b24f97820a455c08681c71f2d361e8a18d8700450a7e067829ea34b198c9dc518582be4d5499d82aaa2df271424689b89d7319cc83a4007800e3ae22d1c0070b453e0e0038f82a2bf001c9e550b9800e42e26fcc0071bf1423e00393cca0b3001c9e94d07800e341a6c0c0071b0103c600380f083d3001c0f44561800e1582789c0071e25412e00393789d23001c7485025800e4cb2810c007269d4076003932e9fff001c99f4fed800e473206fc00701bd0a76003829c9f7f001c8104fab800e481a7ccc00722dd184e00386129f2f001c98a4f73800e4612488c00712213d9600393209d77001c95b4e85800e4aba71bc00722bd33760038cdc9b3b001c75d4d55800e3a12686c0071a192206003888081e7001c0794d4d800e3d9207ac00701e934be0038d9c9a43001c9174773800e1dca68cc007239d0a36003828c8353001c0d44ceb800e3fb2406c0071019330e0038f9692f7001c7cc40b5800e02d2017c007005d23ce0038f7291c34cac91b48d98bba178460c48d592f6268c16e8ab091a317942f08ad2919b3ea49b58dba91933f042d248bf89c626f245ec5f9115122e62f88ffe915f3fbc1d984ca9157027404b80211f7d229e2f285dd15a1227626f9336913707449b7489780523eaa43ec00704623f941a68339255d215e19b86e586961b92428c04d1063013c1554823a6fa3f9240fc0ff0555207607282aa8ee3001c85c8d2f005d1b96003815d2489165600385948c4709f450945278bd63ffa290c0ff235112962fa8fae82030cdc812406588b61dc200cc0070202485a008c6c70c7d001e00c800705a6001c0328010888b0c24196430d882245b2183c5f52191062635b830680c71b2c82c400780c623cc008830d00c600640de881d0312001a1abc6bd1d8d0c36801801884a70a9c09b830280c7018c00841db8be24592031c06303130b4400c40638972018a032c4bb00c700640328063037a05320bdc281253d02b6272934c8153139c8d240698d6e191200dc67100d1006600d82c7003101a62ed85fd2379006600c817a80cf19d483a4023812a17e412a401980320b7c00884b900ce008c44e80a9115e19cc41886930fe21e3c0348063075a0c94012833d11350096271802481530b5400d402380ce0044054806900ca008c21e850502bd019e00884b900c601940d9901c80370044032801b00ce02b418682bb113502b605684b901fe076a00dc01b0032062403380650576)))) (q (q (ReplayFast.packedGroup 6 0x48dc5db8c19098d17462e8893981ee468401341e98bee38dc0f48f13174628dc2d58fd3173d174649c867528161a443f890350f7e2f044aa8535246e0c942e88508927324e47288f6e927333f433a86910fe21efc49c8bc0a52f1a443f89035171a4a5c2844cfd869233f2a54c6750d2623b4a5454ad8cea2acc5ce90fb146d315e16c898093b327642708c56a95716d49b054a9a8ce2e8aa53cfd3175952962728144a947014c15054a18bea0ce4459549f854a074411e4f8d8bbe3e32a45d42d0d8e522aa4ed49b133d289e5138b3312c1526e14091daa933079c0df5497a5a625e2974c54125d12bbe13c8aeea92b09ec55a549383f248922bcc53b03f20d742bc54918b6a4f040794ee18b6a054220bc4171dc21912a47c6d9110247faa46c97903aa258aa45d12128d952262ef85db1581521e3669120a90b39a45dc54838d5e39a45ea548182263ccaa3fd075254e177c5605465a7fa36c470889aca59739a4a2752978bba4a5a055c0e501550ac6208867505614a5e29a92cb22d30c942e8464d85b60b644be4399a8f65192158c53b0c9a0d742bc82b1073125de16d82d912ed06fe0df916884cb099494b41078d1e041a466c4f511993e6e0648f9a88c319e423052b389ca4aca782c0c71e091d5605f8754927b176c49e4d2fa78234ba99ec5ab26793fc63658ff0a843178495c4e658a1a39927f1c5b71fc510fe18a843ea7831514a10507d8cce41f288ec41f2239003e02e800ea72713c495d45cb8bb6172a74fc6631d3d4c062d49392818b031498050ff830e43fa959c6b525654b3624792cc9e0b0f9c78252f9a7822c1a079c0f305493fbe97c85e10bb62dd22e8c5d11fdd4f069e08ada8ca71ac492c86531bb526364c682dd153551f69af89aaa8f72ad416e89a6a8f3104424f547795660b744d25475a8ea2afc16e89b0a8eb0b6416d8986a8e7024c02a83e280cf47a40338f6c86670ccc3775471979e311c59989fea8df108c7df4e0183a20a8c700855c983f271c2708c1ea8db51b427184df132951b65a184e1132151ae4cc84e116bd51a64d684e1176d2d2e5a584df16c545c68b88b449b7f17fc6df54678c622e82a32cb971c22269aa31c4e3134d4f3e4ce84e316954b7654f8e1112ed0d169e78b9686670d1419980f111e64b72a30c6670dbe41d43e086510ce619d42aa8b54a3ab0b44933499b964e0b6c4cd4b159eee03dc0d9824b2249282650482dd162927c64f882dd15fd152e2a5836b066210a48ea544185be233c5e54cfd820a455c67e81eb2881517e4ac91511299517614e93b8a8b728b416f8a3ea8b3077c1554a15942a09f451b5457897241e2a2ac4e90bf20f8c739c0931d752d4e5a98b449ce3264424689929cdf30ec27189f29cdb30fc27189f69c2f311c2468c6c9b6b19cc33a8b5480cb39cc7388db51cda39bc0328e1696a712345a9545385a24cd2a28c1e903ce03bc1555437844602d2a13c1e501f60aaa7cbcf97054d4d5e1b88119032e10f2387c5ef26c20cfc9ba870f20b615149ab5417a84e2d1a6a9cd5318713b466908ed0a7374e6c32f8e3720ce505c1d581571fbd505e2538143282d4ff69fe94371359389e81b8e2692bf50c44b182d912bd513ea26898505b226baa26c2db05ba2af25a4cb2716922ccc4cd544b95fe177c64d5409a8124d84921c04f248551264c684e3163950b6a168b44a88f511c55385dd1555511e2ef85e516e94dee8a482a49b634dec6d88bcca12f425c56e85df18894cf6343933ca2b3456461c5433895646b2a08d43314bd378e19e8de3235a5042a22c7c91cd1510e5e985df15793d960828f64a66713ac999544183c623caa1fc421198550f656982dd138550ee4538acd0bbe3032a1cc5f921d950de16e8aba803313bc0f18cc3003206cc0c0804501c2051aa1acaad05ba267a60cc4f718592b465688c190bbe2b4a568c5db0bc62b42a15cecd03c637d402b85410d0e50aaa19c4e312d950c616e82db142150be0579148a85b138c4cb542b9f9e3372a14c48f0922308a512c2df1449509e26f8b5ea84b0a742ce4b3785be2cda675c6c906020c0c0d58ceaa84704dc09e83028adf17dc0f3856ea8430ce4967541f840e0af2a0ec04f00a6060292fc54124be0c4471e54098bde4dd419f85452811506e1a492cea83342e426d5417875e40dc7c892fb07b6029c04b54158bee44daa09c8f3281d50467ef83aa837f0aac2a281bea78f4f1c52f540f81e249b2413c23304c6209aa06cab705ba26a2a05cba9091a2e6a699cd33139550261ed93571dba37b2921c09720b6490aa03d003097d501606d82aaa8074d5c6d7cdaf07b550060778cc2a7ff078c8254d299a5214620dfc54701e102c605380b1037d4ff616c82db13054fee8f38eaea7f300b401081eca7ef380c63d53d382420aea9e6c2c526693e260518f88a797179c307863ea773107433252a398424a8a9d2c0572733015415546498be219229cbc2c7054e4e4609382bea6fb13c49bc8449088e0cdc078537989e2107c47980f10696113a93bc04b028d022e274883d09b6022c85c459f8b3e16741fe9276a6b30f649ac83dea6d72fbc2468be4a69f00640c047358e6a112299fc6c70be218fa99bd037075d4cbe07f93b6a65b0cc41ec532189c244ba98cc0e521014c5636581bd1c654b96272852ea56f) (ReplayFast.packedGroup 6 0x15e634789c7091e45ba284cc29091e2fa2259c1b324a10e662fa84b91a060cfc9cf8faf206e41541d64241808a445412a41e9a8524daa0d6c22701e1047e27584af023e113c1d485d0804b19d412084b3004a06b430a86930fe21e3c0f49489073214242bc84e300b23844970832505ba039479f82ab03c613b42fa86bb263a44bc55b83bf1d0915e65d18ab325a628da284c9b3292e258a263c4df135110e62bc84c683d307a433a8693087214242fb81e70a8215b4a1382ab01de1ede19c8717844e00ba284c7f70f9e1edc40e44398bee079c7d686750d261fbc3cc87f70f9e1fc43c789a7134a142420885410ada0c9421c82aa83d319d434987f70f9e1fc43c784b90e2e07a46818579a91215e470887dd28623f4ca2641e983ce17dc962857909c607a440ecbb1294e28e238bc9a7134a26cc4b184c7091a16ac9308979053209ec7864615895e13ac07f8f5e8af32e8c5cf8fd3146d0ac695693791fc106b640e84b3004a1c5c2f786c7048206b476685a70c7e078c0f38615046506b633a8fad0d221fdc3e787f1035a268c1588ab50bbe0e62158c6750d221fbc3cc87f70f9e15e42718ba723d22354158944e974f177ca2182b11561268e33a8fad0d221fc43c794a5029e1edc5cb84e3134610da3dbc7f70f9e1fc43c786750af2138c5e347178bde1b1c25c85b528a21c5c3db8d99052e477499c92e52315207601285ef111e12ca3dbc5ef0d8e12e42da87171b32410c76e8ff526060f2a2e8c4eb095e047c9f9852e835b258ca4989ae82971efc41c92c6804b06b45d5814b173a09044d684e30cea123434887f10f1e00941929465284e17e48978955176d0d9627686c7097238cc1ec8dad07f21eda0d6c5350bba052c12086750d263e3c3f881d1035a3c4c1cc881d0f1e4b84271948c868b40dc1d641ad8cea1a4c3fb814b09660d14476810724b206b21a2c6750a6a17747c781d1055619d425985350bba3e3c0e884b91bc20c94152813502720d146bf8fdf07590d1625c8de1064a17e49de8d7f0b06446a0d6d17d1745053e5d38344829712cc12084af01fe13ac224844f1cb219d419280ff1bc251a49bc94591b624ff483a411f895e0d940a7814b084206b408f44b389663dbc12086750d221fdc3f787cf0f32174403893a11a862ea4a3e90750bbe52244bc8ab31562016415883251bea510a6a1cba90ba2090433a84b300e246849d08f6f0d221fc43c780e525c22e6a5e3d2e1134703948d04579970a2e7c2bc8a3680e303fc0384739869202a2038c349037e4474a1f80708ba319d412084b31ede174434887f10f7e268c5c38bab0e722e5a4d1cbc12742268a4aac8b31d75174633a84b30482019e07f8f6f178e019c6d890750ba24ff2033cba901fe2f1c7b7895500cd2f1e95f80a9064a37845e0406781fe3dbc34880670bba13c488e844d06963aeca57495581fe17445e045f3a23a00ba2e8c6af0a6a41dc6a144b38ba20904259940b0be62ea49d086750d261fdc3e787f10f1e07a4a3f878f274207a43ee8a3d1fa6340ca2741e9a342039407d80ef25c207a22f9d4510b6a340ca0444b38ba2112e07f84b30686465422592550d72198c2108cc30ad9174612086750ba21a4c3fb85f3175645f45d845f3a65e502c5e38bc1274219d434987f128f2519a2e8c2410cea199c34987f1265e4e842e889550f75174633a932f2742502c34987f10f7e43ac5d58b9728f648dc96385f3064a074424f82a5055617445d350eba65e2f049d0940b0cea268e34987f128f22e6a2e8c13d027213a41d883d9075a16bc81b45099346269c4d282b1135d131e4b189b31fa626ba120c5d1036619d434784c70a12090407b891f02a2450ca44907509be48a46efc1571b820aac2b292969b834f046618d2e923f06cc9cf911b09ae065c8264241869e13bc0d986750d1e03dc0c08083123e3eb40a886910ca62e8c3f8948915661d247b08240923f28dc0d980f709de377c8d08ba325a62aca284c4c70ba219d4284842f123e3eb434887f10f7e43ac08387392259247e2e884c70a1203dc27781b30cea377c25c86930fe21efc8a1911b1b8236c427b8e2124ee2eac246891ea4ef48dc9638f9f064a135c1ec512d979e4a9c26f8159176d14262e880f7228e44b43298e83173a3eb42844e8389de06cc25793f51d0649da896c1b3228605f4a564f13956644b451b46538366450a263c5d10cea1a3c34987f10f5240d4263834f0ca63c4c7d6815101ee4684a418bb1156a4b4c51c54838d1e05443f887a90f1e1ac494183250bea492a94bc5f502ae22cc661524b89de05641ec83b3036a48a655b8a3b25a62ef2803c5f5257a48a2789c4ef0366377c25c833f273e340c1d9948322362c2c36b84d71771194e1a786750d261fdc3e787f10e921abc27781b30d1e194c0a88ba301ee060404191a115660aac7b081d1047d194e1a784ef0366377c5d18a371fa6340c5cf434f89de06cc07c84af232a4fd48a3834f1d06492a263c6750d261fc43d487bf0ba21ac42638f13200e3eb494b865317560564a57d12f176d401e2e884ef036619d43498f1301ee1fbc4078ddf2286446c27b9007091a39dc5d8500789ee36ec48fc91f179d3c4e2e886b10cea1a4c3f887bf0f52131c5ce86750d261fc43df90b1258d131e80380f9095e48ac20793f5064a)) (q (ReplayFast.packedGroup 6 0x12e40a891a11cb6481434a87f11e7e0aac0ac81550f52078c66185f512f20ce41d98439249606d4226c2d9154510e68448b1c8863138c738949d12c1100e13e91da869f01c4095417da0120d3a095c02500ce04ac0be840308622d1c271899888630094033812b02fa100ca2486ad0d6219bc34987f108624b7487d8a2688631a4c3fb86b1291610e427184312592267a21cd17d1699100e0128067025605f42018159282d100e21d806682fb13742578e59266603fc227832502fa51ac9db91a9259a2d44270899282fb4ccc0be86148257019c012812b11564632095c02500ce11dc01280670256113421d8251080617e4476866f087111360958067004a11349d38b55168e33ec455c8ed1fdd11360338025089a11de59282db05b2266458a8aa6889b1abc0958067004a14d421d825108ee23b43378de11f1e496419281d1020e0a9415584b9027204d41d6852d253235fa21dcb151b7504ae03384af09d603fc22783252666009446393b7288e1854128946080cf04ac033802500e224e4a1643b9932e13845ae412b80ce0094095843b00ce00941dc8027285910ee012806702562da45528f8d145504ae09583b9285a2da43378ba687734ad407f93b71ed904ae26e869502561fc407f87bf16d248dc192844c82571a543f890350f7e1ab4a168b690a6a45a491b4067804a1a3c03380710f6e10ec1dc8e971a062dac338812b20e90ee601280670f6e10ec902812b8bbe2a92033c067004a4e9c5b44067804a1a3c357843b00ce22ac5b48b531d2e2c8c16d899701ee450c1dc94271eee0a9c095867103be341c5b548ab8d2a1fc43df8b2316d20b6c96390b1132d11de58e8b4716820b6c3398ba7132110ee013825080cf4ad47b2806688072c7416d899084a325dc4c64067804a019c16d899680cf39fc9978066804b0b7c23b807104a200945d084df09c62eec0ac89b084a30b7c0128251087651d455f840327162f62201c8ed11550946012843b157e22ac23b86750d1e06cc07b8cf514862e842018f7720ba2f640e881e30d26178c13d8e4b0fe21fdc1288ce50f1e1d140ac81551aaa340c1108bbb04162e448458393008533d6900834e99e730f427189f491c3261c27184e115be396457c47b591da2c2223bc2df004a2f3421d8db1157e11dc3da9475136219d4470922f1741238607f92b5095e4edc5d7919b14862e4419281d5091e37ea3dacdbb08771edc16f843a8e2f1784599443b804a22ac5e680250bf213b43da89b111da509c5ec8d110bc21fc43d488c71742138c21d832506562e449e483d9076623845d78e650e2e06d45dd88b30a0a057488d802f026a5162470c7f10f1e4b84072824b0555231e07f84af24da51649bc48ab85be11da21dc6750d261fc43df843b2072157221dc7bf0f1e155432b843a8f6b0b7c0128b15178911de0128bc4887313b425186930fe21efc6f092c724b20c940e88107054a0aac09c81350a5a0f6428583ad0a0a11dc67a4403918e3dda012c2df0049052e07b8155284e0aac0ef948e804b22ac3da814b004a4ad447085f50cea1a3c34987f10fee1e3c3e784390d0e340c2a08cc50cca103c211842519860aac80380e5064a100c21d8cf309c626a2201d477080533760f186870a8233141058cdc91c31ed4455814b004a19d495a88ed2742238483a85df1571238633a86930fe240d46a148ab8f6a052c01288ab1eed231e0f584f50bea0544681833f0b6a4e6c9ba48ab83c607ac0e892b50cea1a3c013815911da3554251815527820ce410586930b861fc43fb88ab06d21ea43a283ad161601ac55b8bbd21c628ea0ddc4ed094617c40dd47b5804a1ed40a592b50cea1a4c3f888c728ca2e72463c675004a231c25188ed0d261fdc3e787f10f7e1ed40a592b5295237849639259064a074408382a5055604e41d683710871231e3da814b004a4ad433a93a11b6251f483a47b582961ed46dd8abb179e4b4c51f47b5a396052e3db814a898f138c26347178bf20a9c7cb93bd26a9052e012814b11c223b422886750d261fc43fb87ef206a1b8c4078717179e232c46385db1db617fc17382e5237a18b473480c907d2510473287b50d0e07f4260853127851c5e33a86930fe240d42fc84ed1bc20c9424fc3d90766344a0a5c02511c219d434987f10e2e2f0433a86930fe240d43df92b50d1e17746f092c7064a074424f848923ee052c15581391cd20eb41b88bc2893f4ad49d08d990f7e4b1c0e885dd206a509c1558227093e03bc06f84131f7e52126ccd24709d240d468983b3223e056c04794368e2f40d43df92b5173a177496381d1284e0aac0778e69173e082c38b48e1962a03dc47043b98d261fc481a83b8974f4cac6f048e18cea0aac0f388e088071144201447f893211fc94444038cea1a4c3f7880f0fee1b8c4d288bb116e2e8c5c285db0bfe3b6c2019075237a18b417382e509c203243da48ab974e2e8a1dcc53522d237820ddd251263636b40dd88ab0771238634987f117821efc47044b3894612ca5f0c4a317c1350e357942b259530669738150978f3efc2e14ba78fde203c60c8eda923f06cc07b9125228e247c94644318bba10c24d1c19b223525e62fa8d5506724bea3dbc1e7284e0aac07787b72039207612583da8c2b03fc8a38e828ba313c41a481e303d6001a012c2df0049) (q (ReplayFast.packedGroup 6 0x3704735811e83230b440c845619f82161431541918ac2170c63385630abe07ac0f1811f1b3a08bc0c881b9035602d430b83c50bad064663381e303d6157c2b085c31b3a2f140f3893b03212f16153916b0d123e0a49dc11f178a158608f8c670abe158c11786c5054e15940f581e31b3a24ec09b81b903561a9c05a8661078a15841914c67823e171416992a498cb2fb47974be181aa42525e2d21b097d086616992751f69085e10c92871a8a085c74c42199d6e08647474b5380aa0d425a0cefb1e11047e168811f0d924cd4180828f26f52aae5948b98944f014c7e186651b0215140f648bf8aca308a310cee91dce0e246ae42b39c720acc763411f823e0b4431092111f46034c9f782ac8c43047c4c988bf144e12fc5a082d11732264c7d18703178a02940538cbf0c422aaa5a0c2d1023e2e6408f89930b8a01141688b290ac615949a5499385a22d02129d08b18ee314c2458c1a823f233c83688bf023e094c5138be0823f0b441538253023e17142e1856503d6078c45f8cf301ca2d4c6be8bf317ce392460d411f917e0bac347811e84a7094c4c94c23a2320d42129c489117e094a5a9c0ef16a53066815830098073d0c6d283931ec52f6618882fa978f16249ae4bc585a21a3c5a4cfa324224faa45fc8bf05a22e6445f8ad19f464eb49e248bfa0da22fc5ec8bc515a20c1c1688bc695a32f640f581e705a215942b18b490372025c56890bf07c52b465e288bf0d1e2d240de87eb17b2170c2b1856503d6078c0f382d104de442426e8d9d0cde00ac5a98d7d15a247a48ed943c96932f145ec81e705a22d240c8c19105fd2d265ec88bf0d1e4f142e1856516912f861688f3097b3233c1688bc5117e460c5e3c68f27d12f1645f868f13250b06344812305812e9e1238ece97330ab4023813300fa2dfe06993c496a716245a5d10d1f924d720c8c14d03220f2a5a4d05b03c6423c1ed4b418d8a4db4594d3ad23e92c566af83851ac12c2e05f81a295af383c1ed4acb871a3d9a55fcf2d1af20e4c78c49b19e3a26c49588d7295573da478686291ec526f66bc8f2d071a3c8a4c6c98d1e2d22fe46788be9323138c26f89ee917f0b4445f8c091956176c99187eb13f2310463384110bfe376c64f9267160e2a2416e827b1c22110245fc2d10d8a25e49b68ffb03a2044c153899119c23ccc66c8d7b23de176c55588bf180626f47178dbf18021eec0f382dd15952aae1ca838f1e36345c7924a4398ca13e464049b1a5260e146b6429b8cd23a2a08fc11f13620a6c98a8ca885370b4436282a506060c040dc829a9363047c4d889a520063ff44678a27980a30f42458c629363094c4d2c8cf195126760778dc09327233c25f42538d8a0b444c982531f69264e36282d112f23fec9b681131e660a9c2df85651322330448a4991826647d24c6cd7507123c7a4bcd00b0d8a508a4bbc66b100e1f0c19585550cae363a08fcbdb023e0b54715811319ca2f1416a8e2b17a63dfc5948a4303f23b2c4b3c20f0549047e4b38b91178a0b5424486c31efe18947ee8baf09162e8407f811e92cf2f1436182d509761a9c3408ce52901258616a900092731a2c251811b24d51ee661a84e113a512d63dc8692800f12d41a484f10bea49241f1804f000e4ab404b80a707923fa2455c4ed0d8e36b48858fbb209920c63638dad0be249442d78e908f8b14ec3058dc508a615d2329c65317390be6275844f0a0e1b1c74d8da91f760be2329c48d175511de4b584df12cd11364d284e1173110eea318b9688731efc81a92371e9e1f12218c0f90ca5100e9578c2f09c227320becc2309c6276a095c9f309c231f2012c96d09c229d2011c0230db247fc0e380570626355200cc025003205f4201812b00e24f3a095c019004a100c095817d133a199c83787f30f6e2aac9c388ed16fd100e0958025003205f44ce8403279e138472c8b6288070064012812b0cde2ca40be899d05b622ac83a434f8dbe41d43e0916282fb009400c812b069e05f42018b4b01ee377a201c02500321a3c095834f18322dfc3378b29162a2aac16c85e320e90d3e012801916ea10ec095c02500322db2033c5e324090066012806702560d3c20184310d5a0064a36911108460ecc6f7866f19f240d46a88b488033113449c80670806128c095868f036603dc82e810d008a3ddc0a38019022e10e2226c12b0bea10c401280670806128c1a7833f1f5e1134a3685050a5a4ce423b8097205e20c223bd46d0bea4ef419f8e731f5d113609580671a0624e4337802515ae13dc34987ef101e371473b8b7a8863009449c812b08621edc1288960886324e40338403094604ac34781b301ee41747bb8431003200ac21cc425178e4f02218c40300ce04ac0bf8be1004a24e472d84a3069e340c19f939f0cde0ecc83a869308721fc43d4903516161134740440392f204ac033834f004a11dc49c898d073251242188b4d153e25dc201498da8921ab48d080ef01f619bc80e8693067e1fc46828a27131a138c248949c931b2d344bb949a92f324e423b812b00ce009407b891f091246844bc84df1bbe2a8c5b28d4923b525e60958067123e122407b91a112720d3c0128b1d169a100c54f49779682123c597447788ee04ac01287b704a224e44b0ce5b231924e6476806688ef0d3c0958067004a1a3c07b891f0912) (ReplayFast.packedGroup 6 0x51f49af8c569ae70cac6b942f989560be2491c1bd1245082e015820a9c5f128c2429339023202d2709d3430031319e9448c672479383e0ea82429c0b180c9c4434f8cce0d3a6d3c5331c0919363638da6883f16bc3264101883e0402258cfe3096137ee2ef8e409bbf137c88349238bb6248a6d8c5e11c5d36ae06390909b5344bc6134c23984641d217cd1a705f1369e272929c9a9f10748b34d41814e45348d24d1b9102506208ec11d057d022605e8088942b2854532449d9a36301220dc41b093a41620ecc1d91a9e3502165d1e7059536962ed8e3e859733fc15d41f7859607da6cfc347066a35526ccca49091e296a6c7c3c325424bfc04e4d85874a12fa6bfd1d906720aac1148d449af73514155401b8502006a0c0c6bb030206cc366468da6861a326bac6c725b1258e708896284c7098c8464d0fa89e51d449e87dc8d1b41b415582a50d1e00648ec83d50bd203bc09280fb027a08c44408d451a4218ac7e78315062215f434684850b86133c6874d738922010a008c5e70c1e16bc0084d6d8b6a3aca695cd2b275d358666191d89a9f07646a782131ac120de75d8331106d23262a488c89acf4c0c0a34d2ba7b22f749ec8d2a9acb0ef405a4d5f83aa2f426a2c0ef01f600ba56ac5e315a91ef63de92c69a8702bc7bd4d378b5e190a698c66b100d34ae13d8ac29a4b16ac9304d138bc6178450e45618b561582147c1d5051d341e9d991d88e7303fc99840078e72001a682cd31187933ee0f18cea88ef11dc27084e314b933e60158cea99eb4f1c5444ceb9c6e3b42672c35d2701338e60c92bf20e933861a18e42962b23cc9364ad584f646f20edc4e903b51f962f187e48e971d2c4aacad5162920de2fc89548ff31fe42ee88369417314c2718a0a87c3358c1f04acb95964c725f5cc2b189e0d745f54cdf8cd24272226c44d005d337658b8feb161933068eb802e87bb00dc1ee47f59d0e3b946d38e570fea3c3a633c53122c1113685c844c97f316545fc802e98cb35ac07645098a1212342488bf49847194414747b98f72138c26f89ec92fb25f427184e115b10d161a283d892fb25f426f897e983330642f185e5179d306656085e11575193630785491a6d0c0e181864d1585300e60d860b182d2f86057935480d301a41ec464d860619325ecc5f1272502be05782328fcb0b643f24ad790e242f42eb4ad197b60b6c50541c983922c642f08b0c889311248bc866121dd2b2e6b1802e93af137c27189d68797484c1e5437386e64dca513d10d1f923e424c8c3310bd61e42477c42511dd24ee66f8ce28647198432f83228ee330049478c9e8c9b0b6c4c544c7a7be131c7a0838b1e79131e1c883871ea111361e3832286cf0c641b3937286ef264461b84e113a90dd6263844c86671934a3b430385ba0b644da429591e60cca147c6691a550a169e982fe8393178c2f28cb681bf0b4406f8ad1054906261c28f4481bf0c8406f411f97b22aaa06fc11f1ffa037c47e811e81bf0b440c486c906020b4415381c903120a442f886c901be400c709906d00a621c41ed88bf180507260c480df05a2047c1bb8cea8313037c80182d1050a072415385c305a241b4107920b00a621c40c483112082078c6ce418980a60b441ed818903ce4c743b84189855a2aac56b81370311072616882a7023e037c142900305a241b40298cdd2082014c1ba880d0b8a42ec0f6920b03920ab497e8aaa850b0b44153900301be0a14438906d20b6014c1ed831120820dec0f38e7a850b037c80182d1023e1a1c836905b00a60a140ef81e716fe437c98b428580a61a1c49d933b053a3efc97e847517c2053206fc2d1050a1b2418080df050a1b242f882d1023e0a3c14a82a520b60c0c6118fed1d220f6c4cec5650b8124ee4bd80ef144d0a16168906d204e0b4415380df0b862674836900301be170c5658351101a0a1449d4acb8b86083c1688acb241626f41564acb848e4fe231ccf5b159636aa06fc11f0d0e0b4463286c903b60a9c15280531832037c01481c9182a168431c90be98cb047c34382d1054a0a9c02980df03c607240e292f281bf037c0778fbe95af0f641ed86b50bf22b5c8304c23854e048409b8484982b1a1c14e85a496832d0460a8395072e3be260acd650722357a5a0cb411acd2f665ec835098070c4485e837b0c7e39ea5e2c05718452e66a17918496ff15245a4ccc5041600ba594c87124a618aa56ac393071a3bda555cc0315560e541c88d9e955736141cb8f40855b041c52c411f823e03dc1688aab023e0ab47d18d249557047c8f88aab023e42bca034aab823e0b440d89368823f400c08f49938c1e491485a498d8bde151c2b6493b820e296456a8c11183a0bcc60b49159f82472431548999276352a3b8d05b20c11c1660a891481431b1405043c58a2231920c8c7051319047e0c8811f0d920b44555411f83220b4408f8b9913260b445a4411f8322264c08f85c50b8617a41e2919d257a04cc5bf8fa0878b047c2b0819113260b4459480490e06078c2b286b70d9636747c484bf0fd600ac3b88c6503733ca478f83851e2d06468368191037241c407780fb05a24cd46e082a08373047c0c8906d05a21b2444c81b903560a9c029830105a20a4431c81c705421dcc6ce83c50c5506460c8906c92773afc1c68ec283230b4415380ef0322)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cce2f0862f05022bee06f8b86889b11345e78a3f04f62aea2c8cafb04f229f212cc0bf00ed073613685910399084e030808107da414a100c25904260802794c0db1f9e3602101c6b5269500f60e0803d0426080a6ffc66f1bfd18d631b86349e3f2a1400c4827838e3c7c2f8809105424dd42da8543104d32466488b6703f229fa78fcf1f004e179c792809105413c9680781509e3f403c0a884ef1e3d3c862388f6a9e3f0a840d9941c9b1f13a42f5822b1b1d3c762f182dd1f15349669280de9e370cfc0a8493582ba4c94118834d1a351f8e3f1927c8bfb17f449a482b85ba3a6a027c33f23b2150c9ba8d030bea4dcc053836b07b6013c4154f179f82345c1ec4f1383aa28ca788c0f9230d3c3e07c925a9e1b12ac9984ef99df2468c0ff4f098d061aa277dc58523913be61f2880a9def1c443b7845b07e64bac0ce4e63807201cc7e880bf1cc52b86570828104f62aca570cae104f22e8a50bcaef142e28e413e8a7095df2bbca4a8bb09dcf139426791290a593b963618f869db713b484f4ed1815e057a740c5f51f092bbe1408aee951f03fc96f45a18b5e1682430c2a700a6078c4308d4c943b16a4352444d889a09e4809444d943a09f4547436783d603bc71b856703c60d9c22682ca8a373a041534381906e146c37743678b5640dc2da8367070218aa430c545023b1a2c08e802e906f17dc2a381e10ad9146e331886111e50cee27584af282623cc19d8446894313b425584a1106e3eec72d851a9a5f025c00e804f1a5d389e6818e269d9f17d42a18d8e9c4f4e7c2fa833f1c4e3eba75bc5e921451a6e34d854728353ace29d91348d374f04078869a9d3b150c9504e998bc6180c74c4e9b8bc63a668f58ea69d2b3c8487a4e9186620f6a747ca4705b625d2745c11303ae3c42743c5c51d393a0e82a834485970b2c3448d009d031a1436086a7024e0a2a73fc5ff0f7939ee4bc901893032b6c27189809ce340cc7574e658d8216e43524e5b8bd6029c1de809c9c87182c76c4e418822122c6ed49778bc225da719c60323f538be27883d89c1745ec9508f89032e168a702ce95173536666cc848d0922292a399d0110e65207619883c11039380602283e29bf717b418f912a9af70c7c85a4d738bfe10e2694c63d1f29264e2a4899299c72a1400c85eb015a154c7bb80911f991e462f58e0b0c9217ac19b879090ef4cdc97d4615a0121852048c4f5012221da62bc4f5012221ba411c3c30bd6208a55cc3c1005d2a1619080ac86d717ac1de92fa86cf0dac1b3436f8b8a16f41b783ac94570594511c231005d145673d85148c9308c46aa43338c161ef2105c5e5051d02b6347820b0032192411580ad0aa62a1419986cd213e137451182df0cde315c67143338416154c00c8649045602b4542906f0fe21efc55c82df0d1e082c2a980190c9208ac0568a85254a08c4117826920de1fc43c787bf0a9230645158375231a5034199912f1bbe35cca3d84f711aa4a2c1b886171c5d2a162a485eb09d20f0c719815b0cc2107469493588c93082c00c822b0d1e082c056866f0d261fdc3e780190c921b3484f84dd14462a1410580190d1e02b432486cd213e137451185270cde154c16f8ce2944702b410582511c85192651186490cde1a4c3f887bf05be2ae62a9820b003208c495280ad04a2390c3568a2b28d9288e324820b015a19bc34987f70f9e1fc43df85530032306451192a5046228ac1ba9075150b1f744af8e05289d28ae276881f095e4de470046498416006405685eb09da363c298866f0d261fc43df864905be094472186ad23321552324c20b003202b42f584ed1b1e15442a785310cde154c60c8f8f069f07446bd429384560062056c20b003208ac056820b11da0a4c62b906f0fe20b7c1dc8ddd15490a4e1058c5704164afc542918c815b082c00c83c3216a1924056822b041600647f2832514560b7c105801905264e8455c8041289e0d3a55cc20b150b179455c464984160064115820b003219bc5428dfb150a0b7c10580190786154c34790b50b82192455c4dfb8786154c34790b50b82192434987f10f7e0b7c51e841917852a1610580190786154c34790b50b821924515caa50cde1a4c3f887bf145610645b54a23964e2a6c20c8a22852746b42558292930f170499f46e5883a38cc2a786e51fc9215e42b8fe4906f13b419e84a109561bbc9eb852f24d240bc1ed425581260952105c20b20de1fc43df8dfa8417261c72088cf1cb6400ca29906f19e620dc16894271f2e1fdc3e78a8518fe329c702912f1942082c631483781be17e49de9455068220da72dc8cf16d9261e83787f10f7e261c6fdd367258d27d63b390a8930f261c72088cf1605261e06f89870aa6390472d8b0920de1fc433782dd24e2384427089f50a6a43ec4c48a6514fa50cc54349f5a0de1fc42a98e411cb62c244c382dd1c2249c406f88cf25564ed461e49898cde37ea4c3ce5b1c8241bc4fa89870c6226224face411cb641bc73288cf13e93996337863121f625ca6fdc5ff1bf5396e720855317310be619e82f89733076c5cc906c9caf03247ce4d2989d217ac72b4293878617ac24c833d0526065c6944e579b1e38cc950823121723cec30c49f7990213844fb4e43a0de1fc46ee918d0bc22ab2720c5531cd538e620e8e33a54245ec2fd920298af) (ReplayFast.packedGroup 6 0x497a114cdcf09ba01042f883c322f610a41ef83d90462014474241e1845633cc0f0915909ba01048c093230cde3784192906f0fe240d42f884dd093d07866e784dd00824604991906f0fde203c1148cf303c239bc2d38df50a82493c1a68265a172459a114d32504521e7c1a690b883c313740209181264641bc3f890350d5a39a2020c26526460784020852722b101060f08e6f1cda1ab413293230ce21a4c3fb8dcf008217f41928fe519e5078614f8265264639b46e786ad03c245644a081d10cde47147c783250a6a1ccc67941e1a8221a2413293231cda373c2fa8d030a8210fc137827b130221ac8af923b106e0784103924f1b0a1fac12082168a4f39b46e78e6f127a33cc2a18d8e853f0a7ca08443f9b9e1ab471f8e4b19e617ec1e1912a853f4e8413293231cda373c35682810d9a38fc2938cf284cb39b4a0889871eb24e84140869f22b21a146e784dd059210fc3528ef30d6a099414f83df22fe0f0c67949878592504434f91591cda10fc2d8898701be39b4a08898104f61a7c8ac81d50d0a0a6474993f926763d2c6c090332371261e736869f22b2504426e88bd274208ac67985ff107241fa21fc6851cde261c21f8980930f0bcc737443f8cee14cc356822b087e33ca34fd41109ba373c2fa88a90d3e2a541648986952b17d43428cf11a0615041a6866522be4fc476949879cda4e841408e6f0c063cdc7ec8ef28d3f13742fa86bb0d0a1a7434f89870579281e34282c90d4a489c80d47358d021a8a2e8c77d2151116622c87b70ba1116665885d1194a23b465e85e108b1139e20e84e702021cd475d45d197e6281c2e884e3152a313a589c4eb24b52a565f88bd705be473c5be45d197be2c4c5f88bd7197a0a642e881d1054a0b7c1638b7c8ba32fa46588bf117ae2a5413c8bf3140e0b6c5fa866b199e331c62782a30ba12fd62f18f8a97d32fcc50385530cd22f7c5f44bf397e22f5c16f861d16f911666588a9517e22f5c476822b197a32ec0eb828108b20a1a5f8c8cf19492fbe0ae8dc097d32a5465e827b1962075478e428586ce33bc162894123ce2e9c1424bdf91da3292387c5b50bde0cfc3878d2f1b5d1e8e33c85ff1c59161e1528135055509b62c3826d23c11dd63758558892b114c1c3885d0eea1e8c24a4b93a18a021a0c4cf5b03123d9a5c3ce37259d2cf61b3802696630c4487a4afb8bd602721b3c2c506ce4a92569c61d1a012b2e0178fcf15952b1e16282ca86cf08c42f4854301be33bc16289411a9a0374690861d06cd295e41e8fb91fb5292e2548f08943b1b0c7be49c38d02397246cc5e31d4d229e45388d913860b7c30e8b3c91b3301c46c851d183a037c5c982db231a138c2708be91cb22ffa46cca1d181e234411588d8943b147460e8a5701be2e4c83787f70e8a1a342cd81d115a60a6413c82df210e08840388b3d03de01ac47e82c7054e0aec28481272465203616a8f4b26de39c486b880c93731a042df451d8a3a3dfc60349879cba479a453c0df1725147628e8b3c8f7b1a0450e451d81be0b7c5c940b38a8216a43408e3d0a3a02cc136837919cd166e0f3868c8667041c33c83330bf61ef460b86930fe240d42cd47bd8666044c3de88ed18011ef619981130bf6041c33c85331c3e1ef46848f8f09f2229c2ee8bfd294a30123dec7bd18350cce2e08333058e3cda2cdcc0b1c8a304a199c1070cf2300c34987f10f7e0ccc6058f4118250cce382860b130e3012083c10717e226e45f7859b054a0744952833317e526e62cd9267158e037c5c382d90b36041c78382df16620a9415381eb01ba479c71b82bb2372065430e90011bca4d544dc8bdf17ee138c83a85df10fa2fca2cdc2c71e7510fe3058e690faa0af43e6929a820f2bec21f8dfb17ea2fbc2f081070b3617ec1158bf3050e40d43f09029149537ee21f8bef0b3617ec3078bf30b3a2fdc33792c30d25041e0838ac69ad717947534107887e2fbc2f2859b0bf6037c5258b8703aa041c5fb859d17ea37ec75348c99ad6086a2cec681034b16b40d24107887e2fbc2cd868f020e16743078bf4887f166c2fd8f3b0d12037c5258b8711922b1c13c843f17ee1a340e88d5b210e2fd40f785a724be37d221fc6890a8216a416482a5143a078c0f58ea90d6a457c2b3843f1e9537ee16c87e115df1d2475048c983ce49842d4868d17ed16765f985350bba20a22cdcf3b01be2e1c52586891e662bbc5fb859b0bd21a34337859d119207442d381ef210a2fd2577cf3301be292c1648d8919822b1c57782991bf62fbc0ea8e931e7b071c81381ec9bf746c46734cc18592152434482a7045237ec9b7805319813cce06f8b8714962fcc79e8f331b1216a45fa8bef0bfe226c83f4f3394962fdc7998ac70cde4b4c87d8bf50b4e2fba79ecbf31e7a2fdc83787f10f7e16745f78f41a58e387e0e893428b3b1a2406f8b8714961504930868d0b3a2b1c0e881ef1c3d3cf61648d8917ea17fc79b4f3b9662037c16f8b869e67037c149868f20de1fc43df934303a2079c5f7859b258e2fca2cdc10717ea292c5fb8bef20de1fc43df87f70e8a166c1158ac68b3749f40ea841917e62fc42f380df0d1223245c381ef243d041e5fb8a4b17de189c08385c520de1fdc3718f330bf6180c2ff8bf117e61524344859d0b3607bc7e0912b0bda2b1c13d81d5210d)) (q (ReplayFast.packedGroup 6 0x346475880cb1a96022476283571d8615648f986e70de208d411c87670f163a24859914904d63b2a222c0a7001a029417f8e5f1a323ac40658d4b06ae47cc11a82391d12015c15085651d910bfe0658d4b006600341ab930d0dd21bc437a878b06ae3b0c05b80a30db6021c2038deb07ca1bca065c00d06ae3b0c05b80a3019603446de8e5f05fe3af4222816102c637ac127935508cf3b0426083e513ea07fa222c0cb1b7a3b0c17f8ebd01a2397c1ab80b70e361be437d872f0f16101c04d90a085ff0bfc75f800d014e0c441cf83791e423b2217fcec307ce034472f80cb1b7a0224762800d06ae3c143c38785209e1dfc37a86db1bd60bfc0048361081b115c1eec1231c450bfe0658dbd01a2397c36d8deb016e028c04383dd02c213049aa40898daa0bfc0448ebf1b7a352c76183e70dc10f7605b80a30db6021c8ef879e82d3156437487690dce1dbc01983e70e16433487486db081211140b4816b0bc60c3217fc0891d7e0d5c76180b70196033c6a580d51d7a014417f83dd00e600d47648deb074a110c04788be85ff1b9c04480cd01aa3af472f80cf1d623b0c75f83e700c20d5c76483a505fd0e861e78ec085ff0bc406282ff116903560678eb10196352c7618ebf07ce0d5c05b80a7014a00e489180730ae21b9c37887670f16035431386291d96187c135c5c7260e175476040d59d860f9c1ab80b70819022600680a71d9211a41d08bc7207901ee1d0846d08ce479203ac3a106320de42338810801b3b0c76383e906ae003475f80751b7a1bf472f80d101aa352c758803304d63b0403d808904e21fa2135c0d11a9600cc06a85971d860fa41ab80b7080e1fa43c28d3f0dea19f411a826a8eeb048471146fd80fe018476183e906ae02dc37e90ff21511bf645e8d4b01a6096c75845979d96165c75880d31a96035472f806106ae3b0c3f186090dfa1e1c1ab87748fc7352c72f807f1d860d5c87f86e70ab1165e03f80611d860d5c12e86291f3636ac3c38e5f0dd603443f14075801a3afc76380751d82033472f80cf1d6201847618ec706ae096c2cb43dd9a9634fc1ee8e8880eb3b0c1f48357016e426c76183e906ae02dc03a84068b0b00249864075819a397c0658d4b1d860d5c05b8529019e3ac412e8ecb0196352c761808f079e09ac75e8d3f00e900367638585001922f676183e90dc30d5c05b909b06ae15622c2cec307d20d5c2c287870dd6096c75880cf01a61f8c6de458586ae3b0c05b8406801b3b0c76383e9001a36f406580cf019a3ac41f58d4b1cbe3b0c1ab80b70a53016c3c387830dd643fc001807287d70d5c76180b7081a3e6c3138ecb1d92161497f400d9d863b1c1f48357016e01fc0068e2300ba062c7ce400d80fe3b0c76383e9016e003472f80d11a96016c3be852880f7352c02d807f1d860fa41ab80b70ba1003603f8ec31d8e0fa41ab80a507d61144294876721fe016c000800d1a96034c758807b1d8202241db82350472171c8a48e8880f7016c6a5807b1f8114a61ab8ec3016e42a21f5cec7030e01fc76183e906ae02dc7ce819b06ae016c6a5807b11be238c237852c86af3b0c053838306ae3b141cb83910716352c75e8ebf1d92034c06580d1062207ec7588dbd1cbe0de4765862904ba0fac76381871ed614a423a805d1c450fae76183571d8a0e5c6a580d31d620e2c75f8ec907223af40fd8ecb04ba0fac1c180d11cbe032c6de807f0c5202dc8878e2300ba060c370479f9bd61bce1278ec086af0d5c76445299d860fa403f80b70dc10d5e4c083831d86029c1ab81fb0b0a3af43cf8871019603447608dbd1cbe22f43798767260e171c85b43579d9614a41ab8eca8a533b0c1f58981070602dc294927b1d7a3b041c980811a9604fc06980cb025e397c7588dbd1c4622f412e805d0306415a4c0c6d5113122f636d813b1bd51b560658dbd01a2397c09d812f1bd61b54711424f82c203741274837824e388a3f1c5591a951e7e6a58ec311320e4c8808ebc8e6719a42f08800856b1e0c39480c103460a0415a45fd87ce030c2038787209e1bac9854229812a45fa020c2290bfa01040ac82df1c091b363609214845308a4020815922e11a7e68180de8bfb0c8402045cd85a6488406f429f9a060542114c61d00810786342849a808301041149159015a4c8c0f08e6d0be213748d941e183c217ec6e786030bfe39bc9dd8cf283c301041149159015a4c8c26e81e119e60a7c9d088bd130222a42f88e6d2822149e3f18d6a83c301041149159015a4c8c26e942d0bd622a40f0429f80820b7ca164229845217d426e829f11524c8a14fc2290bea373c26e91651cda0a7c2fd85ff1d3a33ca14fcdcf02ba0a7c010843f99861a3214fc29f09ba373c2fa815d0d7638dc2b68cc3077e4c7214fc4dd1b9e0104a1685f504524594736867b06720d3475d898115aa5042114c041285a078616f93a0808313740209181264641bc3f8874903c226042f886ad0d6208a48ac9165282240ec9d042298452373c26e804123024c8c83787ef101e13dc26a887d1d5233cc6e28e6e8453373c26e804123024c8c337822919e60a7c3058e6f02ba07844c084dd00824604991941121f645642d38dc0853f08a46e784dd008246049918cf320de1fc481a81e10d5a39a40fa8e6f0b9a3914344853122b24dd42d38df52476) (q (ReplayFast.packedGroup 6 0x5cc72f803f02c2021c37c872f030a068201bc55901724362007c72904e6068a006c0d50242388c0078ec701aa00dc762800d08a2115c75f83fd2279003606a800f1d8e01cc1c1800d1d7e03740b991290dba13048558ec0801b003c7638193001a3af402a800306220ff405a80dd045a00ba06ac00d1d7a01cc0b480d4826f0bf4758410f8ede1c441b08017021d03567618e5f018e003c763800d1d7a00dc76280730706352c07b80771b7a1564044814d0de206643c5824f017f4c3c7604077818e0f3c760808107ca101c3c386eb00ee0844744905b056a3ac2044c0c7006643c2007cec300e60e0c1f4800f02c202fc71181231a96030c06a8e5f0112195206ac775017f3b0c01b8ec5001a3af403980bf01aa352a05fc00f02c23b0c0068ebd00e60e0c1cf8ebf017e026a007cec3006e3b140068ebd00e6003c72f81211c4604dc06ac3830316035475f418b8186062c7ea8ef70799003e01b800d1d7a01cc007819b029a05a61d48ec8801f3b0c06383e900e60e0c0918d4b080e061c06387870f1214a4375872f0ab201dc1088b0b1b7a09cc744905b1d61003601b8ec51d8601cc1c1800d1d8e0fa40b48e5f001e388c0918d4b02234c447e8400f830e031c1f48455080e1e1c007871505ca04420b4cec3001a3b1c1f480371d8a04847118455031644a4260850302661ecc6a586eb1fa104de0998d4a801b04dc72f8133026e397c7618d4b1fa21b9c3b3800c826f0c9401b8073026e388c0cc8123075a0ff423c8518826f3b0c0638073070604dc06e81970dba119c0af413783063b0c0b090a10e561bd438d80cb82ee36f201bcec300e6129c09d8d4b01963afc1cd8ebd1fa21b9c3b380eb006e3b1a075cfd10de21e2c1f4880a806f0ff46c581971d8200dc28940cb80e6032c1d28ec88197049c71181371cbe3b0c09d8d4b0eaa116c76380c700e6129c244838300063af47e886e90de21bd43c581691b7a05dc2678d8b218240b205fc0c71dee1ca49b14073842611140fd8213024e388c13584a9020e032c75e845100e60c2412c407381fe084c228813b1a96032c75e8039017e01cc37487690dce1d9c1878489008203941968411086e1e343cc83131d7e3f04760828917da0fbc07542899d7e11442448ec70512451426a866d0b1e15fc2cf4313842604ec6a580cb1d7a00e405f80730dce1d9c1358ef71d8e4bc426091df07410c3e109813b1a96032c75e81611d8605dc3858dbc84d7084c0658ebd01fe12fc09b84510276049c72f8d4b1c4602fc01c81fb00e609ac373871124c60abc07b80ad181109ae01c80bf08a201cc37386e90e221da43fe8017065d07ee10980cb1d7a07ec761425d8b8a3b22109c0ff04263b143f580df1d5e4f8a109c0cb1d7a000c109825d1d864fbc28884c11a963f44373876703fe3b041fc913d2426146212ec68f1d8a032c75e84511d860e4412e8d4b0f4a3f42109c68f00063b1c109868304d64fbc6a5426b9d8a11440658ebd00720e541358e5f0242440c894426b8f4a4c32109c68f1d8a032c75e826b0426397a135c1330242352c711839508aa041a109c0cb1d7a125475f8fc11d820c2c1f782131a9600e41ca80bf00e62fb437384c10ece0ed2109c0cb1d7a048c7118ec308aa0e4408340cb800601541c98ebf04d6084c762830f1d8e114c065430f842603fc1358ec50fd60e4c75f8ec30716041c20684571a96388c06181210332397c1e585190d0a0fe420088e70d4e3b0476586c1061e14743018609030a0fd2109c0ff04d604dc72f81271c46060c09d8d4b017e12fc1c98ebf1d8622641f3875508b63b1c1098b53062a0c5c18992f11d82130470591df032e1d9c28c8783080210247658d2706a9084e75f8ec307ce02fc25f83eb0a3a3b242b285a91d12084437386eb0ede1d9c10983a19b163b02109c30f042644c41db86050b8e0e821f5c5ef0b66355c30886c108021ef46cb426b84d604ec6a583eb1d85111609b8e5e87d709ac22883931d7e0fac72f8755106d0fae09b826b88a20e4c75f8ec507d6352c76184451cbe000c135444587ce0e3c7828787209e1bac2c2836087d70154001807c8743044c76540cb820e0e3c06542ff80aa0bfc820439381fe0d5e02a904101ba0bfe1888cc305490bc6025814c84d705cc06f881884bb000c9f742599d7e0c2c7e08ec083f70e4c09d8d4a819701f46a5409b8266397a044d3090e6100de26081fe801b44a426084d703fe3b02001cec304d636f404d8ebd00060f941d0400384d636f40658d4b019a397c7618357016e000c84d930c80070224228809b1d7a09ac6de80cd1cbe032c6a5800d1d86001401a80371bd63a240018ecb03f63afc3aa8e2308f611cc79441fb8112114404d8ebd04d636f40668e5f019e032c6a5800d06ae02dc23c81fb1c46482c0c18fb6800700140048003011211441358dbd019a397c76180cf1d6200341ab825d1f3602643c38e23209e11e41b08ebe81133b0c1788ebf07ce09ac6de80891d8a032c6a580cd1cbe033c758835705fe4c3412c8003056b016c0c280c505690bfe1358dbd019a397c0678eb1016e1bb4397859885e3026c75e80a706220de406ac39d1d91026e0658d4b04d636f40668e5f019e3ac41ab80d51cc61bb4378872f0f160fac04d82f1161509ae2228ebd014e003405282ff1cbe) (ReplayFast.packedGroup 6 0x31616a82a4817f30fc52f8281017a02fc340802915b603140f3901b1e960b240ef81e50d4a3ffc2d891bf027644343108be2818b297c14080bd017e0b3c7798e2b0b521a745f18c391dde031406a8d5d05823d2a06ac5e1072a0e5c6b440c58412081c106812d1dd20e3c6ae40bf94be02f461d80bf0d821b1461f8b9b0502180c16f8b45059e031477a826d1de503160f080bc817f02f405f802915b60b3c933851b140d02fe05e8b45041e02fa05ec0bd1872310405c8ce2817b3104014859b15b502e60148adb017a30f405c8c410b3630e49a985351052074406a40bd805208ac56d40b9988200a456d80b9045600a456d93cd187a1abc17582af11f623fc61f906f1b4a17fc3fb8d090dc6063412d862d07d2032489340b9817230fc01493cd15b502e60148adb188204dc2f0859b187100a60638b9b01720d9c0638b9b00520b7419089ca805300a461f85e3008202f436f80c71736037c5a286670cd2310461c85cd04d216dc42d8cca817b031c5cd8b450fe6344462085cd05a6216c4b380bc817302e46208041018a00a49c58c3e8173031c5cd80c501720b3461e8029187e01042ff823718724dfc52f811319b23a6a062c23502d102e65a28c3d005230fc0638b9b008217fc2e682d314be044c42d8967199a3a6a014c0c71736297c0148c3901723104542866f21f60d9c61e40b9818e2e6c16980df1cca1a1405c80c5168900a60638b9b0d9217bc01485b3272a2d142e6885b0c8202f2014c0c71736045c06f8941058a40c40148cfa822f045c063869f173505a616e80271395045e52f8c41168a031c5cd8c3b1ade1fdc3e79493187a03ae06f80e98a864dd2063c0c701d603a408b80eb988241bc0758c3d02d2179461c81730fde203c2a18c410d1a21f46a692a282e703ac61e85fb02ca08c4825416998820b6409bc0412319045e52f82d900824a146c48c3918760446299820a81d7177c16c804101d603a416c85df0222297c02082cf1b1206dc61d8c390a760a3a088c04101d7463462040e9987e010416780db84fa0b641758235054a0a640e88ccf17e9035606a8c4126860a4a06ad36f01972e6c063c2df1689031634080bf90b602f416f8b9a817b0b4c00140b98d021b042dc85f10c81026e2f287f10fee1fec3df87490e8a1d943c982450442420c01c816b006d021e5828b030bc6329a024c0491ada1e841cf8347074e4b04a028e368093012419a8087198501260438049170d021e19f808681130b440144087810e0124014c02b00523672043c4a7058e045c213809b090202241b690f5005604b499e80870bde365c35b85832739021e0f3812d267a43d496d80868137197c9674089a1ea109c096933d25b604e408b901725820d7c8d0808785a20a6400c8d2b1d15005600a80c50ea501de2d686cc80e70c641fb8fc11fae01cc36e910302bd01ce18c83f71fae21c47e08029003a038c2408b7f2531000e00182a6802f1c6c37b870d017a10cc86980170ed900ee06c8163007603a4856404d81b20672006d1b71f464dc2001c00300e6022403b8ebd009a3afc0068e2301b63b0c0918d4b017204446de83e907ca40b47638ec1024211e418c90e70795003607780771d7a021c763800d0266352c0758ec2801b021c044852d0019021e02e804d1d7e01dc75e807300060ff40cb86dd26aa02d476084c104ae02040438e5f03063b0c1f280c7203d021e03b8ebd02663b0c77c8d4a809b0d4c03b808900e6003400180871b7a0134816809b1c46036c091812124a2407477283ad04b9026e0018073010e36f481685f9001a13b40448ec500ee3af41c3835308ae026c08383d9075a04cc06e86dd2235026e0448109010e36f41a9800d090a14142868864810f3b0c0448ec500ee3af41c383e7017a04442038d4b0f0e048c82788251c4501de00684ed1d86021c75f80891d8a0f9c1c5809b0f0e1e0c37580771d820f3c6de85591a96048c0998e231cbe115c0c1810e8137021c75f80891d8a0e2c1f380bf0136352a05fc0871d7e0224762838b07ce003409181331c4641e472f852f08ae004c0c180c724ae1b1c12b810f0e524aa413b81368137030c203407781123b141c58073209e1bac3ae8457081a388c6a581210ab2397c03b8dbc810f021c04d8d4a810f3b0c0438dbd01ba02e60448ec5072e1564378878b017201cc20383e907ca3b1c36e8ec0810f02247628073000640b4761809b1a96030c1cb80870f0e1bac108824b1d11026e02a8003073e01f2043cec301123b140618397010d0226006809b017e02240658ebd00aa110c17f904109da17d479c92d10a823312065cec30112026c09d8d4b02220fa41f28ec724f63b0205fcec3001a000c03984ed205a026c05f84ab092e110c9c640bf801a000c03984ed205a04ec6a580bf1d7a04441f48ec70a3e3ea205fc09b07360d5a04dc00d0276352c75f80891d8622641f380c302223af42fe84070ae21e1c3758ec90ab208446de8e8907ae13b42b291ab0b81022625c800c80e701cc0654087879e02fa039c16100e63af40438d4b02e6397c7618089070622641cb83111d8a03cc96a408781363b0c00680731d7a021c001813b1d8a05840cd852d01aa3afc1c583e707ba060c9b18457021e1ca206ac39f221e0bc2043c0bb0366397a039c073017202ec04d8d4a80e7)))) (q (q (ReplayFast.packedGroup 6 0x1b8c47488eb137e138c2708be517f61b9460685ff1cee38fc3168289831a0fa412d8e5684e705645fd84df1c9e2f943c88c0c81eb0b6c07a89be839f229c46885db115d03d6337869302b209cc5fd8d091bbe17ec5f28289020e125c91e909325120c5c0e780f485131fbc40787f10f52133489783b311da229c7278ced181a4c14605427389de19bc35e82730d5e0b641768acd237a0514453427382b22fec277866f0d261fec3b287f70dc609cc5669281114e1b1c8b9866f0d261fc481a943b181a41d426185ce84e7055427782270bf202547dc83e3291e2444a398d8684db2dac16f8bc284d742945b8425d8b4e264a059c5ad1d9a4f040594259a5c200a212ac5330bc2180c4098815102e1efc3e686e328421dec1c2862c849f0a6478142498d8216b49e542458d261fc43a487d684830cd490c4103867a126437784ab0206080c20e902d205e4f6a11bc2df146108ce9dd90210afa2fba116d31d1d0108a645386231469088e1688002842f259c0ce409b8fe209e404d8ddc842b16a4930421185aa3eca106c6031c95082e19f84a4840f081c55742098a6a337a0ecc34303b107ee2db92da83b316ac87a41b38b521cd208fc3671509035e2d98ee0812f43cc2b4408f8bde1b1c7c2408b8bbe463200ac08b002a023c45c8159012e047c98e83c3077e057401780d71986263206bc6c10d920064181931d07661b1c02080d70ffe32a208fc01509d2214487240d797a2033616f8b78812f025c00f80212095025e04788b9002a4c741e1815d077e00bc11682c726f5022e00a80ff0151005600a834b011e0d24150881e802b4e940458015011e22e4363815909d21b042f88097078642d410682310542479c57d883d1d0a05747c49055019e0cc418b8acb2476351c81f811f14b202b452840978116023c150820881172fbc00ac8b90be2025c41e808f0d8e0564274809d20aa18dc31e801506a6010419286c90d820334106808b09b6103c3308663084636140e581c70b4a06cc9ba8e130606035c22c41b380821fac10b81b30cde1a4c3f8878f086a297a0d9c45914e60d7452c40cd811e22e42f886c702b213a404b809d014e20f402880cd20aa056c31b863d00820c9436486c103f61464742842302ba08c40e581c723c651bc235847b0d160064181845901ae0cfc9f1821703661fd206bd07d21a2200494887c91cd232d204bc8b90c7a13a49d2820b0422057468d81c709d2057468d83cf0776161c06b815b03b100569d28015079e0eec10a8097041622e431e84e902ba346c0ad81c70b0e035c0ecc22d0169005627488b90d8e08540ae8d1b041a025c10586370c7a023c0ac86c10be2189c26d883d013a19842118db3014e36140ec81f5038e00520ecc39d26b900560ec8cf51eae3b547a38e7d1e020fc402f8014842b025c10588b90c7a023c36386c90d8217c40ae81fb005e08c410a41fb91721b1c274808f042217c40ac809d02ba3e2421180a50c6e1b0401694a106220cc418b85c103f63e646eb421589d208440ac809d014e05747c48423005e3efc88081f5038e478c0ec868b0032084e52382df1465082e04783a9117e082a04bc08f012e05746e090f904174f941524097a74a17c404788b90d821b24363820b012e0574020832502b251bc109802d2782470419883171f9e479c6fc907d03da11ac7558ed71eaa364410a877125f2257c05685e525222fa2109c15d005e08c427488b90d8e17c4047820b012e08440ae946f248e056485b809d0be2363452b409782b23e249d28097107a08461e183bf0b05082e105820d8be20f0c16b815b0462022c309420b97de023c87c820991721b0483e86c700820c9404781590d924d0c00c830321a233744038c9f19522a243e1927c840f3c4c5bc41fb8d0e1a0c2e041b7846639e440d401581020052047c08f224106ce22c860b152d023e0d984e90d8e06dc049815d03f6056c364808f045646042f882270446092412585a3005e02d432194a111664ef428783371f9e1fac25f80410b820904906858b042e006452c8a91152e29cc7208a6683f706cc27484db085239cc0dbc5f1107906ce2f883bb077e056c1468ebb03ca09520d1c4f50bf208a20d0c3710d0e121c3318b4882af19a47e3880923f207443ca920e820712ac8d684a081fb10740ab8e3902061652003c007069217d427884af01fa040415883e3012e348c717419d83f2000a0ccc9e306ba27120c8c6851e1502f605e81910bb617843568199210203940ce8c451c9231aa0cec22b032106661158b74817b064415782930bc21ab406f931505a21a3c05e8c5f20d239220c8c5e10bc6189c584819124362bfa0c8c5e30c4e17845848abb05be2a9c0c5c2c72549061633884b50aed05ce1b185730a2e1dda0b4c6c123d9032e2d59024817f0a940f281df054e1a1407780bf097a38ac47e828b144e048c7b983ac817f146c342926701961aa42df880d054a077c0f282a701de146c342926726b62d2c7cc80bf019605a4660826d256d05a60e8816903221c0c0968d4082d32f9428e8b8523a22f9a065c2a70d0a4e4205fc68527221aa2014c0bd01960b2473d8b9b0a3600a456d80cb017a0b2415281d1048e02fa08bc2810bc249e43a088c881972d1408b885b019602f4169813792ce000a08bc0bd0b9a032a06ac39b2601) (ReplayFast.packedGroup 6 0x94c5d789df20de0b6c3f88ddd066e2bb463a90e7294a0b0619882c087030d9419e834500310db629a85dd107220a21b2c33d0032187404d808b000e07a43298c6b14da276c11b82db1c2e463436385df15d24484160833121cd0cf6467808a86271b2c491409b867a026c045808f09120d942468673091e0c4c5f389d1262a340c5d08a6312760b6c3498d090ff613dc3b2852d03364a52189c3650136022c189833d0bb619cc246809b070215e21b2c33d01360d9461385db138e022c337836d0703037c0038fad05b641d21b6d315172e08dc52d4365811612441898106867b026c045808f0a120c4e2cd83988137026c045c09501161a3c68287eb19ea0c4c00c8f1f1aa6166c34681eb15ce022496982b11ef10c4e30e934320de34cc0e887f105ba1efc57392c70b36354a045c0070116166c04a8d05274e354a045c095000e34140458ae6812b03fc80190810031001e2448095000e3fc40bec61d0031026e2448036803710c46dd4007812a122404d800702fa006c246867305f23784192801b0ce61a4c3f8853509ba22ac3dc89891ae617e44be42f9986613844e8417d800e026c04a848902fa19cc24782f90626378419280ff20a10c4e18989c085f3123c27082f917fa0c4e07f8f0c85f302b433986930fe21efc8da92c682fb026c0be80070a6a02b435682a903a220a2003c09b0912001c00d82f90626276a17cc01b09c20c4c62c401b93ae307a003c00701360254244848d091e0cf427082f9113a100c98a8d03011e0dd423b8c31003630d217cc4e1062603d4493892905f2096c644433d867a26ec4f38a8f13910cf619e889d08064c54681808f06ea11dc4e7801b13a50cf618980f5067a0b044ff84f922250c4e0808fe1084210fa003c09b012a05f4246848f062613844fe800713a10c4e5fe8c8718660c4c1cc417d93be138462d409b89121a3c04d817d0a42094a0bec09b09ba12240be85350cde41bc6f087f1064a469c00a85091ae626242fc8ac482fb026c04a80df06da36647d681e9046e023c284409b812a39640be809b091a0d941c1809509120e041c989031202310c12d83959062385a1c9c383011e340c626890502da096a1c0c60b0a760e021c8d31500310e06339906f1a121fdc2298da286cb0e0c04a86ad188a2424485808f1a0631441448c4a813705f42468383012a13743568489015a41bc1a28909121641e45d0809b18960a2400a8c50813702b41c1854b1c3e439c531809b11c10d1683787f10f7e3d020bec383012a1ab43588489235a0d140be866f20de1fc481a8381209237841b283251852442c41883b31aa230921c0c9df09c6309a1b2c6b1209223e447a825a868b122404a833f235a023c1c084dd0d5a17d468184a5068a19bc82a941508760d9414091bd127617fc27189de870327842718c2886cb25a42718a5a812b0d9404a804106db122429043658082122471883651ca201021b2c09500821374244849d01f2113c33783251bc201041a48760812b025424489d9091e4ec468492ab0082182c2ff812b13ee16bc6f140958082122404a92ab13ca276433784e1091e1a4c492892117da1fdc3f7825b0f9e203c52182cd1bc616bc095409586ca010426e817f012a17e41b6876107c637fc6314365804e0d921b6c48f1ca22fb21b2c04109ba122495589e513b21384247892512422fb412d833d148617c46f18bd90b5e3a0a1b1c0fd114e09ec7a44261a54a2e9a0b9c26102e50d7e72a8f31024a38521abc953137228721aac2d90bca1d2497a9278868f4ddc8e143438d02408a19bc669214d026e16c809a851b079c9b7425b8bb641bc2ff8da50fee342412d86e3051a18b211bc2811b4902fe16480be80eb28dc5708299170a17a411b802909da38041ec8b410e960ef403a40d58cc23e02059c5ef1bea0354059433590c20a92196c2a7054a071c8f3815d00a64832055c0ab150d00de30e891e806700cc01b43178cea2b52189c34307010c3e2768e5a856b0b6415a42ff8c3a185217ec4df22090bb62798f0e85af185c98942cf8bb636fa166c6770f890b062f88364856b178c8a942b183d633ea034c5f100d108de02b88be837712cc0dd40ab919e291411b82b51efe2a6483787f10f1e24e453882b112e639641638a6501560a9a15ac2b11efe2a64837897314fa1384163912f227629c2158c61d1462233c16f8a4481fb037c51a80fd149e3dfc5124293904e3dda114d23f0c5503f606f8a59149e0a4c4b280fd20de1fc4114808f01ea345427084e3149a39645244229a0de1fdc37187f3142628d433388a704524a042f19387041a38fc2fd84e114a629549dd8a4c855b166c07a40fd946a0a4c4b282db149e13b452c859b01ea051407e4293946a1874512428f8c3a338a07eca59114e17848c680fd1492137c2718a4d02b2259207ec55314b2229c2f0918d0b8a0ab407e896509c2293452c906f114e1b943188a5481fb41bc3f7880f0fe21efc45385e109da233435a8c671ae6041c52a80fd149a39342fd860302ca294c3448549240e4b8a144d06f0fee1b8c685820d0512391a146c0c907d21742139d1e7057903d660088ed01e9073e164851a81eb0a3459b80f51efe300207acc11180219bc13981cf20ea03d4146c0df171909ce453866f0d2609cc35688a70cde1a4c3f7880f0fee)) (q (ReplayFast.packedGroup 6 0x1b0c049808107420e9c3cb892b074a05b404781b3125e12b40da890c874f020449684e1036a1334264890b0a4a24621d2c0810f2e4544495945f125205b40da86810b5a3f9c48143a1825602043d3839d07421e5c495945f0b3a05b21d0c09302d6234c496894b05b61384399839f91da25621cec12b0d863a021cdc3810102210c1ce87ad0fa20e6c424879722a2212c0478844873b04ac3618093070220fc04081b5287220ea1cdc3810bda210c1cbd2ed02550e5611588d287271ec4393900c812708ac095816b09d217e48d588c5025613a41c085f9235646040498663085210744a1893f00820e4c16d8842872702043cb87c90bb61ffc400866b1d7621ac481409382ba024c33d867702da0e5433686510c9604ac27485f92356460404089430726010432e893e8127024c27b812b09d217e48d591811286020449f87d30f2d0e4e1c9945c872b04ac1c082db10663d2c9b780531f31024e27484db077e13a42fc8ebb01260e4c43785f901260f8c1a68dcb27310e4e04985f909d2381a095c381109e0e4c09584e3128e243c1ca8895095e139a1cac3930702213c09584e3121e05ac46d839512ba020403f82b50e8e1f243cb885712b504ae1c9816b11b60e544ae8381109e0b6c03f812b112a178c15a874f0e9a1c940b880e5128e48ac698890e82570e4c1cd812b072d0e6e334866b129e5264487439782d6236c1c0884f05b6453c0b588db0702213c16d807f02e2039484082df11610e4e0b588db072a25741c0884f05b6020449884e107262254115895b0bb6186a1c9c07f056a0e4c3d38746872b23b44a3439381020d5432784ca86ab0b6403f83548703403c1c0861d11610e060b5900f05be236a1aac5e308c50d1616f889e859f01fc4ac82b511a505ae0b5895702d602041a2895b059e0e044a7808f12ba0e4c48783550fb21e5a1c9c16b059e211a1c0c2cf068a256c0b591510fb20d54423890e859f1ae42ec834512b60b3c427816b010201fc43c8381129e5054047889512ba0b743cb827b235d0e0643c85d9068a256c167884f22a21f6c3a8836d0bf222521b6c07f05ba383a1aac16b0d9602043d781b525b224c21a2d21b02d50b3e0b584ef0d96418c1379003121e0b3c44a8345213e256a1a2c87901020d144a7808f12ba1e5c3ec87af036a056449843458bbe01fc0ea91510e4208fa167d0c302d7251c0aac979011504ae00a822b12ba176c4ad40c7818e0d5422c40c78c3a41bc47e812b059e1a340e887f10e920a14a278155018e26144b889dd04f21f5c11e8a050d5a005489789e8818f04ac1678155018e05ac047834504f209f40554345943e0a04588416b950609e458040c78d1a07443fd87650fe21d24142812b289e055417a83451602318411d807102d6058c72480c6868b04ac346868f27fe0e6404785c3278104ae2cd906f02561fc43df93430456074447e8c69258e31c2167d06f068a1fec3b287f102aa187447e8aeb14de27741678c68868b04ac83787fb0eca1fc40aa82850c3a513c1c08345002a0e4c1b6839515262c3c1678a02872b41bc3378631162243ec0554393802a363c2a8854f20950e063f88749225e1ab4270898512e240ec4fd43458fe21d2457b8a79190a09e416c81d50bca08f2095c61d20de0d1409589fb26423212095c34520de055411583810bba18c40958a0511da27ca095c2db231a04ac27088ed191d0e06646932114050d1683787f70dc61fc40aa801504560db41a28a931972280c0bd85e11666473c49d436d951632bc11b8cac82ab479c0aa81e108b1055614281552686079c5e581d120de1fc43df92c704562f4a0aac285178605547bf845882ab2f0c4768abd148205543478bd50b7a0a6413d8365858e3bca0aad06f0fe21d245e18abd14821a340f181eb011e07445ea92d31ab62f4c2fd85430bd235345d68ea10d62513c8978bb902aa2fe21aac2c9067b1a1413941ad99c6473c0d642fba39e02b20d6c1ad150a08d42a982a9928240c415041ad835a338c15482d90c3a26aa154c0410bca46320d6c161015a17940d682dd03a20aa48c641ad82c20b742f28c230082400c0d642a9855201020d6c2dd0bca02b46118da120de01042f287f10ff61efc3b285570a6206b416792bf1a9e2f0a167c355210506b602080251a9e2a0a080c497020206b490042cd967e0b7c5ca42c1a4162afc07e425f8ff205fc712408b85a6022a129c05f04bd07a62118f7a814315948df409b85f6345c555408b8d8a1aac04585b901bd022e4a481e926da074404586c5013636c435580df0b6e028480c8967033a2a020f4d36d03a2022c362809b1b621aac06f85b7203225245b4409ba6da074404d8949015607a40459019194e2dbca498907258d07a604d85532549026e36286ab01be25242db8c9c812b1374223804081171b1435580a101be16e404588cf1945022e36280a10d56037c2db808b119e3262045c6c501421aac06f85b726da07444678095258e022a04ac6c50f7e0b3c045d2a51941001e04a808b119e0cf4339848d0136022c24486930fee1fbc3e7880f000e07a43298c4514c20b3411b83951885001e00c82c706da0cf424686730d1e1a4c3f880190c3a022c00382531742274499482db15be3ae419b90e70bb231446ba82c0867b022c003868f067a006430e83650702) (q (ReplayFast.packedGroup 6 0x5c796404da09e1c5442e8f31025e013471d401780c6012c78c830900c201f40238dfd0e063a8c01880451ba61c6c1c286f701fa005c3b58f31065e04bc71d81d301b21b4a0d9c3ff07fa4f820b7c24d054105b62de85c30aca0eb2098ce2902623b8a0b5cc99150207e45b4416785b20442095c2dd0221047e13d8f8a8127524c7a687ca81031c0c9f6407f80be016c10f40638126452c095881f0102059c3a4806300fe074444582d9047609e4433408182ce04ac3d48749023e018c040807f09d64d340b5815922ae40140e8816d056a221c266888482db018c03f8893246202aa0b5c11f09d64d3403182eb012601fc0b5816d0fba224c4a680ab0d1a09e40e8823a82db024c031807f056a223434681e303d60cea0b5c2fb012504ae09581678456047a095c7a9023e0204095816b03a2059c0da816d110e13a400a815904663b3a0b6c0810f5206d40e8874900c601fc16c82b5047609e40b641678e92018c03f888305b208ec13c885e82571d24031807f0256059c441922d10bd059e09587a90e92018c040807f036a059c15a922d02db02ac00a886282cf02043d481b500c6221c00a815911261c5c417412b8f521d24031808100fe240c44681b5056a24a400a894c823f047c049816f127e0e7c49f809300c60bac00c906f0fe21ea43df811f0bc20204095884902b224b40da84cd1216319c48c412b8126018c175801920de1fc403f8749056a22442fc87f3023e17843338b33270a242c27090ed125a1074959812b02da3864a07412b823e1784049806305d6006483787f11666242c33387f3270a1384496841d0f7e319c48c87f70f9e50846d383250dde23c208fc09300c60bac08f894b20de1fc43a4812b023e252c047893e82570b3c2cd8890823f024c67b83550126018c1758019023e05b4040812b129a41bc3f887a91d52059c49781b5099a2434974891c82cf024c2158429087d04ae049806305d6006408f816d0102059c29886510cae1a4c3f887a903664e0c0478ecd025601042fd84cb22ce173c2ef90210126166c44341b38102005449481b5099a240c91e891282cf024c08f816d0102174c2fd812b229617c404087a9002a24a40da8903111e24da095cecd0b4e2e9c321411f810224aa08ec5db0f75018e0d9812b0fe240d4031811d023e076c3f887a90126059c4a08a8511da24da0b3c6c902ce0b14677826122520c120b3c09301022a1449481b50689047ea2f8093023e253208ec11d060e250a08ec0930d1a078c2cd80df0d9217bc2da80e9036d018e09580630fe204740b38093150a090c115894a8487024c2cd811c82cf40d40408796823b1fc481a80810f2e024c54287f10e9204744a588910bc6024c346887303a2059a08ec093150a047444685230fe21ea40408243110e06d444190ed0d96222a121c7ef101e024c11fce9d09d217ec0ac8eb5126904760498a850fe21d2403f85e3023a07440b3824310da0b744168eb710cd04760498a850d1a486c49b40638fe21d24095811d046a0b144a081d100c5047609587f10f7e04742f0903522a208fc040807f20620b144a08cef03be07444a8855702da14c43448665063e37340bb8f82863f1a248eb831f005d08fe049811f112104763f8874901260474162859b12820744031835506ce2242031c07f0bc6059c11f824304de0b744168063167904763a4807f128221b40e88f5d06aa252c4a082c52062223429181df06da25146fc854f02390db63d48081099a24a49398936868b400c481416780fe3d4a095c09300fe04ac46b834510fe178c42c827b20de1fc43a4823f03a207540b3435581260204410906e868b04ac46b808103661fc481a8797072906ce83780928257231404788cb0d8e04ac41a84ef012645cc469816fa0de45048a8416b8d1a024a0b3c68d119504ae09588cb011e2312095c12b01260584056906f0fe21c7c03f86af0d5a4c640b8412b812641bc3f8903522a2234c3a4885906da08ac43f409382ce05ac0b7809310fe0b74095808105aa21640d987230e3a1d343d39001054a22ec0e881b51d42230400a88d6836705bc0b5809302ce21fc16e807f0366039407f817109c622ea0d9d00b0255059e049812b02ce0b7c43d8f7f1115059e0b381b305be214a0b3c12b02ce0cb60e880c482cf09e40b782db00fe08ec0b3874d0ec6420a0b3c1b30256059c16a82df00fe228c456808f00ee0e5c452416784f204ac16a809302d6189c14c81b302de01fc6678dc31d260d5480884e102ce0d146f994a1280106ce09583810d0a0b2415f82bd065a33fa0b7c16b070220d40b7839302d60e0441a882d012620bc13c81b3107619ac095808100fe0b241cd884b05320d546e18eeb00820f4c8d5439b870220b40b58835012620bc095807f250a3624422839782da14cc3e3439382d60e0441a81b3107619ac049882f025613741aa884b0726073c4194393870205ac16f883483672584095416f85be20ca049c09302d60e6c0b788c5036600a48e782df114506ce49284e102d6231416d812b010201fc1c981b482df05bc2f6839682df04ac361839b0126020403f81b30fb61f6439387af074e0e741d084e1036a132427b83a505b6186c3ff816f0bb614ac4a643a582561b0c0b5943911750e86049816b0102230449482db0ffe13747d441b38256) (ReplayFast.packedGroup 6 0x15c48f3849a81db41bc3fb86e303222e8c0768ab311b228da076c18703222e8c03a8123174a067c44d80ec833f01d434281ef0935048e30185330bc20abc83781851a1608346d087f704021f3c371873d0ef6391c1f380c9024501d603a8b9f033e2e9458e8031146d067e0cf868f0b3606d20cfc075173e06445d18ab30bc63d84106407583722e9403a8ce3173901d60dc8ba50b3606e45d28191163a19d45d1819f0d261fdc37180190a922acc3468075146e3d840e888d9210e17ec0f78228837300a40dc8b9d0d8628dc0e08edb174107060c88ba30bfe13b47d48527156506e601481b78d8606ce16a87bc833f06cc5d2819f0d8600a20cfc1b3174a067c25e85b70d46197c30041b3946e067c3468191174606cc5cf86031ab6079c55941b39a06067e5ce819f036506d65ce81b399c62e920cfc4bd033e2e7c2d88210833f2e740c88ba30bc22c7451b82f3156608ac0498ba0832708ac5d0419191da00a20c3c59b1739060e00885e700d2467c05641758d120d9c0fa81f682bf30cc2ff8c348293340c034413f89f2285a009c3830025018e0318252825f018c144412d80c6096a094c0630ef9049e03190468133018c04c412380c61d7a08ac0631f95043e03186d08213018c383409f80c6027a069c06320a501a616382a5204e01a48f3868900d2015c0e2858122be1a2456940699d5e015c03480d3256e0202069c2a7054a004c069805300d2015c07f84bf0fd60f1415091b91d5200542e140d380d2015c93392b70b8101a634282bd1efe1a1403482a503be04b402b91e70b02004c153805322be37e411a851117da35dc8f9824b1ba101a6034868520660af2034c12f01be4a1414c801306c60a9402b8685002607ac0f1855f22be3dfc2888bed1de1015e16382a5058e0a9c0778053239e04240098069114e015c0c8861d01fa037c0028f311af2034c11a81df021e3bcc1408b95053a37e47d6410fa0b647cc6e9410980d2015c0c882c70026037c47e80d303ce08ac19940d385320d8c7794069a39e0b1c02b81911e6223f447687ea80af4e5c02b82c7054e0b1c09382ba80af1a248f34013858e015c00989b100ae004c09681e100d20a9c091813b1b2a131c040c5c1011e170a034c081025a3abc7c4805700260a9c091813b01fe34f40dc4057a686034c16380690212004c02b93d12102039407f812721be1a1434485c10229034e03482c70f0201a416381090026043c0698fcf0d0a0a9c9a180e5024e267408acf231af20e3c1af410f8d123f3c069d3ff268501a616382bb05161a243428013054a267409689bc8027004c1888359051601a4009831106b2046c08a8b4b00ae4d22034c01300d20c441ac82c70236507c68b406986220d64145401380260c74010802d063237e4015831b1f320dfc05380812392443434280df058e2afc06985c124ce3b740344013858e004a03dc07b06f103565a4854103d9004e1ac80d50102029c1bd8379232e004c15e40d5957e043c06a81290b820cd41be412986b21b046c4901b06fa11bc15f410f957e043c09485bf06fa04be430936e82532afc06ac0d50afd043e55f85c30b8a3aa406ac58d2371034e34285890b8503461a4807c817710941b48ce8816f07948e940a9810a0c02045c3c1009d021613082a480fb1b0c25680d50a0d01e600e808880e70a940e38b4880bb0ac40f58088809b16445de404b9a923cac55b4047897a022a01fc54310e22ca41b991c8807b189c16a835680771a047f9403183f2005e16a8136801f0b4409b400985a6173409b4005808a374c00b80a50146029c05b80d301a23cb4779800f00f20a9c09d8123000a08d411c8ea3038e45241508b311a8900160318e751c76060c02e8dd3000a05849aa807309823c9c1f280090e561e1437f92a904ee3ec2004c77f0dea0ed400493a2800b060c3f39363000a00fc3968f190e2a366c97b401388ea164a007cf23002e3cb41f380d11cea034c77980b700623cc41c580fd054e048c71d84570026060c087800e806304ec153401780c601146e9807d0e06012c0238ea31e3237f400b8f3500623c8c1f9804d0dee1cb401d8f31025e04fc71d8e1d1cea4f9c06c845b0176021438c819f0e023bcc11a82eb04ae0a5a01dc30908660e1c2494031802e3cd403e8047003a012c022803b00623c646fe8f31007a04a471d81750e261dfc0c7815f00e61304793830b07de0ed201ecdfd1ba639d40c381f0807701f40238dfd004201146e9812f027e38ec73a803b03660de201dc451007500c600b807d008e37f43818021008a374c0da837b06f204b422880311e6204bc09f8e3b007639d2018cea31ba615c4001803d1de61224018814902321dca018cd0d0252099c6dc401780fa011c025870300420074022803123fa005a018cdfd1e3205849f3813f0252064c7988e3b02be1b7426080a91e4e00c4791838708ae42aa018c193027e445c09490db1dfe44440968d9524fe3a5a00bc06300fa011c6fe804b1e321c0c75180310042007c00b81b71e460de423c84691dfe106c71d8f310ad604b402e80d90866434c4e68003136e1c240e083290d9d06de03e80471bfa012c78c8031003a007c0228dd3061206dc73a80bb032e057c36e84c11e4e0fb45c983b4836f04fc798937d0571005e1fe8016836b05840d980179e46))))) (q (q (q (ReplayFast.packedGroup 6 0x26b427186750d2201641928019225e3f945db419f855e006440f8231033e37a411581ec833f0abc00c823105be02b40c28bab0cea2edca34912f0d2212249be418585be0abc056818511da2f020c2c2af015a0b7c4d68019030a08ac9fe4185855e19d495a80d309c6006483a822b183105de592801902b22a9c2f182d90cde41d4a0b8b6905fe1374a0b8b69095617ac95d81772661050606f80690425041e3bc810881fb17a46cf921881eb12e4418403f807e050407a86c305aa12ec353868101be2e3c03481b281eb01a406f81b5171501ce870900b05aa351407d854d00e500fe06f803f00d2067c3e580fd020e524c07a898f05b62c6a083c0fd00d2041c2b881f7028103d60a08185016603d40e2832d1a5906160838571114e044c3828205030a07040f8419f80d2041c0e28201114e0814108811d033d084610081070ae21c1408981c183823362102c1070ae21c144538069007e1abc10280fd0cb6024c1408b1a840340d401f8107028202cc07a853304021abc733820593820b6c5c84201828202cc07a866900d2041c0e285710f761774100418580d2041c0cf403f80d208441028107030a050427a803f11520b7c5c84211820e081401f8b3a840b41140a0420181fa07de0188b3a83e3176c0e281d3a88a200201fc8a7007e05fc0d180f4820f08ac01fc1c50ae206140a081d305d607c405988a703ee0b6413e82050cee180c16f80fd05323a6410088d90cd6333c66a803f0fbe1a84668880f19a61afc27b8453020e11f40348b2e840b05040f880b3114e074c0fb827d05b20bac0e2857102261c1407e82019d360a6466b41f783a60b7c0348a9c83e3074c0e28571028203d407e816700d200c454e41e18c063bf20e9c0df0ae2050403480fd00622c6a0e2c1c501fa0abc2b880310281071626e8185028201a435d86c3166906160a086b9030a460445341c185aa05020c2c1c1030a037c034819f02820b5495241c1830a037c03485e9033f2e4416f8b3a830b037c03486270d721ad42ec81410bfe061407a891706c6196c0cf8b8f03670b7c59c419f8d6a06ca0c2c5ff030a0b0c3f0418581fa17fc06f85d9205235ac2fc8ab08283061433781c50382067c35886af01be074c0ac8f770282054442681e3114e0d8c349820d03e20b645c481e1171d07c60cf86af038a05040a888a7030a037c0e98363041a19bc3498f7703c621340e081590d622b2456781e1a25e2dfc08341d3845607020e2c19f030a037c03488d5015a0ab20e0c1850373037c0348018833f067c0a0c18500d205020cfc18501be01a42cd868d01fa07440cf8ab1163606e44538d1115de1fc20dcc0df033e023c5c5419f830a01a40cf88a7011e06d616f8b34801b166c03480df132600320cfc68d03a2166c034866f05be091454e41878faa0a1a0c2c0df00d20b320a0cce301e904c68218edd23ba359a091c491005103c617e8f71185100160a1800481b3074434640619f9e0f8202bc005137900d606f80690c4e08d414c8d2b1d0e081c16f8d5f148d003600686b7011e02cc02b85ef003219bc2a190f5064a00d403086910fe21e3c047941b002a00a4021907a81330b7c55240618d1a07ac0f1805709124f8c92e80f1239900d60478a3d011e02cc02b801921ea150c1928035171e35bc3f8878f002a506c5c480d323ee010a01ac68d03a2015c00c90f50a8617bc56b8269011e41bc3fb874517862c8c9c081f906b60874202868d00ae006413490f50a8617bc56b81d1244607e467282a3210e37c4771813104de05040a180d91a7600d43068098801b067c0c385ef0246150c31f85fb001a015c320808f147a00d60478057164619bc87a83d503a2150c2f78ad7036a35bc91181f91a121fbc1518185210e3b5c6ac8df1031a0b943ab86590a7a14fc03083f3006a030415b80d9024d06d60478bc2833f061c091805703260b7c02b90f50a8617bc56b808f16d602cc0a8805704a20f540f181d1011e35bc3f887f70ff61d243a28765166a2a944cb82792106088411d93c102c635147044193811e44e20c3c5ef0246150c87a8ad700ae19040598459030e015c0c8c08f016649320c3c543001a02cc02b8b95148e2cb49c081f91ab20e3476f4123811e02cc02b80191792023c091842f008219ac059815100ae006418184590166433c0598187100e0b7c3e88e691701061e05985df05be2e02091c057003202cc34d80d305be2d3a059c0b30b660862059c1cf02461edc36085b30bde364c059818720ca18fa0c3c5b327820f5416a81739ca6330a091c5b30d8246da059c0b31fed043e1018644821714ec2ba40ed82162eb416f80ec8217055422c8c61021e31a4542906f0fe21efc4a081d1258e042a087cc61011e31cc22c859b14de2bac969810ba43631c2076c0c716ad034e03a80bf974a41bc3fb819100722e8c2cd8b9d22fa064a03ac03900ea02fc51b403980722acc0768b9f00ea06445d182991ec2030e16480690b623bca01cc123173a06445d18ab30bc603b45cf8075055e22dc5d2906f0fe21fdc3f787bf0e8a1b8c3cc8069146e3d841c188d903aa1e4c319866f0c12181c2fd8f8f210e088429886570a6e14e40f780c3007205cc102928b0e761cf45cb810f01a614040858464824701d40768149173d03b60c88ba30c0601d40768ba50d0a) (ReplayFast.packedGroup 6 0x9ca044ca7716be01640188c8480b317348bb40098012320c0048059177e4c5403b4059801229fc03a8c8b0cd201dc001808915fa17940ea827901ea01641bb8f8a81eb002464140898012320c0048075191627bc03b80030972022453f84ed265e30dc08187e1102603d464b85e1205217fc0a7c22b192903d627684b901ea4d346d6845911ba3252081ce11066e177464b934d1929022639c837680ef002403b808881a301a470d4077807e01d4001896105aa034424481030916053c03b8c590c4a31ea0a7ca690c4a29d203bc2d500d2053c03b816901da005c0fc8b50829f00fc19582d506ae010464085e102ad040e16a896100d2040a068c2d512c201a4068810382061a0450e8028820729745a180311861034606f806901a207644d440d1807e034416a896101be01d400184e302be0b7c0819365029e376c9528bba82bf138c01f80d105aa01a403a800305364a945b141038d8225dc5de40d181be01a403a804da2ee2d7a025c04b009901d63db80090006040c03a80d115fa29fc64b844b06ee30dc3358e991a061162068c0750206000c2db84b103f646446818e271cc2010428880d102be19ac6108cda82bf31f453a8e9915e503460208c3518ba324c6478a430cd619e4721407581be00240af807501a20dd44b08bbe81a300240af807501a201c41bb40d182be01d4034819f01a20b7ca36419f85be0ee20afc0df00d20702084c2df147501d608180df0012000c0848ab7177a2efc4b080750cd63a645dc81b7176904262fa80df00d2002470d82df25da2d72081c00901660094044c06901be386a012c5b50bde52ac9ba8d03067e4f042a192430406500a004c0090aa602b40c5802480b3040c7864025801202b483787f1206a0094063808900b223b463f40898bba39a202cc009015a41bc3fb86e30fe22b1c00189eb14f62eec64985e102f638448e7815e804b00240568cff27a9002600481b9070600944938c87025a32244768c7a804b00240dc859b004a016483787f1206a39846498e691a06323a02cc59b0d1a06e42da8d03067e490c1ed82031a3a1c3a012c68d03c6166c5f08d430372000c3138e61231a016400c8d0301120c1c01240898c4e39840cf827b25a6083464640598b3633bc754804b041a031a004c109036a00240448058801304240da866f00120614346859b03a2012c0f281851a060692004c109036a071400492a483cb28ec1228a18838b166c02581c5156e2c842f1820d0292031a0e2c66f0d1a07442a1859b048a2a8c6a6839915e506d6337806901be06d45af8b210d1a166c0e88245154506d606f81850b36012c34681d10cce0b7c4d48ab71e3a01c41ba4109821201a406f81b5030a2d7a0dac0df00d2068404781b4838328ec16f8a28836b2d7416f8bb483671af42bd41a5a10e0b7c91c41a1977a0b7c5b2410980b20424044c68d03c607ac02780891571042634680e9177a022c16f93ff16c901669528e6b030a00261638b5e800700240d282db00062edc73580030012069416d8bb720da000c00481a505b62edc16e8af500b2514c6444059834a0b74004800315ea077c0f28059191629dc83787ef101e1fdc37187f1206a1e3c3578c8705b62edc5638b5f0126321406f89270d6236942ff862d1cee09d414182e707d213dc084873f19fe07f43cb81a10cae07fc00393f7086a0a546174003834a0b6c16e8059001206cc57e8bbf158e2d9c33d81b5054e0a949528053044e07441348c95048e000c6ce92111922438499a9241202a325a0dac1b300b2069416d82d1177d06ce05682cb058e02b20d2c0590012279c4f780ad034a2b1c4d441a585b225fc02c89ef0012279c056822b13d606cc9a14059836a1a040e08059034a27b202cc1c102aa26a402c82c903b1016600481c113ce05544d48059054a4a940e891d113d507060aa800905b62edc34781b5038a08ac5dd81c1177a061c3e0832d258d07062ce81b5836a05544f482db177106d60aa81b5135207040ecc2df1329070600481b513ce073c164936f0d0a07044f641b582aa016400486af05b607c45db81b5039e0b249b78685177a07060e88c64836b2c84049822b1775016651d82db12d500260e0820100b225fc4b589eb05b226a41b3899503b207144f781b503f200220ecc05912d608044bf81c113d60b644d480df01d227b413d86af041a340c0da40598402070416e82db15f22adc1b385e901be2a8c0f88afd04d208440da81d924324cf456c832500b22b92108ca19040b07e411141f185ba0b6c55b868f0b9a07c40da42018382166c933822b13d6325416d82d3177507060e08201040a085469289ef05b62efa102c20103821abc10282db042229fc5df8459050a024c5b34211a4ce0a341698bb91476024c590420584020704357896b13d227bc1468093132908060e086af038a06d430581f112fe25ac4f780b313da07de13d865a83e30b7416d8afd14322adc73d800903f22a8a0e2c1c505ba0b6c57e85cd156d07164bf89ef05b217344d441c18b8e1abc337868d0b3607ac0f18ed11a861a4c3f890351cd206d47548089003106d657b82dd13d106ce83787f10f7e074496381b313ce0b6c5638bb683671abc83787f1206a171c2cd81e31cd2350c75480c6833f2be449e8af6830b0abc05682df030a2eac0cf80d30ca6)) (q (ReplayFast.packedGroup 6 0x45f41158bae807b02645d4803d00f9026603e8961013201f40598bb1175e17fc16a92670532285c06c8ef501e6044c2d493c0813301f40598bb10bd2464407382d500d228e404c80d3087619ac9338ab50532285c74c8ef30b5203b204ccb1f147201f40df834919e20262073c07d0bd246ec5d4407d976603f406a8a3901ce2ad403e8bab0d1a07ac0f18baf00324b4c9ff8cf9176103f606a8a3901ce2ad403e8bab0a8601f45d58d0326ea03b46e38bb080fb01f48a540e781ce2ec44768ba881cf166c5d585e119c641bc3f88e1f01cd03d61798d6b01da17ec2a482d702ca246a03ec7bf03aa106403e80ec8133026407640e780fa3684076407d8f7e4b1c5d780e7176217842ae832501ea2ea48c7803f00fa0cac06940f58f7e4b1c5d78bb301ea06b41158ab481eb1efc9638baf01ce2ec4671855301ea4cbc3df92c7175e152434486650bc2157419284ed0bd60f647f28897211d03d6034808881cf09245d9818304922ecc0d68ce3156a35ec87340d99472034c335843b134e20ac55a40d580d20032068c18516d10266107819c80ff158448a406d9b1e4a8411890b90af9010e2748002801b02240388043011219bc34987f10f1e01b4047800d005101b6044859b0cde1a4c3f8878f0086037c14c806d00fe3bcc5708a1480ff1a3c044859b0372010c34681eb20ce037c0f1803f0aca170c99280d51b3a0f041168123013101b634781b90d1a419c01f849100fe08cc036409980060a6425f85111dde04fc797407f8a86363c2e18e950005003604481b90d1a00fc248868f02a20974006899d264a01b627f8002808741bc3f7880f0fee1f3c3a287f10f1e02242cd868d037207ac0f1866f03a217a42a180df007e08fc001806d0072124426f8043064a159c03f809904ba023c5e18b2303f208746ef83890365026604481b90bd2150c2b3906f0fee1d1434681e303d607442cd80df0d1e00fc14c85c301aa158406880d9013209ec93240d9a25e2ad2068d12f1761026613d895507a101fe3478a3d010203548978a3880db02242cd868d0cde01b403f8193015501fe0e8824500df0b7c507406d811206e483787ef101e08fc001868d0cde07440368627048a0b7c044859b153e00fc24887f10f1e022434681e303d606e42f485430b361a3c26f8043225e0c94550856716fe170a036d06f0fee1d143f8878f0112166c34681b90d1e037c15181d1007e03440a8825d011e00344ce8123264a000c04c82df04f20b8c1709087044201fc037806d132e00a413680431e2a377c0f9832701ce13ec09340d18d1a07442cd829901a20b7c55640d1a0de1fec3b287f10e920b6416f908304f22d340cd8491047608f404186ad021a267c0b18b6f1bee39242518b588187054c30c408999c6019a028cf1105da01441188b1480cf037c00c8067011206145b484af04624df2044c0df0186019c08282df0111030e06f8067164a061417f8bc0812f0564001406781be006401f8067012e034c837822b01ee2aec5928675147e05641558003104e377c5e786bd15a9025e06f803f00ce03dc16f80670113006411581770556209c5bb4067830a26645928b4709c60b6c5b48491003208ac553806711da2dda03bc18520de1fec3b28b25145a0064841822b154d0136001804b8a8617a404b83d52782071c742403b936200fa011c25519d9000e011900f0005008e03b80d10006012c011803b00324ddc026404b8046012c03b803b0031012e01d804b145201dc084404b8046030c0448543007601dc00180d9164234443fb87450b361a340258299156e07440f581e30442086c18b806b03de07e42fd8bb90c5603f491f803f0aca03547e0874a81b3030c0118089007641bc3f8874905be08ac55180d90fad030e01d80770341022601d80c30111034601d80c399c6008a044c03b009a01de1908002807718740014023800600ec64b802304560a4a011c0030076325c03b8c8b1b76030c0448d290045030e6dd807701861b649d286d91eca0d42061cdbb005a00ac010948e811336ec86386d923fe0cc41e48ded014e49bc7bb40778be24ddc03ac17f238500ee001803b191601d40bf80770bea0cfc01390a301a101de001803b1916213403b85450a8e355203bc03b191617d42b681d100ea32542ff800302fe2bf42f18027214643dc5df827d25021f843a4823c80eb00ec64580030bea01d402cc36b1bb2016203ac0030076322c1a683390c91011e4c88648807700ec0234059845e054c05a40479eee000a01dc03b0d6a000c04885530542000c0d1814e8077000c4669099191500c6195803e801316dc34288e4800701dc00480470012258400180310112002403b80c3231e01d402c804116ba19a416f8ab71f3e179401d804b1f15016602c8b5e8187022403a804d01ea030c0188103022e2ee41ba812b156d045e08180f50112030c01882df15462d84a36812a820702240e040f592c20022061c031001201d44b589e7135225fc13c82df132a073c14c89ed05e6030c4f4403180120b5400480771c56002403b80470112002407a8b21147600c45dc40f580123b9483d80898112002403a80031cf6073c164868526de074407a8961140e1b0c02081031902045c6328a7882072ef46328bb881eb00241648e2b00ed0226004807700ea022416486851c56) (q (ReplayFast.packedGroup 6 0x17ac62b8046802317ac2a493bb25164a7c7c99184801b0004003806f0112019c11782310012183c0088d710b5e190c0b280d10d6e3fd4131934e801308ac0004007800201bc0c540018012400c003806f0001001e000859b0026001c01c8027001a41bc3f88019006e28246508dc7160500de01386af006e50d40498ca2806f24f49698b008033010433380870f7500360038027002600340004013801203540008d030509002600085f50002001c00484dd0b36035483787f10cce340c27a8025010e343c3dd40098002166c06a868f000e05f401290ca800f002400c8001011e004c34785f509da001c06a8d03067e3ebc9ce90551fbe0ebc25c816c8013002400cc59b0001004e0be931501a9002627280010bea002489b80188013000406a8939097200dc1cc40078d1a000606a932f0112045c00080070026016c06a931527f9001e00980070002045c01c805f231a00e408b8001000e004c02d80890806138c4fe898325a600244ff405f80b6022456e8c45231a4b4c2018009188d016e020808913e24632009c00700020224a2581bb1611002632680d4800f000408b803901120024009805b0f6a001a02dd3fd02ea0a12003c007240a0224201805b09c62b7462292d3002a311a02dc08913fa260c969801513fd004e0208089000e004c90282a927f9004e84b8b0920de1fc43d480150112000c9fb8d0905fa172464d4009800e000408b8089003236d434880090082004c8c68b09212e076c00193f71a6a43f2009c08913e10026044839100cd000608b808920de1fcc00080090026326c04489fd011232cc06a84ed01123114271866728ae00645e6938511fa02f2009c089239e4cbc03340098112000402d8c9a8003045c009805f00020354044906f218600648e780090fe20224a3885d913fe138c03b8003277a439a03bc089225e377c63684f700ee446a000c01320de1fbc40787f70dc608d408b80391cee36942ed8ead046e0a0c13a83e9031a000417483130309000683787f70e8a0224000405f91da004a02dc4ed0289004e83787f70f9e00e4044801300b6019c00c8b690d920a44a498d831931016e06a906f0fee1f3c3378089002a4cbc00180291bbe13dc701811b087a0d4c1b88c990c16042a005c015000500063ac875b0e6e027c02f805b0002002c0ee821c802741bc3f7880f0fee1b8c0448039126632744028e771b4a3ab4141827507d204a43c1801300ce04861c18406802741bc3f7880f1cee00e46d28275011224cc3fb86e31d5a0a0c094878307d2004c20341178c3a0c8400c410d91e63382084c0d50b360092037cd0301a90036012800c80730224084810d28b6042408681170b3600e40378a10807319bc06a808f01562a3c25c868d03a200642f4859b0bc6048490c906f048a1fc401c8a411a1613dc616895f12c5048619f80d4822f04248aa810d81aa01e4086868d0b3607ac0f18ceb0156233c50d90030082199c83787f3270e0c844b6410d81aa022498a8a808213042467780e5200641bc3f8878f11fa233c535804104b1042606a83830112042451f8855147a166c681808f1422290405585e3025d042604481091502043447680aa821b1874044896f10d241bc3f880d5070604b4546932f0bd603e453090e71a262cca084c61d01aa166c47e83990d1a07442cd861d01aa042401280aa8213286c3378245147904160f5868c820717e4276849e8113022467190e719c641bc3f887bf01124d0c0e892c72102039430e810301aa4cbc2fc833111fa22cc00387f10f1e000c78a82f91b51040e06a808919c603f69a1881d21cd03e627683c1265903d62788e06815b136c001405191fa014202cc5eb00b101468998002803703e4028801a81130a3c2a980ad058e3cf49a1407791fa066c07a8089037a02b403b408981ea03f408182d1015a02240b58136811303d404484a701fa040c16881ab0d0e0dc40828483090a4d1474f906d1f2e4d0485d410582420a9a081c0ad030a2c9207ec0ad03360bac03b40f5834e06bc0d8861d0112006407b85eb18ae0aac15091ff044a3592079c48b007d039e157821708b10266073809917a241c4a51906c81cf327c04c90c317a1026604c91751401033616c80f31ee9026664f80e7013208ac47687f88133039c04c9427118e41f4624800309c20b6c708880110261f2406680ef044e08ac0178cb51cd211648708c6f0f4623b465b40cda1020332073cb0d01e6039c83e91cf0199039e04c800309c20b6c07340f391da072204ccc9f01b2056450082db1cb2312483e84e301ce2c34a5282df0131039e5488f7505be07449a18b7881b300540e4822b0ff102665bc8cb715220a040ac8a01045632d43fc85ff0cb611643448441206a38440fe8c490a624ee2004c009239e311a004c099239e01a401480090292473c6268c5520de1fc481a939f076624aa04cd1cf18a101f66be83ad007d005e00b85f7237601f200bc07d0132005a01ec01700fa00f404cd00f28f500f603e8ee51751005e03e803d1762026401e8bb100fa005c2ce80ec802f28e40fc8571055e005c03e4099839e2c7a01ec099175601f451c803d01b223dc8c784f7271e03b206cc03d265e02645d58a390bc2189c334807d00821b7c19b88070f821d0c3f080d9156a285c0ea927d04362ebc0f780f481b3) (ReplayFast.packedGroup 6 0x1b4271830700d202fe05f809d85be031a036c0f900ae026404780c9000a340c1838069011601ba02bc057001604240ea806d021a138c05c406d82be03e403694a5019101b607c90c300da17e402b800b09ba1ab42ff902908721f82036c06f09c6034a02bc22b0aa6042c0af83c30bd603e4939829900ae3f9441e834120aa404404e8d470b7a1524036409da3ce09a40e5854904c9015e2a9810b01f2057c26e85c5007e0c3c1e185eb22b63f9441e809d020a208c5e28045019e015c18a8165039a351a085c15f0bd635d407c410981f2042447680c8821303e42ff92c720fe1efc3f088d90212138c03790c30219042605c90c301a504161bc92f71165032601584e3022d012e09184e3006d0016064807102be17d431385c30096054431385c302fa03e40af84dd0016044c00291111e2e3d6c0bb84e3030500160be853b0c4e170c01f83b310e2172c7ad838b0c7200147b440c982fa03e4038815f0c4e1ab41c1833f273e4c941d9800b02a21b5c81a87e10faa1f3429d85cb0c5e032433b9235244a1dec1f9818d00c642a207ed32f01021a6a07cc041265e035206cc2df010d035606f8069010e026e16f812881170b7c01c401983ce176c6bf800a802b0eac263803e8023026c01f400b80164cbc00c810b00d2066a005c0d5000600440058015029d002e06a80030032022ca4380d50015022e00880d5000613942ec80d929423aec1a6921680230064085819b01fa022c06a80030022529407c4011802203f404580190216035400181050502439c9a182c7085245ac5d381511dd903f6084866b003206840b0816b033e03f400c810b0022387c7ba41a1812e035606a80f883370b7c07e40d5833603540ac808f029d035600c810b0336022c16c810909be19ac3dd88010fc21e9c00882df01fa01a47ba80e703ea075406a8099267a023c0be81e10209066e0cd80fd033f006416f810a8337066c47687b7027d066e08484df0cd6006430e816110021e9c07388fd01a9039e27c92d68003000407340cd8002033204cc0010131036600080d8828300040a04035800200d20c8c00103210666000825e832700041034185800209aa0c1c001033105fe00093dc82fb000422c417780022faa0bac0011d1d05b600093d882d70004505416380020c0a0b0c00115a1057e000837682b700040e44159800243420abc0011a55054e00093a882a300040eb414f800238920a3c0011c1904fe00087f8826f0004615412f800231e2096c00116b504a60008bc8824f00045ee4123800225d208dc00113f1045e0008a0c821b00044c5410b80022f6a084c00118a504160008cbe81fb00045c040f9800232a206ac00118ed03460008b2c818f00045a740c180022a2205ec00110e902e60008ae2816f000458c40b580022c1a04fc0011585022e0008b1681130004655408780022dc203cc001155d01de0008b8280df00044da406b80022bc2033c00114e5017e0008a2080b700045234051800228ca023c00113c500e600089a0806f0004533403380022752015c00118a9006600089a48023000454b400d800236ec84c80988013000458c85ff162d001e20e80028003003400080d5000e1a3408281e301163552003c00d0012004400383210531001e00383210019001e0448011000e1a3c83787f70e8a16f400480d5070600340b08039089a3ddc0e88221202200cc6e4401180120a4c006400f80560ac49fc400d81aa003400082c7001e420405b934301de077c55c8d4504963a42007c001001e003416380d5004a4a92007c0d5001a000407e800d000e031c00085eb01aa003400790c90022150c3468d4d0731004614c800d000e022434785bd089a0d92007c00120de1fbc40780070112003c6c7823f078613a433184db09ee342c64e400f801a00e40078dc700a2342a007c0010112003c2a18c9c801f000406a932f001a022400783b3009e3272007c00320de1fc43d480890d1e02e464e82fd0d1a3534521400d81aa0004006800f067e022c03c8d60801f00342cd80070022003c55482df1579003e007800d0b36001c008944f0d1a074433780d500320b7c4d78bd520de178c3f8932f1c22034a00cc007164e09145bd4011801a1a340e880070002078c082859b0a8619bc06a8383007235bc3fb87450f9e004400c81f9043a0304086810915c200dc6e382df04e226cc2718d8f000644bc6ef84fb036613f42054037801a166c00880d50d1a00e400c81f91ade07443fb8745043a042406087ef0eae1f3c337838305be2b0417282e70c06342c33f857b0cb20fcc15b845b081500660088039001a166c06a80250032371c13c8b2a80332ab41408a9a802300e46b787fb0eca003434681d10b36035490e8251001e004400c8aad1536342c94a84f713450066006859b0d1a074401c921d001e00446b787f70e8a088403582510ff61d940f18105000217a406a8dc716560bd40cd80f9114212e46a28146802300e45528dc716dd003e084800d80120224006800702d62da40078184801b000490d8007007202240c28aa716e623b46e38b76800f01bc0008e6b00de02240038067265e00349ab8153011206144cc8b4716aa056c271848d000644bc34a400d8d1e001c03780010112019c117826905ae002401c80b5001a00442fd8013030a2a9c6ad8b768027)))) (q (q (ReplayFast.packedGroup 6 0x1f44024800b0112018c192810280c7387c2ad4059830e049a004c00d00110146021800307b100860a8814f001605f400281f7006e005c33580588013002400e82850042005c02882dd00ea00e2028c009003a008400b828500a10086004801d050a008402f805180ea01e2010d2b5001205f400e8285004201ec06680df000a01440318e9903f219ac06340638bc619dc00292b5006e048c3358e111db238cc3f0818d07d218bc13f80630f06178c317827f07d20482028d2b50042002400e807b0bc605f414280cd0cee09a406f800508a2020401b80bd024601443358e111db21f2c3f0818d05ca024413f8e330aee15ec1f4853d020e0422048c5e30c5d020674c827b19921454666407b850a02ac03b807585a2000202cc17d0016053c0a88eb2803b00240be8021000a058c0ab829900b201d405580b7024e059c04c8543003a01241188df880eb0014010800902c6055c14c805900f619ac03a85e302b6027c2a1801d04620b7c6fc807880f7002495a80d305be4fec063407582ae05f40028163100e1b8c89f405982fa002c0a781510226335c0e940098012016400e823116fd016601080090a8233146f790e119860aac4bd81f5267a03ec09e813501aa142c3f68c1508e214b2024c07705be049a004c021000a4ad404c907d02b60164005804902c6201c02386e321ba017c004817b013d012602c90e10d0e0124332854d1a8a41c2024c427009201d483640598042056c95a907d21c24a9411882d102ae02040028163069e3e2a023c0ab016e049c0ea8f748043011c2f380210d0e4384a15860f083e152433280691326037c66292a5046208bc5bf8dd705ae3514428807b08ea0aac0988f73021d0086023805901d6011c02c854311da00846a68191025100862a180210bce417c15582a523b203bc092813d15ae12140cb918880bb037c02e906c80b3011c9528059013205f40028091024604440864091808e23b495291e7013205f404882d1013e0b7c75780788123001409580c08103027c16f904b00f101661688162806700cc16e80b8808f23b40058005256a01640b180472856026404080691fd634b4018819305be034a040c08103ea0aac02390e10d0e0dc42d0854d1a89020600580472856026402c8163000a07446964075838e02bc8c4404780b2058c95a817d00ea02042da804726c20ac407080dd22923e9c9d5408182fa002c03481410102177c0b5408d85be027a040c06902c601d40058093021501d6005800520fa05640e9405981be00945cc402d8412002a013c0a701620bc200bc05f05ba048a006c00d00270c8402a80f700363ddc0f1884d002e13d47c981811aaa004c04693c102ca030c0404017812e00b402c84df0cd6052c01390a300ea005c40386e30016015404881270bfe05de0ab862e8123025c016805909be015430e800b0cd605dc04885ff0fc9024616f8076802f052c01390a300ea002c02a861d012e00b402c84df003605dc16c884d1eee049c068805b03c617fc0498d5502fa41ac870801680ab052c1a3801a805b33f400d401f80aa04b200dc14b0036007c0f68f768037006c98f8091268d007e00d814b004e007c016864880370034851919f0296006c04c8dbb02ee0b64093805b05e605f411782d7035205fa066c60302f9006e04c80972146467c0bb85e50cd2006c02c80cd09be049c02d81d5023d03360a580991b76025c0bb805909be033416f8051002601a203ac14b00ea0562006c6b5029617ac006417f82963ddc83982a082ef0c840a5809f0c3a04da0b5c09f026f0b7c03c405982d600dc0a580b9012e00ac2f1827b00b205f417986030052026446c90a30fc21f7c0698749101e0b7c67680c709f204dc32d800b0462150c3eb8df903a24d1a02cc1772146034c02c809d80d2027202cc1772146034c0a58d03013236ec16f8059018d033604c907d03aa033202cc6890a92199401b816b0056052c05c81772146034c13e8d030132016462b80e303aa0c9417b8a2a82ef05ac1908f9282d7052c14940758bb201d40cc415f82ba0b440af906c82bb05740b0c2a502bf499c0e88099045639fc005415d82ba016c16f82c700a10576115800b02ba1edc04c415d8bfe14d40fe90350fc205ec094410581e60c3207cd0dd0055015616f803c809b04147964021809a0076010801d1e7e01546b0404d809a03e40368a22809b013431580430c69042e059819101a104261c18360807f0e1401f4105871a00fa080c35d007d03f6260842c80070f0c00140f9878e000a067c3bf00050326268800280db057400140578856000a025c4e5000501262118002808f16d40244023a9223c92002c0f911da012c997800501f213740348269095e01c407f85c50891001602580f901fa012c997803f000a05f407c8099008e125c944847f064a000c270810d00da1ab495c87bf0fc203e426e802303c213dc8c9806e808f02640be805700061384023800309c2012c997803f01f213e4011806d91da045a02bc04b1cb203e2002c00509ba012c99785f901f2040478b803f028a05f4097835d0456054408980fd0b763d6a002c4dd00964cbc2fc80f902023c5c01f8fa9028a05f40028603013216ec0118057000613840bf4057a65e00fc11592b302263aec1a581888097012c07c80570132023c06480051a06) (q (ReplayFast.packedGroup 6 0x4e00080ff223a4cbc00d92b5061e0de4476800f0006055c2e2824e802301e4001808c801f006c006801300024cbc007803f000600340b18005013219a40ad8fc5000600440ad80990aba07443c980350155003e007800d002717c4000881f0542404407a400f800600340b18005013219a40ad8047001a003a008c075013d003e0ad800302c6001404c866902ae4572006c00300510026008856500f9000e80180018002002c00780250006002486e80988007004c00188cf01690026000800301be003400780130c4e233c68180210169000601180032436005c00680130012019c67a8000802f000c9b3800f0006004c90d866b004a006400b80b505ba047a00bc00d00550006015800320e203941b3802500260064208916d05ba01e4001907120da004c16880df0002005a015c00320e241b4168836701be048c01c8001800200ac95240238006008c0058367018e004c06f800d006600dc05c800f004a0064168907120da00040e8802b20fa047a015c5e904825002011c00301be003400980b9001e009431385c701f2008c01040258006233c020401d808601b401783312181004e2fc800f000643240af400f803a0a94009801d0006037ca29800f02e6004c001801d0d9202a200ec2d10005004e04488cf0007000c02480190006003400280130056045c05b812705b619ac055816d05be1acc03b8751009d004e00980d3001a001400180490172036c16f82c7018d004e0018013001a0014335801d00de048c0a9804902c604345fa82df1d3207440ea803902fa026403485e925890076009800d00060064012805b0cd60014024801d013e058c0ab803d1d3205f402880e5055607447c540518cd620043d380e7020a01b47c580cb03aa0262012c00d0006014400e80130462000c0248157001a001400c82db0cd60b7c59986b30fc21c9c89f817102fa020c02a8025032604b4043820b0209015603493432096340c9fc405181ca0b6c335800d000a000c02482ab054e055c0e882c7004b2fd409b40239a060262009c00b0bfe000c0068005002619ac005804902c604743f0801902ed004e001800b001a00140698049017203e416f8099018e05240104003805223b405a80c10be2008c02880030016010400c80550cd641f416f80c700d2004c012405590021f247ba8e6903a207540be8ecd0131000e02080510046000c05c805520fa03a404e4055806e09e400c880705be1d3402780c68007010401180190cd620043d38055216a0ecc00182fd0012051a02ac0b502fa0104011805501320444060405581d20352011c16309ea008a028c8ed0251013e163949e8047015400d86b52411006602780190046037c028404f803202642f28023009e177400585d900a20d9c36480791ae2017c0be84170409014604c85e50bba002c04f82df031601e2011c023009f00640ad80990bba08ac0054023a8a600a200cc0190f6e002200ec049003900662ec804f0016177c00c80510046015c03487b702d5015e19f80250b6a15ba011cf2509ea3c6c06b829f00464e7443b903702860052028c05d0033013c00585df003202dc02480190016177c8ea80b6809f006435685d900d600ac097841100f613b4027805109f2015c2fd845d10261ea475284c480af006402c806b005604bc03d804f09f2150c35685d902ca175c1d980f10f561e7402b86cb024e0b7c03b801301023aa40be8399020203cc230408181c603f202bc07b09da176435d4051803201ac015812f00f6013c3568325067e03cc941878d0f4e01441d98d1e80a31ab400c806b025e0c94015833f01e64a0c3c6880f00f6013c31585fb08b9013e27686ad0bb2000c02780510c5603cc1928339069a19e42fd92830f1a203c35f84f7015a015c511407b803201ac044404f8006013a035c08f01d212fc3f580e9011e01a4134825d02fa245403581851da901ae07480df00d2040400f401980321764009401980d600642f091d5013101ae00c85e30bb2432405a40198bb6002c2f18019016a0c3c2f1809f0c4e178404c85db0016150c35685d900f605f468393730c060b7c0f181eb000601e47d5906b00d501ee2f1809f0bc20264681807580d204da00cc5e10032026202cc1e71afd01360ca818f0299012e27c80ec806301346bc402d8bf2010c1ef4029829600143db8099009208ac00580590096018c08d812900520b6c461860b02fa00b415282c701b100b600588c30bf617740e88ba7005a34dc018406381fe089c02c806d264e17ca025c04b0289016603191cf00b1018e02488ed0052012402c814b000a1edc04c822b0016177447680631186182c0be8e210102051a031c12905b6046a02cc049029623b402c809b00720b6c06840598f6e0264115800b0bba19a40a580051186016435e8dd480b31054209801f256a02fa024c22b0016012402c87b7027e1edc04c8535103e061c0e8845e80b31edc0a5806300ea01ec02c82db0115016604c814b02ea002c29a813f01a6034402c80930f8205f4963855503a20c9401882ab054a17e42768139027a04d41ec83b100fa0dbc296831909a615fa03ac0490f6e02640058535027e19a40a5800500e9020687090e680f70574024406380c6012203ac8070fa207f2031c2c702c101263db813f013219a40a58005022e049c16d88070f86) (ReplayFast.packedGroup 4 0x3bc09d80a31b8200548c492ef0c8e00b45e2400980020b54002800300623c8a003d00f0001001600082d50002000c5258001054a0a9c029800301be01a413480050d020dfc68b80a70e0649bc1604005a21a4d4471a80dd2849000e00080050d421a6415282a700a612a40778003038e2d2a001c001000a1a8415282a70d32000c09d803a800b0004034800505aa403c00682a4800b000406f82d52016403c07d80ef054a001405981e71386078c66185650ac6157c47780070016452403f800f0d761a5c6b19373014e1c0c004400f80021adc3538ab90645001e000900b1dce46aa002c00500020b544768356800b000416a82a5201603ec4b081c7054240446a280050d4e02846b186b7223d0016000900b05aa0a9406f900f038e351495280fb02de0214330865f0d021a5c7d28007004e0012006d1470d0605a403981190b7e07a486a400b814a3e9c381814c800f000434b864500021a5c34086831df642dc69c8322800b42dc322400388860282000c00100e2000c0148001256a4cbc034801b0016000c04c81630022179400280d91005001600092b5238e002c00381470006006c002800f013219a43dd801f0f363ef2003c003000213c40038063103e379c150400b801a006c0018163000a000404c80ff16260c940098feb0015))) (q (ReplayFast.packedGroup 3 0x3fe49528007000636dc06e8053005e0ecc0e184d91ac622041fd831901761a0434b80950296033c8a392a5000e09a493f8fef16da186c444899a800b000415382a5038e014c0b780031b6e03740178269000e47b435386ab06861aec8a384dd099e00241d183a902660c8c1d980c900160acc002819d0095002e8a382a7054a071c7fc8235254a404400381d11fde01945b6861b10820bbc5924009854a000c15380dd038e014c7fc816f0d7605e4026918901920072003c0010d86001c00184b70c7616dc153805302de3b9c35d4007818a0002002c4f914d5000e0008003000a001c16a82a5054e0024022870312c2) (q (ReplayFast.packedGroup 2 0xa9c02981c701ba000c0028d210b6e38dc74686aa800b000415380dd054a071c029802f202205bc00286b7000e1a5c03040078002001400482a7054a4a9404280031b6e074413480071e123ecc8a3811324fe4efc005920b1de63cdc793813307e2045473a400b815628bc73f8a808013000415382a5038e) (ReplayFast.packedGroup 0 0x416a800102aa000400180691c56000419e80038002000c25e8001054a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34920 : (runProg 6 (evenMask 217) (s34920,get4 s34920 0) p34920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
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
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h48 h52 h63 h64 h76 h84 h90 h93 h94 h102 h104 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u85 := (R (R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95) u125 125)
  have u77 := (R (R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95) u125 125)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u13 := (R u77 Z599 77)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s34920 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z938,Z5045,Z938,Z938⟩,⟨(R u71 Z2023 71),(R Z5687 u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2828,(R Z7147 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4206,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1200,(R (R Z5172 u48 48) u84 84),Z1200,Z1200⟩,⟨Z2238,(R Z5820 u48 48),Z2238,Z2238⟩,⟨(R u121 Z3046 121),(R Z7474 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u90 Z483 90),Z4565,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5293 u48 48),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u63 Z2420 63),(R Z6738 u28 28),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3385,Z7714,Z3385,Z3385⟩⟩,⟨⟨(R Z704 u94 94),(R Z4930 u48 48),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1817,Z5504,Z1817,Z1817⟩,⟨Z2643,Z6859,Z2643,Z2643⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3927,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5071 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2119 121),(R Z5754 u48 48),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2875 u127 127),(R Z7210 u104 104),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4342 u48 48),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1234 u84 84),Z5213,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2274,(R Z5843 u48 48),Z2274,Z2274⟩,⟨Z3117,(R (R Z7526 u28 28) u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z573 76),(R Z4621 u48 48),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u65 Z1704 65),Z5435,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2487,(R Z6759 u104 104),Z2487,Z2487⟩,⟨Z3454,(R Z7751 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z4964,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1852,Z5613,Z1852,Z1852⟩,⟨Z2663,(R Z6877 u104 104),Z2663,Z2663⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4094 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1100 u21 21),(R Z5122 u84 84),(R Z1100 u21 21),(R Z1100 u21 21)⟩,⟨Z2173,(R Z5772 u48 48),Z2173,Z2173⟩,⟨Z2926,Z7272,Z2926,Z2926⟩⟩,⟨⟨(R u7 Z340 7),Z4439,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1391 u89 89),Z5244,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2295,Z5961,Z2295,Z2295⟩,⟨(R u126 Z3301 126),(R Z7591 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4662 u48 48),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u102 Z1751 102),Z5464,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u121 Z2535 121),Z6799,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3509,(R (R Z7810 u52 52) u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u1 Z814 1),Z4998,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1903 102),(R Z5632 u48 48),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2716 u84 84),(R Z6966 u104 104),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4154 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5151 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2210,(R Z5797 u48 48),Z2210,Z2210⟩,⟨(R u121 Z2956 121),Z7416,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4478,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z5274,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u62 Z2358 62),Z6716,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3328,Z7627,Z3328,Z3328⟩⟩,⟨⟨Z652,(R Z4906 u84 84),Z652,Z652⟩,⟨Z1787,Z5483,Z1787,Z1787⟩,⟨Z2598,Z6832,Z2598,Z2598⟩,⟨Z3616,(R Z7843 u104 104),Z3616,Z3616⟩⟩,⟨⟨Z897,Z5026,Z897,Z897⟩,⟨(R u102 Z1975 102),Z5664,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u62 Z2783 62),Z7046,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z961,Z5051,Z961,Z961⟩,⟨(R Z2053 u38 38),(R Z5691 u48 48),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u63 Z2834 63),(R Z7156 u52 52),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4226 u48 48),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1206,(R (R Z5176 u48 48) u84 84),Z1206,Z1206⟩,⟨Z2242,Z5825,Z2242,Z2242⟩,⟨(R u121 Z3059 121),(R Z7491 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,Z4573,Z493,Z493⟩,⟨(R u1 Z1663 1),Z5299,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2431,(R Z6743 u104 104),Z2431,Z2431⟩,⟨Z3412,(R Z7723 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4934,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1822,Z5590,Z1822,Z1822⟩,⟨Z2647,Z6863,Z2647,Z2647⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3963,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1056 85),(R Z5094 u84 84),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R u121 Z2126 121),Z5758,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2888,(R Z7225 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z327 71),Z4351,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5217,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u76 Z2278 76),(R Z5848 u48 48),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3121 u122 122),Z7548,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z577 76),Z4627,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1715,Z5439,Z1715,Z1715⟩,⟨Z2503,Z6780,Z2503,Z2503⟩,⟨Z3469,(R (R Z7759 u28 28) u104 104),Z3469,Z3469⟩⟩,⟨⟨Z788,Z4983,Z788,Z788⟩,⟨Z1860,(R Z5618 u48 48),Z1860,Z1860⟩,⟨Z2694,(R Z6881 u52 52),Z2694,Z2694⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4107,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1105 85),(R Z5128 u84 84),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R Z2185 u122 122),Z5777,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2930 u104 104),Z7277,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u7 Z344 7),Z4446,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1424 90),Z5250,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2319 u13 13) u61 61),Z6405,(R (R Z2319 u13 13) u61 61),(R (R Z2319 u13 13) u61 61)⟩,⟨(R u126 Z3305 126),(R (R Z7595 u28 28) u52 52),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u76 Z595 76),Z4675,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u102 Z1755 102),Z5468,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 Z2544 121),Z6807,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3528,Z7820,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z847 65),Z5013,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1923 u69 69),(R Z5636 u48 48),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2722,(R Z6990 u52 52),Z2722,Z2722⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4165 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5157 u84 84),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z2220,Z5802,Z2220,Z2220⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7439 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4489,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u31 (R Z1574 u29 29) 31),Z5279,(R u31 (R Z1574 u29 29) 31),(R u31 (R Z1574 u29 29) 31)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6721 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3352,(R Z7690 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z666,(R Z4912 u84 84),Z666,Z666⟩,⟨Z1793,(R Z5488 u48 48),Z1793,Z1793⟩,⟨(R Z2608 u122 122),(R Z6837 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3633,(R Z7851 u52 52),Z3633,Z3633⟩⟩,⟨⟨Z909,Z5031,Z909,Z909⟩,⟨(R u7 Z1986 7),Z5669,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2803 126),(R Z7090 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u84 84),(R Z5060 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2086 57),Z5696,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2854,(R (R Z7165 u52 52) u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u102 Z291 102),Z4239,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1223,(R Z5181 u84 84),Z1223,Z1223⟩,⟨Z2256,Z5830,Z2256,Z2256⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7499 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4594 u48 48),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1689 65),Z5304,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2448 u127 127),Z6747,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3422,(R Z7732 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z736 71),Z4956,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1829,Z5594,Z1829,Z1829⟩,⟨Z2652,(R Z6867 u52 52),Z2652,Z2652⟩,Z3710⟩⟩,⟨⟨⟨Z35,Z4062,Z35,Z35⟩,⟨(R u93 (R u85 Z1067 85) 93),(R Z5099 u84 84),(R u93 (R u85 Z1067 85) 93),(R u93 (R u85 Z1067 85) 93)⟩,⟨Z2147,Z5763,Z2147,Z2147⟩,⟨(R (R Z2903 u52 52) u64 64),Z7247,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4363,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1355,Z5235,Z1355,Z1355⟩,⟨Z2282,Z5855,Z2282,Z2282⟩,⟨(R u62 Z3193 62),(R Z7578 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z582 76),Z4643,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u102 Z1739 102),Z5445,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2507,Z6786,Z2507,Z2507⟩,⟨Z3475,(R (R Z7764 u28 28) u52 52),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z796 76),Z4987,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1870 u104 104),Z5622,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2700,Z6910,Z2700,Z2700⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4130 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1115,(R Z5132 u84 84),Z1115,Z1115⟩,⟨Z2189,Z5783,Z2189,Z2189⟩,⟨(R u57 Z2939 57),(R (R Z7285 u52 52) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4454,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5254,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u77 Z2330 77),Z6505,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3319,Z7612,Z3319,Z3319⟩⟩,⟨⟨(R u77 Z626 77),Z4695,(R u77 Z626 77),(R u77 Z626 77)⟩,⟨Z1762,Z5473,Z1762,Z1762⟩,⟨(R u121 Z2551 121),Z6812,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3534,(R (R Z7825 u52 52) u104 104),Z3534,Z3534⟩⟩,⟨⟨Z864,Z5017,Z864,Z864⟩,⟨(R u102 Z1959 102),Z5641,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2744 u21 21) u61 61),(R Z6998 u28 28),(R (R Z2744 u21 21) u61 61),(R (R Z2744 u21 21) u61 61)⟩,Z3801⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4171 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1183,(R Z5162 u84 84),Z1183,Z1183⟩,⟨Z2226,Z5807,Z2226,Z2226⟩,⟨(R u57 Z3020 57),(R (R Z7448 u28 28) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4499,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u31 Z1614 31),Z5283,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6727,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3359,(R Z7694 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z677 u13 13),(R Z4916 u84 84),(R Z677 u13 13),(R Z677 u13 13)⟩,⟨Z1799,(R Z5492 u48 48),Z1799,Z1799⟩,⟨Z2613,(R Z6842 u28 28),Z2613,Z2613⟩,Z3644⟩,⟨⟨Z919,(R Z5036 u48 48),Z919,Z919⟩,⟨(R u7 Z1993 7),Z5675,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7105 u52 52),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3899,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,(R Z5065 u84 84),Z982,Z982⟩,⟨(R u57 Z2099 57),Z5702,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2864,Z7195,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z314 7),Z4322,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1230 u84 84),(R Z5190 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2270,(R Z5838 u48 48),Z2270,Z2270⟩,⟨Z3105,Z7518,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z526 76),Z4607,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u65 Z1698 65),Z5310,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2452 u127 127),Z6753,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3428,(R (R Z7746 u28 28) u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z749 71),Z4960,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1842 u52 52),Z5609,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2659,(R Z6872 u52 52),Z2659,Z2659⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4082,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,(R Z5118 u84 84),Z1088,Z1088⟩,⟨Z2160,(R Z5768 u48 48),Z2160,Z2160⟩,⟨Z2911,(R Z7254 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z335 7),Z4430,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1376,(R Z5240 u48 48),Z1376,Z1376⟩,⟨(R u76 Z2286 76),Z5863,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3207 126),(R Z7586 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4654 u48 48),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u102 Z1744 102),Z5449,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z2516 57),Z6790,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3498,(R Z7798 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z801 76),Z4993,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u102 Z1898 102),Z5627,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2709,(R Z6941 u104 104),Z2709,Z2709⟩,Z3757⟩⟩,⟨⟨⟨Z88,(R Z4139 u84 84),Z88,Z88⟩,⟨(R u7 Z1135 7),(R Z5136 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2204,Z5790,Z2204,Z2204⟩,⟨(R u57 Z2946 57),(R Z7292 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4462,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1515 62),Z5269,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u77 Z2339 77),(R Z6565 u28 28),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3324,(R Z7618 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u93 (R u77 Z635 77) 93),Z4711,(R u93 (R u77 Z635 77) 93),(R u93 (R u77 Z635 77) 93)⟩,⟨Z1770,Z5478,Z1770,Z1770⟩,⟨(R Z2584 u52 52),(R Z6816 u52 52),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3609,(R Z7830 u52 52),Z3609,Z3609⟩⟩,⟨⟨Z887,(R Z5022 u48 48),Z887,Z887⟩,⟨(R (R u102 Z1971 102) u104 104),Z5647,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2772,Z7018,Z2772,Z2772⟩,Z3808⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4183 u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1193,(R Z5167 u84 84),Z1193,Z1193⟩,⟨Z2233,Z5814,Z2233,Z2233⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7463 u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z479 76),Z4555,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1650,Z5288,Z1650,Z1650⟩,⟨(R u63 Z2413 63),Z6731,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3376,(R Z7707 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u77 Z685 77),Z4924,(R u77 Z685 77),(R u77 Z685 77)⟩,⟨Z1813,Z5497,Z1813,Z1813⟩,⟨(R Z2637 u52 52),(R (R Z6846 u28 28) u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3651⟩,⟨⟨Z926,(R Z5040 u48 48),Z926,Z926⟩,⟨(R u71 Z2018 71),(R Z5680 u48 48),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7130 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,Z5047,Z940,Z940⟩,⟨Z2036,(R Z5688 u48 48),Z2036,Z2036⟩,⟨(R u63 Z2830 63),Z7152,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z247,Z4215,Z247,Z247⟩,⟨Z1201,(R (R Z5173 u48 48) u84 84),Z1201,Z1201⟩,⟨Z2239,(R Z5821 u48 48),Z2239,Z2239⟩,⟨(R u121 Z3047 121),(R Z7479 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z484,Z4567,Z484,Z484⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5294 u48 48),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R Z2423 u48 48),Z6740,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3386,(R Z7716 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z710 7),Z4931,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1818,Z5506,Z1818,Z1818⟩,⟨Z2644,Z6860,Z2644,Z2644⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3939,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 (R u85 Z1051 85) 93),(R Z5089 u84 84),(R u93 (R u85 Z1051 85) 93),(R u93 (R u85 Z1051 85) 93)⟩,⟨(R u121 Z2121 121),Z5755,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2876 u127 127),(R Z7217 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4343 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1328 90),Z5214,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u76 Z2275 76),(R Z5844 u48 48),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3118 u122 122),(R (R Z7529 u28 28) u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4622 u48 48),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1706,(R Z5436 u48 48),Z1706,Z1706⟩,⟨Z2490,Z6760,Z2490,Z2490⟩,⟨Z3455,(R (R Z7752 u28 28) u52 52),Z3455,Z3455⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z4979,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1854,Z5614,Z1854,Z1854⟩,⟨Z2664,Z6878,Z2664,Z2664⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4095 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1101 u21 21),(R Z5123 u84 84),(R Z1101 u21 21),(R Z1101 u21 21)⟩,⟨Z2177,Z5774,Z2177,Z2177⟩,⟨(R Z2927 u104 104),(R Z7273 u104 104),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4442 u48 48),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1393 u89 89) u95 95),Z5245,(R (R Z1393 u89 89) u95 95),(R (R Z1393 u89 89) u95 95)⟩,⟨Z2297,Z6001,Z2297,Z2297⟩,⟨(R u126 Z3302 126),(R (R Z7592 u28 28) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4663 u48 48),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1752,Z5465,Z1752,Z1752⟩,⟨(R u121 Z2538 121),(R Z6801 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3510,(R Z7813 u52 52),Z3510,Z3510⟩⟩,⟨⟨(R u1 Z827 1),Z4999,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1905 102),(R Z5633 u48 48),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2717 u84 84),(R Z6982 u28 28),(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4159 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5153 u84 84),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2213,(R Z5798 u48 48),Z2213,Z2213⟩,⟨(R u121 Z2961 121),(R Z7418 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4485 u48 48),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u63 (R u31 Z1563 31) 63),Z5275,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R u62 Z2367 62),Z6717,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3335,(R Z7628 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z663,(R Z4908 u84 84),Z663,Z663⟩,⟨Z1788,Z5484,Z1788,Z1788⟩,⟨Z2599,Z6833,Z2599,Z2599⟩,⟨Z3617,(R (R Z7844 u52 52) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u90 Z899 90),Z5027,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5665 u48 48),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u62 Z2787 62),(R Z7048 u104 104),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3878,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z964 u84 84),Z5052,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2054 u38 38) u48 48),Z5693,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u63 Z2836 63),(R Z7158 u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4227 u48 48),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1207,(R Z5178 u84 84),Z1207,Z1207⟩,⟨Z2244,Z5826,Z2244,Z2244⟩,⟨(R u121 Z3060 121),Z7494,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z506,Z4575,Z506,Z506⟩,⟨(R u1 Z1666 1),Z5300,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2432,Z6744,Z2432,Z2432⟩,⟨Z3413,(R (R Z7725 u52 52) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),Z4935,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,(R Z5591 u48 48),Z1823,Z1823⟩,⟨Z2648,(R Z6864 u104 104),Z2648,Z2648⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3967,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 (R u85 Z1058 85) 93),(R (R Z5095 u48 48) u84 84),(R u93 (R u85 Z1058 85) 93),(R u93 (R u85 Z1058 85) 93)⟩,⟨(R u121 Z2128 121),Z5759,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2894,Z7241,Z2894,Z2894⟩⟩,⟨⟨(R u71 Z328 71),Z4358,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z5218,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2279,(R Z5850 u48 48),Z2279,Z2279⟩,⟨(R Z3123 u122 122),(R Z7550 u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z578 76),Z4631,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1726,Z5440,Z1726,Z1726⟩,⟨(R Z2504 u104 104),Z6782,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3470,(R (R Z7760 u28 28) u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z790 76),(R Z4984 u48 48),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1865 u104 104),Z5619,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2695,(R Z6883 u52 52),Z2695,Z2695⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4111,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1108 85),(R Z5129 u84 84),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R Z2186 u122 122),Z5779,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2933 57),(R Z7278 u104 104),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4447,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u76 Z1426 76),(R Z5251 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2320 u13 13) u61 61),(R Z6441 u52 52),(R (R Z2320 u13 13) u61 61),(R (R Z2320 u13 13) u61 61)⟩,⟨(R u126 Z3306 126),(R Z7596 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4679,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u102 Z1756 102),Z5469,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 Z2547 121),(R Z6808 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3530,(R Z7821 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R Z5014 u48 48),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u102 Z1955 102),Z5638,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2740 u61 61),(R Z6994 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3786⟩⟩,⟨⟨⟨Z141,(R Z4166 u84 84),Z141,Z141⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R Z5158 u48 48) u84 84),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2221,Z5803,Z2221,Z2221⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7442 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z462 u12 12),Z4491,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1606,Z5280,Z1606,Z1606⟩,⟨(R u126 Z2386 126),Z6723,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3353,(R Z7691 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z667,(R Z4913 u84 84),Z667,Z667⟩,⟨Z1794,(R Z5489 u48 48),Z1794,Z1794⟩,⟨(R Z2610 u122 122),Z6838,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3635⟩,⟨⟨(R u90 Z910 90),Z5032,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1987 7),Z5670,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7097 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,(R Z5061 u84 84),Z971,Z971⟩,⟨(R u57 Z2089 57),Z5698,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2855,(R Z7166 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u102 Z292 102),Z4243,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1224,(R Z5183 u84 84),Z1224,Z1224⟩,⟨(R (R Z2264 u12 12) u48 48),Z5832,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7512 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z519,Z4599,Z519,Z519⟩,⟨(R u65 Z1692 65),Z5305,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2449,Z6749,Z2449,Z2449⟩,⟨Z3424,(R Z7741 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z740 71),Z4957,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1831,Z5595,Z1831,Z1831⟩,⟨Z2655,(R Z6869 u104 104),Z2655,Z2655⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4063,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R Z5100 u84 84),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨Z2151,Z5764,Z2151,Z2151⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7250 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4422,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u31 Z1358 31),Z5237,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u76 Z2283 76),Z5857,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7581,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4649 u48 48),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1740,Z5446,Z1740,Z1740⟩,⟨(R u57 Z2509 57),Z6787,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3488,(R Z7765 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u76 Z797 76),Z4988,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1871,Z5623,Z1871,Z1871⟩,⟨Z2703,(R Z6912 u104 104),Z2703,Z2703⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4131 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1118,(R Z5133 u84 84),Z1118,Z1118⟩,⟨Z2194,Z5784,Z2194,Z2194⟩,⟨(R u57 Z2940 57),Z7287,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4455,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1433 90),Z5255,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2332,Z6517,Z2332,Z2332⟩,⟨Z3321,(R Z7613 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u93 (R u77 Z628 77) 93),Z4699,(R u93 (R u77 Z628 77) 93),(R u93 (R u77 Z628 77) 93)⟩,⟨Z1765,(R Z5474 u48 48),Z1765,Z1765⟩,⟨Z2560,(R Z6813 u104 104),Z2560,Z2560⟩,⟨Z3545,Z7827,Z3545,Z3545⟩⟩,⟨⟨Z868,Z5018,Z868,Z868⟩,⟨(R u102 Z1960 102),Z5643,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2745 u21 21) u61 61),(R (R Z6999 u28 28) u52 52),(R (R Z2745 u21 21) u61 61),(R (R Z2745 u21 21) u61 61)⟩,Z3803⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4175 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1187,(R Z5163 u84 84),Z1187,Z1187⟩,⟨Z2228,Z5808,Z2228,Z2228⟩,⟨(R u57 Z3021 57),(R Z7450 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 Z472 90),Z4506,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1620,(R Z5285 u48 48),Z1620,Z1620⟩,⟨(R u126 Z2393 126),Z6728,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3372,(R (R Z7695 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u77 Z679 77),(R Z4918 u84 84),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨Z1802,Z5494,Z1802,Z1802⟩,⟨Z2632,(R (R Z6843 u28 28) u104 104),Z2632,Z2632⟩,Z3645⟩,⟨⟨Z921,(R Z5037 u48 48),Z921,Z921⟩,⟨(R u7 Z1995 7),Z5676,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2813 126),(R Z7118 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3903 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5066 u48 48) u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2112 121),Z5703,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2872 u127 127),(R Z7197 u104 104),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4330,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1231 u84 84),Z5209,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2271,(R Z5839 u48 48),Z2271,Z2271⟩,⟨Z3107,Z7519,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z529 76),Z4610,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1700 65),Z5431,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2453 u127 127),(R Z6754 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3430,(R Z7747 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z758,Z4961,Z758,Z758⟩,⟨Z1846,(R Z5610 u48 48),Z1846,Z1846⟩,⟨Z2660,(R Z6874 u104 104),Z2660,Z2660⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4083,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1097 u21 21),(R Z5119 u84 84),(R Z1097 u21 21),(R Z1097 u21 21)⟩,⟨Z2161,(R Z5769 u48 48),Z2161,Z2161⟩,⟨Z2917,(R (R Z7255 u28 28) u52 52),Z2917,Z2917⟩⟩,⟨⟨(R u7 Z336 7),Z4431,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1388 u89 89) u95 95),Z5241,(R (R Z1388 u89 89) u95 95),(R (R Z1388 u89 89) u95 95)⟩,⟨(R u76 Z2287 76),Z5864,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7587,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4655 u48 48),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1746,Z5450,Z1746,Z1746⟩,⟨(R u57 Z2518 57),(R Z6791 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3500,Z7799,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z802 76),Z4994,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u102 Z1899 102),Z5628,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2713,(R Z6954 u104 104),Z2713,Z2713⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5148 u84 84),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2207,Z5792,Z2207,Z2207⟩,⟨(R u57 Z2947 57),Z7404,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4463,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1516 62),(R Z5270 u48 48),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2342 u125 125),(R Z6701 u52 52),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3325,(R Z7623 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u93 (R u77 Z641 77) 93),Z4715,(R u93 (R u77 Z641 77) 93),(R u93 (R u77 Z641 77) 93)⟩,⟨Z1771,Z5479,Z1771,Z1771⟩,⟨Z2585,Z6817,Z2585,Z2585⟩,⟨Z3610,(R Z7832 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R Z888 u26 26),Z5023,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5648,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u62 Z2774 62),(R Z7020 u52 52),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3809⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4195,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1195,(R Z5168 u84 84),Z1195,Z1195⟩,⟨Z2234,(R Z5817 u48 48),Z2234,Z2234⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7469 u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4561 u48 48),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1651,Z5289,Z1651,Z1651⟩,⟨(R u63 Z2415 63),Z6733,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3380,Z7708,Z3380,Z3380⟩⟩,⟨⟨(R u77 Z687 77),Z4925,(R u77 Z687 77),(R u77 Z687 77)⟩,⟨Z1814,Z5500,Z1814,Z1814⟩,⟨(R Z2638 u52 52),(R Z6847 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3658⟩,⟨⟨Z928,Z5042,Z928,Z928⟩,⟨(R u71 Z2019 71),Z5681,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,(R (R Z7132 u28 28) u104 104),Z2825,Z2825⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,Z5048,Z943,Z943⟩,⟨Z2049,(R Z5689 u48 48),Z2049,Z2049⟩,⟨Z2832,(R Z7153 u104 104),Z2832,Z2832⟩⟩,⟨⟨Z268,Z4219,Z268,Z268⟩,⟨Z1203,(R (R Z5174 u48 48) u84 84),Z1203,Z1203⟩,⟨Z2240,Z5823,Z2240,Z2240⟩,⟨(R u121 Z3048 121),(R (R Z7481 u52 52) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 Z485 90),Z4569,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5295 u48 48),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2428,Z6741,Z2428,Z2428⟩,⟨Z3388,Z7717,Z3388,Z3388⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4932,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1819,Z5588,Z1819,Z1819⟩,⟨Z2645,(R Z6861 u52 52),Z2645,Z2645⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3947 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1053 85),(R Z5090 u84 84),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u121 Z2123 121),Z5756,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2877 u127 127),Z7220,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4347,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5215 u48 48),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2276,(R Z5845 u48 48),Z2276,Z2276⟩,⟨(R Z3119 u122 122),(R Z7541 u104 104),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4623 u48 48),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1712,Z5437,Z1712,Z1712⟩,⟨(R Z2501 u104 104),(R Z6762 u52 52),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3456,(R Z7753 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z4981,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1858,Z5615,Z1858,Z1858⟩,⟨Z2665,(R Z6879 u52 52),Z2665,Z2665⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4099,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1102,(R Z5124 u84 84),Z1102,Z1102⟩,⟨Z2180,Z5775,Z2180,Z2180⟩,⟨(R Z2928 u104 104),Z7274,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4443 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1421 90),Z5248,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2316 u61 61),Z6005,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3303 126),(R Z7593 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4666 u48 48),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1753,(R Z5466 u48 48),Z1753,Z1753⟩,⟨(R u121 Z2541 121),Z6802,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3512,(R Z7817 u52 52),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z840 65),Z5000,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1909,(R Z5634 u48 48),Z1909,Z1909⟩,⟨(R Z2718 u84 84),Z6985,(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4162 u48 48) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5154 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2215,(R Z5799 u48 48),Z2215,Z2215⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7421 u52 52),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z440,(R Z4486 u48 48),Z440,Z440⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5277,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R u126 Z2377 126),Z6718,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3337,Z7629,Z3337,Z3337⟩⟩,⟨⟨Z664,(R Z4909 u84 84),Z664,Z664⟩,⟨Z1791,Z5485,Z1791,Z1791⟩,⟨Z2602,(R Z6834 u104 104),Z2602,Z2602⟩,⟨Z3619,(R (R Z7846 u52 52) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u90 Z907 90),(R Z5029 u48 48),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1981 7),Z5666,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2790 62),(R Z7077 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3879,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z966 u84 84),Z5054,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2055 u48 48),Z5694,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u63 Z2843 63),(R Z7163 u104 104),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u102 Z288 102),Z4231,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1212,(R Z5179 u84 84),Z1212,Z1212⟩,⟨Z2245,Z5828,Z2245,Z2245⟩,⟨(R Z3069 u127 127),(R Z7496 u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4579,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1669 1),Z5301,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2434,Z6745,Z2434,Z2434⟩,⟨Z3415,(R Z7728 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4953,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1825,Z5592,Z1825,Z1825⟩,⟨Z2649,Z6865,Z2649,Z2649⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4051 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 (R u85 Z1060 85) 93),(R Z5096 u84 84),(R u93 (R u85 Z1060 85) 93),(R u93 (R u85 Z1060 85) 93)⟩,⟨Z2131,(R Z5761 u48 48),Z2131,Z2131⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7243 u104 104),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4359,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5219,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2280,Z5853,Z2280,Z2280⟩,⟨(R u62 Z3191 62),(R Z7557 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z580 76),Z4635,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1734 u38 38),Z5441,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2505 u104 104),(R Z6783 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3471,(R (R (R Z7761 u28 28) u52 52) u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z791 76),Z4985,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1866 u104 104),Z5620,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2697,Z6894,Z2697,Z2697⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4114,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1109 85),(R Z5130 u84 84),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R Z2187 u122 122),Z5780,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2935 57),(R Z7283 u104 104),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4450,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1427,Z5252,Z1427,Z1427⟩,⟨(R (R Z2321 u13 13) u61 61),Z6445,(R (R Z2321 u13 13) u61 61),(R (R Z2321 u13 13) u61 61)⟩,⟨(R Z3315 u127 127),Z7605,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u76 Z597 76),Z4683,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u102 Z1757 102),Z5470,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2548 121),Z6810,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3531,Z7822,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z853 65),Z5015,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1956 102),Z5639,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2741 u21 21) u61 61),(R Z6995 u28 28),(R (R Z2741 u21 21) u61 61),(R (R Z2741 u21 21) u61 61)⟩,Z3787⟩⟩,⟨⟨⟨Z157,(R Z4167 u84 84),Z157,Z157⟩,⟨(R u71 Z1174 71),(R Z5159 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2223,Z5804,Z2223,Z2223⟩,⟨Z3018,(R Z7445 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4494,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u31 Z1608 31),Z5281,(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6724,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3355,(R (R Z7692 u28 28) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R Z674 u13 13),(R (R Z4914 u48 48) u84 84),(R Z674 u13 13),(R Z674 u13 13)⟩,⟨Z1796,(R Z5490 u48 48),Z1796,Z1796⟩,⟨(R Z2611 u122 122),(R Z6840 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3641⟩,⟨⟨(R Z913 u84 84),Z5033,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1990 7),(R Z5673 u48 48),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2807 126),Z7100,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,(R Z5063 u84 84),Z973,Z973⟩,⟨(R u57 Z2095 57),Z5699,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2858,(R Z7168 u52 52),Z2858,Z2858⟩⟩,⟨⟨(R u102 Z293 102),Z4247,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1228,(R Z5185 u84 84),Z1228,Z1228⟩,⟨(R (R Z2267 u12 12) u48 48),Z5833,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7515,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),Z4602,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1694 65),Z5307,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2450 u127 127),Z6750,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3425,(R (R Z7743 u28 28) u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),Z4958,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1833,Z5596,Z1833,Z1833⟩,⟨Z2656,Z6870,Z2656,Z2656⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4071,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R Z5115 u84 84),Z1076,Z1076⟩,⟨Z2157,Z5765,Z2157,Z2157⟩,⟨Z2905,(R (R Z7252 u28 28) u104 104),Z2905,Z2905⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4423,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1361,Z5238,Z1361,Z1361⟩,⟨(R u76 Z2284 76),Z5858,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3201 126),(R Z7583 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4650 u48 48),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1741,(R Z5447 u48 48),Z1741,Z1741⟩,⟨(R u57 Z2512 57),(R Z6788 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3489,(R (R Z7766 u28 28) u52 52),Z3489,Z3489⟩⟩,⟨⟨Z799,Z4989,Z799,Z799⟩,⟨(R Z1893 u38 38),(R Z5625 u48 48),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2704,(R Z6936 u28 28),Z2704,Z2704⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4137 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1128 u94 94),(R Z5134 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2196,Z5786,Z2196,Z2196⟩,⟨(R u57 Z2941 57),(R Z7288 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4458,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5256,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u77 Z2334 77),(R Z6525 u52 52),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3322,Z7614,Z3322,Z3322⟩⟩,⟨⟨(R u93 (R u77 Z631 77) 93),Z4702,(R u93 (R u77 Z631 77) 93),(R u93 (R u77 Z631 77) 93)⟩,⟨Z1767,Z5475,Z1767,Z1767⟩,⟨(R Z2581 u52 52),Z6814,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3550,(R Z7828 u52 52),Z3550,Z3550⟩⟩,⟨⟨Z877,Z5019,Z877,Z877⟩,⟨(R u102 Z1968 102),Z5644,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u85 Z2761 85),(R Z7011 u104 104),(R u85 Z2761 85),(R u85 Z2761 85)⟩,Z3805⟩⟩,⟨⟨⟨Z164,(R Z4181 u84 84),Z164,Z164⟩,⟨Z1189,(R (R Z5165 u48 48) u84 84),Z1189,Z1189⟩,⟨Z2230,Z5811,Z2230,Z2230⟩,⟨(R u57 Z3022 57),(R (R Z7451 u28 28) u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z473,Z4553,Z473,Z473⟩,⟨(R (R Z1632 u28 28) u64 64),Z5286,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6729 u52 52),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3373,(R Z7696 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u77 Z680 77),(R Z4919 u84 84),(R u77 Z680 77),(R u77 Z680 77)⟩,⟨Z1805,Z5495,Z1805,Z1805⟩,⟨(R Z2634 u52 52),(R Z6844 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3647⟩,⟨⟨Z922,(R Z5038 u48 48),Z922,Z922⟩,⟨(R u7 Z1996 7),Z5677,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7123 u104 104),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3915,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5067 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 Z2115 121),Z5705,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2873 u127 127),(R Z7200 u52 52),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4334,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1232,Z5210,Z1232,Z1232⟩,⟨(R u76 Z2272 76),(R Z5840 u48 48),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3114,(R Z7520 u52 52),Z3114,Z3114⟩⟩,⟨⟨Z535,Z4611,Z535,Z535⟩,⟨(R u65 Z1701 65),Z5433,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2481,Z6756,Z2481,Z2481⟩,⟨Z3451,(R (R Z7749 u28 28) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z761,Z4962,Z761,Z761⟩,⟨Z1847,Z5611,Z1847,Z1847⟩,⟨Z2661,(R Z6875 u104 104),Z2661,Z2661⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4086,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1098 u21 21),(R (R Z5120 u48 48) u84 84),(R Z1098 u21 21),(R Z1098 u21 21)⟩,⟨Z2162,(R Z5770 u48 48),Z2162,Z2162⟩,⟨Z2922,Z7265,Z2922,Z2922⟩⟩,⟨⟨(R u7 Z338 7),Z4434,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1389 u89 89) u95 95),Z5242,(R (R Z1389 u89 89) u95 95),(R (R Z1389 u89 89) u95 95)⟩,⟨(R u76 Z2288 76),Z5866,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7589 u28 28),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4658 u48 48),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u102 Z1749 102),Z5451,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u57 Z2521 57),Z6792,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3501,(R Z7801 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z803 76),(R Z4995 u48 48),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u102 Z1900 102),Z5629,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2714 u84 84),(R Z6961 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4150 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5149 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2208,Z5793,Z2208,Z2208⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7406 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4474,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u62 Z1520 62),Z5271,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2348,Z6713,Z2348,Z2348⟩,⟨Z3326,(R Z7624 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u93 (R u77 Z644 77) 93),Z4723,(R u93 (R u77 Z644 77) 93),(R u93 (R u77 Z644 77) 93)⟩,⟨Z1773,(R Z5481 u48 48),Z1773,Z1773⟩,⟨(R Z2586 u52 52),(R Z6829 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3611,(R (R Z7835 u52 52) u104 104),Z3611,Z3611⟩⟩,⟨⟨(R Z889 u26 26),Z5024,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5650,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u62 Z2777 62),(R Z7028 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3823⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4202,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1197,(R Z5169 u84 84),Z1197,Z1197⟩,⟨Z2236,(R Z5818 u48 48),Z2236,Z2236⟩,⟨(R u57 Z3032 57),Z7470,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4562 u48 48),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1652,Z5290,Z1652,Z1652⟩,⟨(R u63 Z2417 63),Z6734,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3382,Z7712,Z3382,Z3382⟩⟩,⟨⟨Z689,Z4927,Z689,Z689⟩,⟨Z1815,Z5501,Z1815,Z1815⟩,⟨Z2640,Z6856,Z2640,Z2640⟩,Z3661⟩,⟨⟨Z932,Z5043,Z932,Z932⟩,⟨(R u71 Z2021 71),Z5683,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2826,(R (R Z7135 u28 28) u52 52),Z2826,Z2826⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z958,Z5049,Z958,Z958⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5690 u48 48),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u63 Z2833 63),Z7154,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R Z269 u38 38),Z4223,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1205,(R (R Z5175 u48 48) u84 84),Z1205,Z1205⟩,⟨Z2241,Z5824,Z2241,Z2241⟩,⟨(R u121 Z3058 121),Z7485,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u90 Z486 90),Z4571,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1658 u94 94),(R Z5296 u48 48),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2429,Z6742,Z2429,Z2429⟩,⟨Z3390,(R Z7718 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),Z4933,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1820,Z5589,Z1820,Z1820⟩,⟨Z2646,Z6862,Z2646,Z2646⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3955,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 (R u85 Z1054 85) 93),(R Z5092 u84 84),(R u93 (R u85 Z1054 85) 93),(R u93 (R u85 Z1054 85) 93)⟩,⟨(R u121 Z2125 121),Z5757,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2878,(R Z7222 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z322 71),Z4350,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5216,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u76 Z2277 76),(R Z5847 u48 48),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3120 u122 122),(R Z7547 u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z576 76),Z4625,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1714,Z5438,Z1714,Z1714⟩,⟨(R Z2502 u104 104),Z6779,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3458,(R (R Z7757 u28 28) u52 52),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z785 76),Z4982,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1859,Z5617,Z1859,Z1859⟩,⟨Z2693,Z6880,Z2693,Z2693⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4103,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1103 85),(R Z5125 u84 84),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R Z2183 u122 122),Z5776,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2929 u104 104),(R Z7276 u52 52),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u7 Z343 7),Z4445,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5249,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R (R Z2318 u13 13) u61 61),Z6357,(R (R Z2318 u13 13) u61 61),(R (R Z2318 u13 13) u61 61)⟩,⟨(R u126 Z3304 126),(R Z7594 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4667 u48 48),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1754,Z5467,Z1754,Z1754⟩,⟨(R u121 Z2542 121),(R Z6804 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3527,Z7819,Z3527,Z3527⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z5012,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1914,(R Z5635 u48 48),Z1914,Z1914⟩,⟨Z2719,(R Z6987 u104 104),Z2719,Z2719⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4163 u48 48) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5155 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2217,(R Z5800 u48 48),Z2217,Z2217⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7437,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z447,(R Z4487 u48 48),Z447,Z447⟩,⟨(R u63 (R u31 Z1572 31) 63),(R Z5278 u48 48),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨(R u126 Z2380 126),Z6720,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3351,(R Z7689 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z665,(R Z4911 u84 84),Z665,Z665⟩,⟨Z1792,Z5486,Z1792,Z1792⟩,⟨(R Z2607 u122 122),Z6835,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3620,(R (R Z7848 u52 52) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u90 Z908 90),Z5030,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1984 7),Z5668,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2800 126),Z7088,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),(R Z5058 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,Z5695,Z2083,Z2083⟩,⟨Z2852,(R Z7164 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u102 Z289 102),Z4235,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1217,(R Z5180 u84 84),Z1217,Z1217⟩,⟨Z2250,Z5829,Z2250,Z2250⟩,⟨Z3071,Z7497,Z3071,Z3071⟩⟩,⟨⟨(R Z515 u12 12),Z4583,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1672 1),Z5303,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2438,(R Z6746 u52 52),Z2438,Z2438⟩,⟨Z3417,Z7729,Z3417,Z3417⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z4954,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨Z1827,Z5593,Z1827,Z1827⟩,⟨Z2651,Z6866,Z2651,Z2651⟩,Z3708⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4055,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u93 (R u85 Z1064 85) 93),(R Z5098 u84 84),(R u93 (R u85 Z1064 85) 93),(R u93 (R u85 Z1064 85) 93)⟩,⟨Z2136,Z5762,Z2136,Z2136⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7246 u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4362,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1341,Z5220,Z1341,Z1341⟩,⟨(R u76 Z2281 76),Z5854,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u62 Z3192 62),(R (R Z7559 u52 52) u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z581 76),Z4639,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1735 u38 38),Z5444,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2506 u104 104),Z6785,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3472,(R Z7763 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z795 76),Z4986,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1867 u104 104),Z5621,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2698,(R Z6896 u104 104),Z2698,Z2698⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4115,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R (R Z5131 u48 48) u84 84),Z1114,Z1114⟩,⟨(R Z2188 u122 122),Z5781,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2936 57),(R Z7284 u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4451,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u76 Z1430 76),Z5253,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u77 Z2325 77),(R Z6493 u28 28),(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨Z3317,(R Z7607 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z598 76),Z4687,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1758,Z5471,Z1758,Z1758⟩,⟨(R u121 Z2550 121),Z6811,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3533,(R Z7823 u104 104),Z3533,Z3533⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z5016,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u102 Z1957 102),Z5640,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2743 u21 21) u61 61),(R (R Z6996 u28 28) u104 104),(R (R Z2743 u21 21) u61 61),(R (R Z2743 u21 21) u61 61)⟩,Z3789⟩⟩,⟨⟨⟨Z160,(R Z4170 u84 84),Z160,Z160⟩,⟨Z1182,(R Z5160 u84 84),Z1182,Z1182⟩,⟨Z2224,Z5805,Z2224,Z2224⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7446 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4495,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u31 Z1609 31),Z5282,(R u31 Z1609 31),(R u31 Z1609 31)⟩,⟨(R u126 Z2390 126),(R Z6726 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3357,(R Z7693 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z676 u13 13),(R Z4915 u84 84),(R Z676 u13 13),(R Z676 u13 13)⟩,⟨Z1797,(R Z5491 u48 48),Z1797,Z1797⟩,⟨(R Z2612 u122 122),(R Z6841 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3642⟩,⟨⟨Z917,Z5034,Z917,Z917⟩,⟨(R u7 Z1992 7),Z5674,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2809 126),(R Z7102 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z976,(R Z5064 u84 84),Z976,Z976⟩,⟨(R u57 Z2097 57),Z5700,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2863,(R Z7192 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R Z294 u69 69),Z4318,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1229 u84 84),(R Z5188 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2269,Z5835,Z2269,Z2269⟩,⟨Z3102,(R Z7517 u104 104),Z3102,Z3102⟩⟩,⟨⟨(R u76 Z523 76),Z4603,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1695 65),Z5308,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2451 u127 127),Z6751,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3427,(R Z7744 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R Z4959 u48 48),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨Z1836,Z5608,Z1836,Z1836⟩,⟨Z2657,Z6871,Z2657,Z2657⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4074,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1087,(R Z5117 u84 84),Z1087,Z1087⟩,⟨Z2159,Z5766,Z2159,Z2159⟩,⟨Z2909,(R Z7253 u28 28),Z2909,Z2909⟩⟩,⟨⟨Z334,Z4429,Z334,Z334⟩,⟨(R Z1365 u28 28),Z5239,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2285,Z5860,Z2285,Z2285⟩,⟨(R u126 Z3202 126),Z7584,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4651 u48 48),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u102 Z1743 102),Z5448,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u57 Z2515 57),Z6789,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3491,(R (R Z7768 u28 28) u52 52),Z3491,Z3491⟩⟩,⟨⟨Z800,Z4992,Z800,Z800⟩,⟨(R Z1894 u38 38),Z5626,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2706,Z6939,Z2706,Z2706⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4138 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R Z5135 u84 84),Z1129,Z1129⟩,⟨Z2198,(R Z5789 u48 48),Z2198,Z2198⟩,⟨(R u57 Z2945 57),Z7289,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z386 u104 104),Z4459,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u76 Z1439 76),Z5268,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u77 Z2336 77),Z6529,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3323,(R Z7616 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u77 Z632 77),Z4703,(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1768,Z5476,Z1768,Z1768⟩,⟨(R Z2582 u52 52),Z6815,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3572,Z7829,Z3572,Z3572⟩⟩,⟨⟨(R Z885 u26 26),Z5021,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1969 102),Z5645,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2766 u125 125),(R Z7017 u104 104),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3806⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4182 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1191,(R Z5166 u84 84),Z1191,Z1191⟩,⟨Z2232,Z5812,Z2232,Z2232⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7461,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4554,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1649,Z5287,Z1649,Z1649⟩,⟨Z2401,Z6730,Z2401,Z2401⟩,⟨Z3375,Z7705,Z3375,Z3375⟩⟩,⟨⟨(R u77 Z683 77),Z4922,(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1808,Z5496,Z1808,Z1808⟩,⟨(R Z2635 u52 52),(R Z6845 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3649⟩,⟨⟨Z924,(R Z5039 u48 48),Z924,Z924⟩,⟨(R u71 Z2016 71),Z5678,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2816 126),Z7124,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3923,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5068 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u121 Z2117 121),Z5753,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2874,Z7208,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z317 7),Z4339,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1233 u84 84),Z5212,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2273,(R Z5841 u48 48),Z2273,Z2273⟩,⟨Z3115,(R Z7524 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z545,Z4614,Z545,Z545⟩,⟨(R u65 Z1703 65),Z5434,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2486,Z6757,Z2486,Z2486⟩,⟨Z3452,(R Z7750 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R Z779 u12 12),Z4963,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1848,Z5612,Z1848,Z1848⟩,⟨Z2662,(R (R Z6876 u52 52) u104 104),Z2662,Z2662⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4091,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1099 u21 21),(R Z5121 u84 84),(R Z1099 u21 21),(R Z1099 u21 21)⟩,⟨Z2171,(R Z5771 u48 48),Z2171,Z2171⟩,⟨(R Z2925 u104 104),(R Z7267 u104 104),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u7 Z339 7),Z4438,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1390 u89 89) u95 95),Z5243,(R (R Z1390 u89 89) u95 95),(R (R Z1390 u89 89) u95 95)⟩,⟨Z2289,Z5869,Z2289,Z2289⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7590 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4659 u48 48),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u102 Z1750 102),Z5452,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u57 Z2522 57),(R Z6796 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3505,(R Z7808 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z808,Z4996,Z808,Z808⟩,⟨(R u102 Z1902 102),Z5630,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2715 u84 84),Z6964,(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4151 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z5150 u48 48) u84 84),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2209,(R Z5796 u48 48),Z2209,Z2209⟩,⟨(R u121 Z2955 121),(R Z7413 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4477,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5273,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u62 Z2354 62),Z6714,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3327,(R (R Z7625 u52 52) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R Z4904 u84 84),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1779,Z5482,Z1779,Z1779⟩,⟨Z2590,Z6831,Z2590,Z2590⟩,⟨Z3613,(R Z7838 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u90 Z895 90),Z5025,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5663,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u62 Z2781 62),(R (R Z7029 u52 52) u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4203,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1198,(R Z5170 u84 84),Z1198,Z1198⟩,⟨Z2237,(R Z5819 u48 48),Z2237,Z2237⟩,⟨(R u57 Z3033 57),(R Z7472 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4563 u48 48),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5292 u48 48),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u63 Z2418 63),Z6735,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3384,(R Z7713 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z696,Z4929,Z696,Z696⟩,⟨Z1816,Z5503,Z1816,Z1816⟩,⟨Z2642,(R Z6858 u104 104),Z2642,Z2642⟩,Z3663⟩,⟨⟨Z935,Z5044,Z935,Z935⟩,⟨(R u71 Z2022 71),Z5684,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z2827 63),Z7145,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34920 ok34920)
