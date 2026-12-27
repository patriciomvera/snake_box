import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s25864 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98967590469656) (lf 90117) (lf 90117)) (node (lf 12416508069) (lf 9150548943038434689100) (lf 12416508069) (lf 12416508069)) (node (lf 8855446076609906966672) (lf 7674593214670058078230) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16712130743)) (node (node (lf 112710479126669) (lf 1117012564825276506) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686383) (lf 9150621008329054142554) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769369) (lf 8191264189316566958122) (lf 66526963769369) (lf 66526963769369)) (lf 3227925)) (node (node (lf 1243039678253408274) (lf 1144039661221429348) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 8523341879) (lf 6493947543058389352456) (lf 8523341879) (lf 8523341879)) (lf 15101272273) (lf 3490135)) (node (node (lf 6375612447) (lf 1035953270701211748) (lf 6375612447) (lf 6375612447)) (node (lf 99740291179273090748661770) (lf 7969759128750899150860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 129207784521898) (lf 139649520590974))) (node (node (node (lf 1335443) (lf 8412535036313332006936) (lf 1335443) (lf 1335443)) (node (lf 1342097980609806346) (lf 8043744303011894837332) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 8043744303020015894674) (lf 7674728322658879438870) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1720444884563640414)) (node (node (lf 385031) (lf 125356406571108) (lf 385031) (lf 385031)) (node (lf 6863008549520194945170) (lf 9371999954911015813216) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1117015867454554264) (lf 999906881764573252) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3277089)) (node (node (lf 117659959222418) (lf 1053942380443287606) (lf 117659959222418) (lf 117659959222418)) (node (lf 14161584323) (lf 909828288926007304) (lf 14161584323) (lf 14161584323)) (lf 15772442787) (lf 3391845)) (node (node (lf 123156108083344) (lf 963872587053187126) (lf 123156108083344) (lf 123156108083344)) (node (lf 44535388921925) (lf 8781650055176219508748) (lf 44535388921925) (lf 44535388921925)) (lf 132507192090799) (lf 136351522422795))) (node (node (node (lf 11074084997) (lf 9150566928849641881624) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 9371981933915436531796) (lf 97318390292645) (lf 97318390292645)) (node (lf 12618104422856315822102) (lf 8191291202118238208026) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 2040049)) (node (node (lf 5435957261) (lf 981896880496263244) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 9150666053121420951658) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 8781587032269226901566) (lf 1826911) (lf 1826911)) (lf 3211569)) (node (node (lf 101715094462601) (lf 1117004869854494796) (lf 101715094462601) (lf 101715094462601)) (node (lf 117111747289221) (lf 675616911396077580) (lf 117111747289221) (lf 117111747289221)) (lf 15504007335) (lf 3424627)) (node (node (lf 160531180961796) (lf 8486529194683838267446) (lf 160531180961796) (lf 160531180961796)) (node (lf 1695823) (lf 1071944679626637332) (lf 1695823) (lf 1695823)) (lf 7584210993) (lf 139650460008459))) (node (node (node (lf 106507) (lf 12483723420) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 8634103164865969160278) (lf 4228243495) (lf 4228243495)) (node (lf 5973401685) (lf 8781587015776552484896) (lf 5973401685) (lf 5973401685)) (lf 3227913)) (node (node (lf 14027202705) (lf 1053959972092461142) (lf 14027202705) (lf 14027202705)) (node (lf 136901614297241) (lf 972852292208459784) (lf 136901614297241) (lf 136901614297241)) (lf 1144037465621479630) (lf 3342667)) (node (node (lf 120407060603027) (lf 1080981570393604182) (lf 120407060603027) (lf 120407060603027)) (node (lf 15436792014) (lf 6272568601973985820684) (lf 15436792014) (lf 15436792014)) (lf 1621361844068073572) (lf 3473791)) (node (node (lf 8412526040113556504708) (lf 1035951072080609376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040845519) (lf 999910174259494932) (lf 16040845519) (lf 16040845519)) (lf 1859795) (lf 1144034160575987723)))) (node (node (node (node (lf 155659) (lf 1008900884732313624) (lf 155659) (lf 155659)) (node (lf 12416508041) (lf 9150566957436944203852) (lf 12416508041) (lf 12416508041)) (node (lf 5839167571) (lf 7969759134248457289750) (lf 5839167571) (lf 5839167571)) (lf 16577781975)) (node (node (lf 112711552835717) (lf 1117015863360159840) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686353) (lf 9150666044325327929434) (lf 16174686353) (lf 16174686353)) (node (lf 119311441764505) (lf 972878686393663536) (lf 119311441764505) (lf 119311441764505)) (lf 3277079)) (node (node (lf 84022336846697872777953286) (lf 1144042959756312682) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200551866543) (lf 7674539163777948139528) (lf 140200551866543) (lf 140200551866543)) (lf 1013431976446263456) (lf 3473755)) (node (node (lf 4228112407) (lf 1144039661758300260) (lf 4228112407) (lf 4228112407)) (node (lf 120410282221763) (lf 909828289194442764) (lf 120410282221763) (lf 120410282221763)) (lf 69826572574827) (lf 112162266767436))) (node (node (node (lf 1089541) (lf 1116994972370796568) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 9150548947436481200212) (lf 102816082665643) (lf 102816082665643)) (node (lf 1531272257522515988) (lf 828753601236353050) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 17114783967)) (node (node (lf 81605370723245044590002182) (lf 136351522848888) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101167217918116) (lf 8634112179761805312100) (lf 101167217918116) (lf 101167217918116)) (node (lf 1558297154224275482) (lf 972891881070067792) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309861)) (node (node (lf 48929945346069) (lf 116560716267604) (lf 48929945346069) (lf 48929945346069)) (node (lf 1859779) (lf 1071957875511640072) (lf 1859779) (lf 1859779)) (lf 1603336999258325028) (lf 3391851)) (node (node (lf 2886000675) (lf 1116994974384062518) (lf 2886000675) (lf 2886000675)) (node (lf 1495239061920104516) (lf 747680004065902612) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 131407411994831) (lf 1008906378532012043))) (node (node (node (lf 13221798021) (lf 8855464059666025971736) (lf 13221798021) (lf 13221798021)) (node (lf 96768634470564) (lf 9150666041026793046100) (lf 96768634470564) (lf 96768634470564)) (node (lf 122610110881943) (lf 7010555469509138186272) (lf 122610110881943) (lf 122610110881943)) (lf 3162371)) (node (node (lf 3288604689) (lf 1080976072298594380) (lf 3288604689) (lf 3288604689)) (node (lf 135802505322647) (lf 5534653800828964536328) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701903) (lf 8191291225207982391364) (lf 69825498701903) (lf 69825498701903)) (lf 3408183)) (node (node (lf 119307817394313) (lf 1008922876843917396) (lf 119307817394313) (lf 119307817394313)) (node (lf 954875284410613892) (lf 747674506507747340) (lf 954875284410613892) (lf 954875284410613892)) (lf 16577781927) (lf 3408249)) (node (node (lf 15369281699) (lf 9372062982216054931510) (lf 15369281699) (lf 15369281699)) (node (lf 6375989323) (lf 999892582073188372) (lf 6375989323) (lf 6375989323)) (lf 132507191877809) (lf 1080976068271767563))) (node (node (node (lf 1155211) (lf 125356406440036) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 8855491115348650704982) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348761) (lf 7969930278730879074340) (lf 53332287348761) (lf 53332287348761)) (lf 3195149)) (node (node (lf 1812111379) (lf 1026940573351444570) (lf 1812111379) (lf 1812111379)) (node (lf 16711622809) (lf 6051207670890045292552) (lf 16711622809) (lf 16711622809)) (lf 53332690018385) (lf 3457357)) (node (node (lf 981870491076804746) (lf 1026940573888315482) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5436383241) (lf 8781325796003048243212) (lf 5436383241) (lf 5436383241)) (lf 58830516477995) (lf 12080873611)) (node (node (lf 10847144907794593103878) (lf 1117018064396681316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62128917192781) (lf 6272586621870053474326) (lf 62128917192781) (lf 62128917192781)) (lf 2023543) (lf 1080989262411497483)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144008873553674264) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589961) (lf 9371954907919625748556) (lf 12416589961) (lf 12416589961)) (node (lf 14698586323) (lf 855785094336987158) (lf 14698586323) (lf 14698586323)) (lf 206716307161176)) (node (node (lf 7527046280383705464964) (lf 1117024659453182064) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550840499) (lf 9150612004428334268512) (lf 12550840499) (lf 12550840499)) (node (lf 136904298930389) (lf 8781623053369664536624) (lf 136904298930389) (lf 136904298930389)) (lf 3162395)) (node (node (lf 100615582834835) (lf 102266796671030) (lf 100615582834835) (lf 100615582834835)) (node (lf 139650796011694) (lf 7674566185375712411656) (lf 139650796011694) (lf 139650796011694)) (lf 15504023779) (lf 3318163)) (node (node (lf 6509830169) (lf 1144040761269928038) (lf 6509830169) (lf 6509830169)) (node (lf 129207314800843) (lf 7453340366678639755276) (lf 129207314800843) (lf 129207314800843)) (lf 69826438324303) (lf 119858848161882))) (node (node (node (lf 4630585349) (lf 9150503878454858579992) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 9150593983432754987092) (lf 129205167038635) (lf 129205167038635)) (node (lf 14497259730) (lf 882806692369694746) (lf 14497259730) (lf 14497259730)) (lf 17114587327)) (node (node (lf 1433739) (lf 1053942379906416694) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 8855491123045232099428) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 1071975470918910040) (lf 122610245066907) (lf 122610245066907)) (lf 3260711)) (node (node (lf 18143619751945) (lf 125356809289828) (lf 18143619751945) (lf 18143619751945)) (node (lf 5704884293) (lf 7453367386077380771848) (lf 5704884293) (lf 5704884293)) (lf 125909249589412) (lf 3162479)) (node (node (lf 15235063971) (lf 8412670160794827784246) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082829) (lf 882787994900283412) (lf 114912724082829) (lf 114912724082829)) (lf 9372026984762366017742) (lf 117660227125259))) (node (node (node (lf 319495) (lf 9150666008041444212760) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 8486484176279750525014) (lf 1433647) (lf 1433647)) (node (lf 14430134423) (lf 936849888300892192) (lf 14430134423) (lf 14430134423)) (lf 3293443)) (node (node (lf 10805715085) (lf 1008922876307046484) (lf 10805715085) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 7453115184498247565320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105785658228184424395685918) (lf 8781623070961850581072) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3408193)) (node (node (lf 972878685320454294) (lf 1080980470881976404) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1026937276964839556) (lf 855760899175251980) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 843877) (lf 3539321)) (node (node (lf 11611185285) (lf 1008922877246570580) (lf 11611185285) (lf 11611185285)) (node (lf 1712335) (lf 114361557975060) (lf 1712335) (lf 1712335)) (lf 974931) (lf 1008923970718318603))) (node (node (node (lf 1155085) (lf 136351522717816) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 9372026971011221946454) (lf 12819226795) (lf 12819226795)) (node (lf 6510288981) (lf 882806693175001126) (lf 6510288981) (lf 6510288981)) (lf 3162383)) (node (node (lf 10403111059) (lf 1117012565899018330) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 828744803935240200) (lf 105015911211163) (lf 105015911211163)) (lf 1585320401457315920) (lf 3375445)) (node (node (lf 87971467575436) (lf 1117012566435889242) (lf 87971467575436) (lf 87971467575436)) (node (lf 729169) (lf 7453178237092054122508) (lf 729169) (lf 729169)) (lf 1630361895557480490) (lf 126454307315814)) (node (node (lf 12282290339) (lf 1117021362931564650) (lf 12282290339) (lf 12282290339)) (node (lf 132505178595533) (lf 7010483406417541988374) (lf 132505178595533) (lf 132505178595533)) (lf 8523800679) (lf 1144046255204073483)))) (node (node (node (node (lf 1597573) (lf 1035926880543096856) (lf 1597573) (lf 1597573)) (node (lf 101166211170440) (lf 8855473095452583051340) (lf 101166211170440) (lf 101166211170440)) (node (lf 14430134467) (lf 972878684648833046) (lf 14430134467) (lf 14430134467)) (lf 16711884985)) (node (node (lf 647185) (lf 116560313548884) (lf 647185) (lf 647185)) (node (lf 12282388643) (lf 9150621011627589025888) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867454570708) (lf 1071961177267748926) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3326235)) (node (node (lf 100065759912082) (lf 981884786405228598) (lf 100065759912082) (lf 100065759912082)) (node (lf 1597507) (lf 828755799051681800) (lf 1597507) (lf 1597507)) (lf 15772475619) (lf 3440993)) (node (node (lf 123705863938193) (lf 1117024661063794800) (lf 123705863938193) (lf 123705863938193)) (node (lf 8634058124478226456714) (lf 8191264172823892541452) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 110621361574202983892762670) (lf 126455917625355))) (node (node (node (lf 2483200005) (lf 9371900836136794882072) (lf 2483200005) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 9371972926716181774420) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1761367) (lf 7674728324857902694426) (lf 1761367) (lf 1761367)) (lf 1148553160883421374)) (node (node (lf 1187857) (lf 128655344107626) (lf 1187857) (lf 1187857)) (node (lf 105015777091763) (lf 9372026978707803340900) (lf 105015777091763) (lf 105015777091763)) (node (lf 122060489244826) (lf 7969876249829001691198) (lf 122060489244826) (lf 122060489244826)) (lf 3195179)) (node (node (lf 10330573015638421454856) (lf 954875283268862028) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 117111747289283) (lf 7674755336560062316552) (lf 117111747289283) (lf 117111747289283)) (lf 7449927719) (lf 3309935)) (node (node (lf 12013887651) (lf 9150566945342316298294) (lf 12013887651) (lf 12013887651)) (node (lf 936861435992506508) (lf 101165807435796) (lf 936861435992506508) (lf 936861435992506508)) (lf 9372026984762097385646) (lf 126456320278539))) (node (node (node (lf 10268778629) (lf 125355869569124) (lf 10268778629) (lf 10268778629)) (node (lf 7449485359) (lf 8486511197877514797142) (lf 7449485359) (lf 7449485359)) (node (lf 16577650839) (lf 7674701306558673305632) (lf 16577650839) (lf 16577650839)) (lf 3514795)) (node (node (lf 11879456905) (lf 1117009267364134996) (lf 11879456905) (lf 11879456905)) (node (lf 101717107974297) (lf 765686706262409224) (lf 101717107974297) (lf 101717107974297)) (lf 122610245099727) (lf 3408201)) (node (node (lf 1270031589404983306) (lf 1008923976355545174) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 15503909071) (lf 972854491231715340) (lf 15503909071) (lf 15503909071)) (lf 8121098341) (lf 3359103)) (node (node (lf 15369281669) (lf 1117010367815286870) (lf 15369281669) (lf 15369281669)) (node (lf 14966972619) (lf 972881979022753812) (lf 14966972619) (lf 14966972619)) (lf 1666396739890462770) (lf 1008926169741606923))) (node (node (node (lf 86321394720901) (lf 136351925371000) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040583343) (lf 8855446081551400173658) (lf 16040583343) (lf 16040583343)) (node (lf 5973385241) (lf 999900283486847014) (lf 5973385241) (lf 5973385241)) (lf 3293455)) (node (node (lf 14161240211) (lf 1117015864433901664) (lf 14161240211) (lf 14161240211)) (node (lf 104466155389082) (lf 7969669054559328321544) (lf 104466155389082) (lf 104466155389082)) (lf 123710025179345) (lf 3490133)) (node (node (lf 10738704524) (lf 1053965470187470944) (lf 10738704524) (lf 10738704524)) (node (lf 1477229061658411016) (lf 828753600296828940) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 129207851638955) (lf 126455380754443)) (node (node (lf 15503646887) (lf 9150539935839179931724) (lf 15503646887) (lf 15503646887)) (node (lf 132506252353681) (lf 6125057705276382412822) (lf 132506252353681) (lf 132506252353681)) (lf 7986667575) (lf 1026906487148806168))))) (node (node (node (node (node (lf 155653) (lf 954857689203769368) (lf 155653) (lf 155653)) (node (lf 11208532105) (lf 9371909871923351961676) (lf 11208532105) (lf 11208532105)) (node (lf 1080987069898670224) (lf 7969741119849947774998) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 17114783975)) (node (node (lf 112711552868493) (lf 1026943870812586080) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 9371981937213971415130) (lf 11879686289) (lf 11879686289)) (node (lf 8120901657) (lf 8191291210914331230250) (lf 8120901657) (lf 8120901657)) (lf 3162391)) (node (node (lf 1237015) (lf 1080990365949755494) (lf 1237015) (lf 1237015)) (node (lf 11732696719070564040734) (lf 828747002958528520) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 123709622460577) (lf 3359067)) (node (node (lf 2080595991) (lf 1053967669210726500) (lf 2080595991) (lf 2080595991)) (node (lf 113813212455107) (lf 8191120057635816423436) (lf 113813212455107) (lf 113813212455107)) (lf 1071985919098699946) (lf 100067638165515))) (node (node (node (lf 1597587) (lf 963872585039921176) (lf 1597587) (lf 1597587)) (node (lf 1342130966160039946) (lf 8265105231896812109908) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1744981) (lf 7969930271034297679894) (lf 1744981) (lf 1744981)) (lf 1720444884563640382)) (node (node (lf 385055) (lf 126455918198886) (lf 385055) (lf 385055)) (node (lf 101716973740197) (lf 9150666047623862812768) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794139) (lf 1071964475802632260) (lf 1794139) (lf 1794139)) (lf 3326241)) (node (node (lf 1253401) (lf 1080963978207559734) (lf 1253401) (lf 1253401)) (node (lf 15235326147) (lf 936849886690279432) (lf 15235326147) (lf 15235326147)) (lf 8634112179769926238370) (lf 3506533)) (node (node (lf 1335331) (lf 1008908583326974006) (lf 1335331) (lf 1335331)) (node (lf 44535388921869) (lf 693636807732150292) (lf 44535388921869) (lf 44535388921869)) (lf 140203907735783) (lf 136351522578552))) (node (node (node (lf 13221568645) (lf 8855446045267516456984) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 8855491114249139077204) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564384979) (lf 8781587012478017601562) (lf 14564384979) (lf 14564384979)) (lf 2040033)) (node (node (lf 2214731785) (lf 1008918478260535372) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669463) (lf 9372063010803357253738) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332690034775) (lf 8191327250706466537534) (lf 53332690034775) (lf 53332690034775)) (lf 3244337)) (node (node (lf 119307280507017) (lf 1144026467618766924) (lf 119307280507017) (lf 119307280507017)) (node (lf 125907840311429) (lf 693631310173995020) (lf 125907840311429) (lf 125907840311429)) (lf 16577847527) (lf 3506547)) (node (node (lf 1315106069256880132) (lf 8855464076158700388406) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5436465227) (lf 936838887815544852) (lf 5436465227) (lf 5436465227)) (lf 62129856716849) (lf 981896874993221643))) (node (node (node (lf 221195) (lf 116560313417812) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 8855464093750886432854) (lf 7449468967) (lf 7449468967)) (node (lf 48934106603545) (lf 828753601907441700) (lf 48934106603545) (lf 48934106603545)) (lf 3260681)) (node (node (lf 7674638256168252833928) (lf 1080981569856733270) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622745) (lf 1071931485487005704) (lf 12416622745) (lf 12416622745)) (lf 1144037465621446862) (lf 3375437)) (node (node (lf 120409073885339) (lf 1117010367412633686) (lf 120409073885339) (lf 120409073885339)) (node (lf 126458200178882) (lf 6493929530858903093260) (lf 126458200178882) (lf 126458200178882)) (lf 1925227) (lf 3506559)) (node (node (lf 1368103) (lf 1117015865373425760) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 972891874627551252) (lf 1712209) (lf 1712209)) (lf 1859763) (lf 1053965465221333003)))) (node (node (node (node (lf 286731) (lf 1026915283241828376) (lf 286731) (lf 286731)) (node (lf 12416589989) (lf 8412724216084984234060) (lf 12416589989) (lf 12416589989)) (node (lf 6107603027) (lf 7231916392896497319958) (lf 6107603027) (lf 6107603027)) (lf 16577781943)) (node (node (lf 112711552966797) (lf 1080989265364385892) (lf 112711552966797) (lf 112711552966797)) (node (lf 1080961229026328720) (lf 9372026973210245202010) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136904298930391) (lf 999900284157935664) (lf 136904298930391) (lf 136904298930391)) (lf 3293463)) (node (node (lf 84023517438318590189256710) (lf 1117024660526923888) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015844192430) (lf 8781343808202534502408) (lf 105015844192430) (lf 105015844192430)) (lf 6913040483) (lf 3490139)) (node (node (lf 6375596055) (lf 1053968768722354278) (lf 6375596055) (lf 6375596055)) (node (lf 129206375243971) (lf 936849886958714892) (lf 129206375243971) (lf 129206375243971)) (lf 62129856929839) (lf 116560312827915))) (node (node (node (lf 872488965) (lf 1144016570135068696) (lf 872488965) (lf 872488965)) (node (lf 129204361732267) (lf 9371909876321398472788) (lf 129204361732267) (lf 129204361732267)) (node (lf 1531272257522401300) (lf 7674611231267590848538) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 17114783935)) (node (node (lf 1187979) (lf 139650057732222) (lf 1187979) (lf 1187979)) (node (lf 12148162724) (lf 8855473108646722584676) (lf 12148162724) (lf 12148162724)) (node (lf 1558297154224209946) (lf 999913478834339920) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162407)) (node (node (lf 18143619768329) (lf 117660227895382) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161633475) (lf 7231979435594699227144) (lf 14161633475) (lf 14161633475)) (lf 125909316706469) (lf 3441003)) (node (node (lf 11208532131) (lf 1144016572148334646) (lf 11208532131) (lf 11208532131)) (node (lf 1495239061920104460) (lf 765694402843820052) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 131407411994799) (lf 1053942375476805643))) (node (node (node (lf 882795696314450053) (lf 9150611964845915668504) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 96768634470540) (lf 9372026969911710318676) (lf 96768634470540) (lf 96768634470540)) (node (lf 16577667287) (lf 7674638256163890004000) (lf 16577667287) (lf 16577667287)) (lf 3187075)) (node (node (lf 5436088337) (lf 1117004869317623884) (lf 5436088337) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 5682227753418909384712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701855) (lf 7969930299621600002122) (lf 69825498701855) (lf 69825498701855)) (lf 3424567)) (node (node (lf 119309428072601) (lf 1026937275353432148) (lf 119309428072601) (lf 119309428072601)) (node (lf 1026932878448541828) (lf 765688905285664780) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1108016365720846502) (lf 3424633)) (node (node (lf 125905692565667) (lf 1008918479200059468) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731147) (lf 936845484885409812) (lf 7449731147) (lf 7449731147)) (lf 16174948529) (lf 1144026463994478603))) (node (node (node (lf 1269899) (lf 126455918067814) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 9150639020528540401750) (lf 12819243183) (lf 12819243183)) (node (lf 8120901719) (lf 828755801064947750) (lf 8120901719) (lf 8120901719)) (lf 3244301)) (node (node (lf 1812127763) (lf 1035947772606201946) (lf 1812127763) (lf 1812127763)) (node (lf 1116994424628740248) (lf 6124994647185017716744) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 53332690018337) (lf 3490125)) (node (node (lf 981886983818403978) (lf 1035947773143072858) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 729157) (lf 6125012663782550487052) (lf 729157) (lf 729157)) (lf 1630363545429098570) (lf 12483526663)) (node (node (lf 10847144912192639614982) (lf 1144039662160953444) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7584096337) (lf 6493947550754970746902) (lf 7584096337) (lf 7584096337)) (lf 8523817079) (lf 1080989264223535204)))) (node (node (node (node (lf 1138821) (lf 102266662223896) (lf 1138821) (lf 1138821)) (node (lf 828759099600830600) (lf 8855464088253328293964) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295916739) (lf 882806692101259286) (lf 14295916739) (lf 14295916739)) (lf 16712130777)) (node (node (lf 139275) (lf 100067639132214) (lf 139275) (lf 139275)) (node (lf 12148170915) (lf 9371972933313251541088) (lf 12148170915) (lf 12148170915)) (node (lf 123709622493337) (lf 882809992917844030) (lf 123709622493337) (lf 123709622493337)) (lf 3195163)) (node (node (lf 118207768879251) (lf 918834391621926966) (lf 118207768879251) (lf 118207768879251)) (node (lf 1144019321196298414) (lf 7969714090555602108424) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 15772459235) (lf 3342687)) (node (node (lf 10625756950164884619280) (lf 1080992565509881962) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 129207314768067) (lf 7453367388276404027404) (lf 129207314768067) (lf 129207314768067)) (lf 110621361578709332567834670) (lf 123157383045216))) (node (node (node (lf 1409392645) (lf 7896161310237346398232) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649251) (lf 9371954912317672259668) (lf 102816082649251) (lf 102816082649251)) (node (lf 118761551708356) (lf 936849887898239002) (lf 118761551708356) (lf 118761551708356)) (lf 140204310388927)) (node (node (lf 1695883) (lf 1116992774689718326) (lf 1695883) (lf 1695883)) (node (lf 11437260579116744491030) (lf 9150639028225121796196) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245001371) (lf 1071978769453793374) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 48930482233365) (lf 131953879056496) (lf 48930482233365) (lf 48930482233365)) (node (lf 6778626117) (lf 7674728314962298044424) (lf 6778626117) (lf 6778626117)) (lf 125909249589412) (lf 3244399)) (node (node (lf 11476983971) (lf 8412679167994082541622) (lf 11476983971) (lf 11476983971)) (node (lf 112713566560397) (lf 936831191234035732) (lf 112713566560397) (lf 112713566560397)) (lf 9372026984762366017710) (lf 119859250413579))) (node (node (node (lf 1122313) (lf 9372062965723380514840) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 8855419057754612645974) (lf 3288719403) (lf 3288719403)) (node (lf 16577716439) (lf 972878685319921696) (lf 16577716439) (lf 16577716439)) (lf 3318163)) (node (node (lf 11879456909) (lf 1026937274816561236) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 675614712372822024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105785658223678075989245982) (lf 8781650092559614853200) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3506497)) (node (node (lf 972878684850667656) (lf 1117009267901005908) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 14430101699) (lf 882782497342128140) (lf 14430101699) (lf 14430101699)) (lf 8121098343) (lf 3187075)) (node (node (lf 15369347237) (lf 1117009268303659092) (lf 15369347237) (lf 15369347237)) (node (lf 14966989007) (lf 118759604551700) (lf 14966989007) (lf 14966989007)) (lf 974899) (lf 1053959967663112203))) (node (node (node (lf 1206973497100812292) (lf 139650057601150) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16040452267) (lf 9372062999808240975958) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 909828290939273254) (lf 66526963769429) (lf 66526963769429)) (lf 3211535)) (node (node (lf 12013723795) (lf 1144034163663290458) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 7231799291609604079624) (lf 102816351084699) (lf 102816351084699)) (lf 1585320401457315872) (lf 3391829)) (node (node (lf 10738704538) (lf 1144034164200161370) (lf 10738704538) (lf 10738704538)) (node (lf 5973352457) (lf 7674539165976971395084) (lf 5973352457) (lf 5973352457)) (lf 131407411962059) (lf 12081004555)) (node (node (lf 15503515811) (lf 1117024661466447984) (lf 15503515811) (lf 15503515811)) (node (lf 132506252353741) (lf 7674566193072293806102) (lf 132506252353741) (lf 132506252353741)) (lf 8523800663) (lf 94568470216728)))) (node (node (node (node (lf 1204363) (lf 1080962876816883736) (lf 1204363) (lf 1204363)) (node (lf 101166882275464) (lf 9150639015030982262860) (lf 101166882275464) (lf 101166882275464)) (node (lf 14430134419) (lf 999900282413105174) (lf 14430134419) (lf 14430134419)) (lf 136905708208312)) (node (node (lf 253963) (lf 117659825176662) (lf 253963) (lf 253963)) (node (lf 12282388627) (lf 9371981940512506298464) (lf 12282388627) (lf 12282388627)) (node (lf 1008925627905638552) (lf 909834889216999492) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3178785)) (node (node (lf 117657945956498) (lf 1008906384169500726) (lf 117657945956498) (lf 117657945956498)) (node (lf 5033730115) (lf 828759097586614280) (lf 5033730115) (lf 5033730115)) (lf 15504007363) (lf 3490145)) (node (node (lf 88521156264080) (lf 1144046258828066928) (lf 88521156264080) (lf 88521156264080)) (node (lf 8634058123378647646346) (lf 8781559983183671934988) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 132507192090855) (lf 128654941184106))) (node (node (node (lf 4630683653) (lf 8265105198911463276568) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 8634112170965712289876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232775720983) (lf 7674755346455666966554) (lf 52232775720983) (lf 52232775720983)) (lf 2089209)) (node (node (lf 1140957193) (lf 131953878990960) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957911) (lf 9150639029324633423974) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060489179290) (lf 8781532989073698357310) (lf 122060489179290) (lf 122060489179290)) (lf 3244331)) (node (node (lf 88520954929289) (lf 1008918478797406284) (lf 88520954929289) (lf 88520954929289)) (node (lf 125907840311491) (lf 7969930263337716285448) (lf 125907840311491) (lf 125907840311491)) (lf 61029808365607) (lf 3342703)) (node (node (lf 15235113123) (lf 9371927874227233570870) (lf 15235113123) (lf 15235113123)) (node (lf 114362968260748) (lf 855771894291628052) (lf 114362968260748) (lf 114362968260748)) (lf 9372022478413690945710) (lf 128655343566859))) (node (node (node (lf 10268844169) (lf 131952939335792) (lf 10268844169) (lf 10268844169)) (node (lf 3154468903) (lf 8634085150467459645526) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571222) (lf 7969849211738563002400) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3383707)) (node (node (lf 14026940553) (lf 1144030865128407124) (lf 14026940553) (lf 14026940553)) (node (lf 136901614297269) (lf 101164196724744) (lf 136901614297269) (lf 136901614297269)) (lf 140202699612375) (lf 3162443)) (node (node (lf 1270064574753816586) (lf 1026938374865059926) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 14362984642) (lf 999876089398591500) (lf 14362984642) (lf 14362984642)) (lf 925797) (lf 3383707)) (node (node (lf 125906229502117) (lf 1026940574290968666) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040714443) (lf 909834881834975252) (lf 16040714443) (lf 16040714443)) (lf 2023651) (lf 1026940568519524363))) (node (node (node (lf 95117487743109) (lf 139650460254334) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369155862660497424) (lf 9150593986731289870426) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526426865689) (lf 1071957877524906022) (lf 66526426865689) (lf 66526426865689)) (lf 3326223)) (node (node (lf 945853788618670227) (lf 1035953270164340836) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 102816283967642) (lf 8781325793804024987656) (lf 102816283967642) (lf 102816283967642)) (lf 15101321425) (lf 3359063)) (node (node (lf 2214846491) (lf 1080987067951743072) (lf 2214846491) (lf 2214846491)) (node (lf 1663051) (lf 828755799320117260) (lf 1663051) (lf 1663051)) (lf 130857656139978) (lf 128654404313194)) (node (node (lf 127005875298467) (lf 8043744298613848326220) (lf 127005875298467) (lf 127005875298467)) (node (lf 1080987069898670284) (lf 6272640665065582018582) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 17114800375) (lf 1035913686403563544))))) (node (node (node (node (node (lf 286725) (lf 963864888458526744) (lf 286725) (lf 286725)) (node (lf 12416589991) (lf 8634058123372137234508) (lf 12416589991) (lf 12416589991)) (node (lf 1080987069898653840) (lf 6494019608349008805910) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 17114783959)) (node (node (lf 95118293049477) (lf 1035951070067343456) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686381) (lf 8855491117547673960538) (lf 16174686381) (lf 16174686381)) (node (lf 123709622509781) (lf 8781650071668893925418) (lf 123709622509781) (lf 123709622509781)) (lf 3211543)) (node (node (lf 30238650343447) (lf 1117019162968784998) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911309487) (lf 7231817306008113594376) (lf 105015911309487) (lf 105015911309487)) (lf 15101272225) (lf 3391835)) (node (node (lf 4228112411) (lf 1080989266974998628) (lf 4228112411) (lf 4228112411)) (node (lf 120410416455883) (lf 855785093665898508) (lf 120410416455883) (lf 120410416455883)) (lf 1957999) (lf 12483723275))) (node (node (node (lf 1597603) (lf 981886983549435928) (lf 1597603) (lf 1597603)) (node (lf 10994736874783047434250) (lf 8412679184486756958292) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48933972254741) (lf 8191291199919214952470) (lf 48933972254741) (lf 48933972254741)) (lf 1720444884563509310)) (node (node (lf 647199) (lf 128654941454442) (lf 647199) (lf 647199)) (node (lf 101167217918116) (lf 9372026976508780085344) (lf 101167217918116) (lf 101167217918116)) (node (lf 52232909840411) (lf 936859785516154954) (lf 52232909840411) (lf 52232909840411)) (lf 3195173)) (node (node (lf 18143619768341) (lf 1116992775226589238) (lf 18143619768341) (lf 18143619768341)) (node (lf 1663171) (lf 972878683709308936) (lf 1663171) (lf 1663171)) (lf 1876069) (lf 3342697)) (node (node (lf 2617548835) (lf 1026922981836488758) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 720658405899026452) (lf 42336231399437) (lf 42336231399437)) (lf 132507192058031) (lf 139650057355275))) (node (node (node (lf 11074117765) (lf 9150593950447406153752) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 9150639019429028773972) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441748119) (lf 828753601639006240) (lf 119311441748119) (lf 119311441748119)) (lf 1974497)) (node (node (lf 3288473609) (lf 1026932876770050124) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841255) (lf 9372063014101892137072) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701915) (lf 7674755369545411149892) (lf 69825498701915) (lf 69825498701915)) (lf 3309873)) (node (node (lf 119309428007063) (lf 963886880570130516) (lf 119309428007063) (lf 119309428007063)) (node (lf 125908377182341) (lf 720652908340871180) (lf 125908377182341) (lf 125908377182341)) (lf 135805726941351) (lf 3252619)) (node (node (lf 11611185315) (lf 9371972910223507357750) (lf 11611185315) (lf 11611185315)) (node (lf 6376005711) (lf 101166210138132) (lf 6376005711) (lf 6376005711)) (lf 7583965233) (lf 1008918473160097803))) (node (node (node (lf 352267) (lf 117659825045590) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 9371972927815693402198) (lf 7449600047) (lf 7449600047)) (node (lf 6510288983) (lf 936849888569327652) (lf 6510288983) (lf 6510288983)) (lf 3293449)) (node (node (lf 1204243) (lf 1144031964640034902) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 5682272789415183171592) (lf 16711622837) (lf 16711622837)) (lf 1144036915530088654) (lf 3391821)) (node (node (lf 120409073868947) (lf 1144031965176905814) (lf 120409073868947) (lf 120409073868947)) (node (lf 5973352517) (lf 828744804203675660) (lf 5973352517) (lf 5973352517)) (lf 61030076801099) (lf 98966248185880)) (node (node (lf 56628540203047) (lf 1144037463137697888) (lf 56628540203047) (lf 56628540203047)) (node (lf 6510223437) (lf 999913472794427412) (lf 6510223437) (lf 6510223437)) (lf 1728691) (lf 1080987063388209163)))) (node (node (node (node (lf 286739) (lf 1080958478770372632) (lf 286739) (lf 286739)) (node (lf 11879620745) (lf 8855446073854818779212) (lf 11879620745) (lf 11879620745)) (node (lf 6107619411) (lf 7674638250666331865110) (lf 6107619411) (lf 6107619411)) (lf 16577650871)) (node (node (lf 6346382602072256233604) (lf 1117018062383415396) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 9372063002007264231514) (lf 1466419) (lf 1466419)) (node (lf 123709622509721) (lf 1071957878195994672) (lf 123709622509721) (lf 123709622509721)) (lf 3326231)) (node (node (lf 84023517546408279848181766) (lf 1144046258291196016) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 139650796044470) (lf 828750301493461000) (lf 139650796044470) (lf 139650796044470)) (lf 7181475939) (lf 3211615)) (node (node (lf 6375858207) (lf 1080990366486626406) (lf 6375858207) (lf 6375858207)) (node (lf 129207314784459) (lf 972878683977744396) (lf 129207314784459) (lf 129207314784459)) (lf 69826572574823) (lf 117659824472075))) (node (node (node (lf 1409359877) (lf 8265060162915189489688) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 8412724220483030745172) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311307530437) (lf 8191120065332397817882) (lf 119311307530437) (lf 119311307530437)) (lf 17114718431)) (node (node (lf 1433745) (lf 963870387358842934) (lf 1433745) (lf 1433745)) (node (lf 12349513892) (lf 9150621013826612281444) (lf 12349513892) (lf 12349513892)) (node (lf 1558295504352788506) (lf 1071971072872398928) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211559)) (node (node (lf 48930482233367) (lf 119859251150938) (lf 48930482233367) (lf 48930482233367)) (node (lf 15235375299) (lf 7674701293364533772296) (lf 15235375299) (lf 15235375299)) (lf 15369781444) (lf 3457387)) (node (node (lf 11476967587) (lf 8043699250522946633782) (lf 11476967587) (lf 11476967587)) (node (lf 1495237412451287052) (lf 792716001010696212) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 140203773485263) (lf 1080963973643681803))) (node (node (node (lf 73735) (lf 9371972893730832941080) (lf 73735) (lf 73735)) (node (lf 95119165653132) (lf 9372062998708729348180) (lf 95119165653132) (lf 95119165653132)) (node (lf 14564384919) (lf 8781442900588476366880) (lf 14564384919) (lf 14564384919)) (lf 3195139)) (node (node (lf 5436219409) (lf 1144026467081896012) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 6272523563778688778248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451415) (lf 8191291228506517274698) (lf 69825364451415) (lf 69825364451415)) (lf 3277119)) (node (node (lf 828750302635278472) (lf 1035944474608189524) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1026937276495052932) (lf 792710503452540940) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7584145509) (lf 3449251)) (node (node (lf 125906229436579) (lf 1117004870257147980) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449862223) (lf 104465953177620) (lf 7449862223) (lf 7449862223)) (lf 132507124760752) (lf 1080980466318344203))) (node (node (node (lf 1400971) (lf 128654941323370) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 9371999949413457674326) (lf 16040468655) (lf 16040468655)) (node (lf 5973401625) (lf 828759099599880230) (lf 5973401625) (lf 5973401625)) (lf 3260685)) (node (node (lf 5570224147) (lf 1053962171115716698) (lf 5570224147) (lf 5570224147)) (node (lf 105015911276715) (lf 6272568599774962565128) (lf 105015911276715) (lf 105015911276715)) (lf 53332689952801) (lf 3178833)) (node (node (lf 981886983751221386) (lf 1053962171652587610) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5973254153) (lf 6272586616372495335436) (lf 5973254153) (lf 5973254153)) (lf 1630363545429098538) (lf 12483526667)) (node (node (lf 10847144912193109417990) (lf 1117019163908309094) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6510223377) (lf 828747003898052630) (lf 6510223377) (lf 6510223377)) (lf 8121147479) (lf 1144039658134208523)))) (node (node (node (node (lf 1204357) (lf 963869286505037848) (lf 1204357) (lf 1204357)) (node (lf 101166882275492) (lf 9150611993433217990732) (lf 101166882275492) (lf 101166882275492)) (node (lf 14295916691) (lf 909828289865531414) (lf 14295916691) (lf 14295916691)) (lf 16712130745)) (node (node (lf 253969) (lf 12483723436) (lf 253969) (lf 253969)) (node (lf 12148170899) (lf 8634112177562782056544) (lf 12148170899) (lf 12148170899)) (node (lf 136903762026649) (lf 936853188446388286) (lf 136903762026649) (lf 136903762026649)) (lf 3244315)) (node (node (lf 118209782161559) (lf 954863188640956470) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228259873) (lf 828752500516749320) (lf 4228259873) (lf 4228259873)) (lf 15369789635) (lf 3375457)) (node (node (lf 88521223381137) (lf 1117021362528911466) (lf 88521223381137) (lf 88521223381137)) (node (lf 8043708269824413548682) (lf 7674755338759085572108) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 110620845065368920025317422) (lf 125356405981195))) (node (node (node (lf 2483134469) (lf 8265096191712208519192) (lf 2483134469) (lf 2483134469)) (node (lf 129205167055019) (lf 8855464092651374805076) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295908548) (lf 972878684917268506) (lf 14295908548) (lf 14295908548)) (lf 140204310257855)) (node (node (lf 1695919) (lf 125356809224292) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578646) (lf 9371999957110039068772) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410684874907) (lf 7453367415764194721854) (lf 120410684874907) (lf 120410684874907)) (lf 3326247)) (node (node (lf 48929945329673) (lf 136351925567608) (lf 48929945329673) (lf 48929945329673)) (node (lf 6778691653) (lf 7969876220142187741192) (lf 6778691653) (lf 6778691653)) (lf 15369535652) (lf 3260783)) (node (node (lf 12013854883) (lf 9150548930943806783542) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 972859988789870612) (lf 114912724033677) (lf 114912724033677)) (lf 8855513644349823500462) (lf 125356808634379))) (node (node (node (lf 9739988966106397196292) (lf 12081004700) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 9150566962934502342742) (lf 3288719399) (lf 3288719399)) (node (lf 14967038103) (lf 999900283084193824) (lf 14967038103) (lf 14967038103)) (lf 3350935)) (node (node (lf 14026940557) (lf 1053958872580833364) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 693629111150739464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123710025195735) (lf 3522881)) (node (node (lf 972878685320454280) (lf 1144030865665278036) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 15503843523) (lf 909804095509004300) (lf 15503843523) (lf 15503843523)) (lf 925799) (lf 3219847)) (node (node (lf 12148056197) (lf 1144030866067931220) (lf 12148056197) (lf 12148056197)) (node (lf 16040730831) (lf 882809985133166612) (lf 16040730831) (lf 16040730831)) (lf 811091) (lf 1080981565829988363))) (node (node (node (lf 9887797105876965343236) (lf 102266796474422) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819226791) (lf 8412724223781565628506) (lf 12819226791) (lf 12819226791)) (node (lf 53332287332377) (lf 936849888703545382) (lf 53332287332377) (lf 53332287332377)) (lf 3244303)) (node (node (lf 14161207443) (lf 1026943871886327904) (lf 14161207443) (lf 14161207443)) (node (lf 104466155454634) (lf 7453160220494521352200) (lf 104466155454634) (lf 104466155454634)) (lf 1585320401457250336) (lf 3424597)) (node (node (lf 87971467575436) (lf 1026943872423198816) (lf 87971467575436) (lf 87971467575436)) (node (lf 663561) (lf 8781343810401557757964) (lf 663561) (lf 663561)) (lf 131407411962027) (lf 119858311290970)) (node (node (lf 12282355879) (lf 1144050657277231224) (lf 12282355879) (lf 12282355879)) (node (lf 123709085556881) (lf 7969714098252183502870) (lf 123709085556881) (lf 123709085556881)) (lf 8523800631) (lf 98966516727832)))) (node (node (node (node (lf 1335435) (lf 1116991673835913240) (lf 1335435) (lf 1335435)) (node (lf 101166882259080) (lf 9150666036628746534988) (lf 101166882259080) (lf 101166882259080)) (node (lf 14698569923) (lf 7674701301061115166742) (lf 14698569923) (lf 14698569923)) (lf 2089087)) (node (node (lf 385035) (lf 119858848432218) (lf 385035) (lf 385035)) (node (lf 12550824099) (lf 8855491120846208843872) (lf 12550824099) (lf 12550824099)) (node (lf 1117012018962530456) (lf 936856486981271620) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3211553)) (node (node (lf 963870386017198226) (lf 1026920782679015478) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1614019) (lf 855785093397463048) (lf 1614019) (lf 1614019)) (lf 15504007331) (lf 3514795)) (node (node (lf 123156108116120) (lf 1144050656874578040) (lf 123156108116120) (lf 123156108116120)) (node (lf 8634058124478159274122) (lf 7969930265536739541004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 140203907735787) (lf 131953475846155))) (node (node (node (lf 4630814725) (lf 8412679151501408124952) (lf 4630814725) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 8855473099850629562452) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12618104422856315822162) (lf 8191264180520473935898) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 2089201)) (node (node (lf 2214731789) (lf 136351925502072) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091751) (lf 9150666050922397696102) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410617757850) (lf 7969930293024530235454) (lf 120410617757850) (lf 120410617757850)) (lf 3309867)) (node (node (lf 101715631349911) (lf 1026932877306921036) (lf 101715631349911) (lf 101715631349911)) (node (lf 125908377182403) (lf 8191291192222633558024) (lf 125908377182403) (lf 125908377182403)) (lf 16040911075) (lf 3482023)) (node (node (lf 8338730055520019054755) (lf 8412724203990356328502) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713499443340) (lf 936836688792256532) (lf 112713499443340) (lf 112713499443340)) (lf 1974385) (lf 131953878499339))) (node (node (node (lf 83572548509828) (lf 136350985846904) (lf 83572548509828) (lf 83572548509828)) (node (lf 4228243499) (lf 8855446079352376918102) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 8191210140623480274976) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 11879587985) (lf 981902378054402134) (lf 11879587985) (lf 11879587985)) (node (lf 12416639129) (lf 909801896485748744) (lf 12416639129) (lf 12416639129)) (lf 1008928926708973774) (lf 3195211)) (node (node (lf 10404368998033136959498) (lf 1035945574119817302) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15436726466) (lf 1071933684510261260) (lf 15436726466) (lf 15436726466)) (lf 991333) (lf 3408255)) (node (node (lf 125905692565637) (lf 1117012566838542426) (lf 125905692565637) (lf 125905692565637)) (node (lf 1827023) (lf 936856480001851412) (lf 1827023) (lf 1827023)) (lf 2023635) (lf 1053962166686400523))) (node (node (node (lf 112709673787525) (lf 1053954473460580428) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702701) (lf 8855464095949909688410) (lf 11879702701) (lf 11879702701)) (node (lf 8120967257) (lf 7969930279830390702118) (lf 8120967257) (lf 8120967257)) (lf 3178773)) (node (node (lf 1243006692703223812) (lf 1080989266438127716) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 855786745484361882) (lf 6125012661583527231496) (lf 855786745484361882) (lf 855786745484361882)) (lf 123710025113761) (lf 3408215)) (node (node (lf 2214846487) (lf 1117015864970772576) (lf 2214846487) (lf 2214846487)) (node (lf 58829979623499) (lf 7231889365801174908940) (lf 58829979623499) (lf 58829979623499)) (lf 130857656139946) (lf 131952939196528)) (node (node (lf 1035927981531652258) (lf 8412679180088710447180) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1008921229322190992) (lf 6494001593950499291158) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16712130791) (lf 1080949682677350424))))) (node (node (node (node (node (lf 548869) (lf 981879286968041496) (lf 548869) (lf 548869)) (node (lf 11879637129) (lf 8855419052257054507084) (lf 11879637129) (lf 11879637129)) (node (lf 1728595) (lf 7674611229068567592982) (lf 1728595) (lf 1728595)) (lf 17114783927)) (node (node (lf 112710479093893) (lf 1080987066341130336) (lf 112710479093893) (lf 112710479093893)) (node (lf 132503030833297) (lf 9150639022727563657306) (lf 132503030833297) (lf 132503030833297)) (node (lf 136903762043093) (lf 936849889374634032) (lf 136903762043093) (lf 136903762043093)) (lf 3227927)) (node (node (lf 47832447000599) (lf 1117021361992040554) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200551866551) (lf 7453178234893030866952) (lf 140200551866551) (lf 140200551866551)) (lf 15101206689) (lf 3440987)) (node (node (lf 6375596059) (lf 1117018063994028132) (lf 6375596059) (lf 6375596059)) (node (lf 129206509478091) (lf 882806691430170636) (lf 129206509478091) (lf 129206509478091)) (lf 62129856929895) (lf 112162266251275))) (node (node (node (lf 873787397950750852) (lf 1008908581313708056) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 96218878664867) (lf 8634040113371674230868) (lf 96218878664867) (lf 96218878664867)) (node (lf 1531272257522516036) (lf 8191075029336124031002) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1720444884026638398)) (node (node (lf 647215) (lf 131953476337776) (lf 647215) (lf 647215)) (node (lf 12349513906) (lf 9372063005305799114848) (lf 12349513906) (lf 12349513906)) (node (lf 1558297154224275530) (lf 999910180299456586) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227941)) (node (node (lf 13745439023113) (lf 1144014372990861366) (lf 13745439023113) (lf 13745439023113)) (node (lf 1728707) (lf 999900281473581064) (lf 1728707) (lf 1728707)) (lf 6778560549) (lf 3359083)) (node (node (lf 2885984291) (lf 1035930181091246134) (lf 2885984291) (lf 2885984291)) (node (lf 44535388872717) (lf 738672804676943892) (lf 44535388872717) (lf 44535388872717)) (lf 140203773485287) (lf 918834384642424843))) (node (node (node (lf 13221601413) (lf 9371954879332323426328) (lf 13221601413) (lf 13221601413)) (node (lf 792728653582860428) (lf 9371999948313946046548) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14967054551) (lf 828759099197227040) (lf 14967054551) (lf 14967054551)) (lf 139654621692128)) (node (node (lf 5435957257) (lf 1035940076024807500) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841239) (lf 630578715964833800) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701911) (lf 7969930296323065118788) (lf 69825498701911) (lf 69825498701911)) (lf 3326257)) (node (node (lf 101715631349897) (lf 981901279079645268) (lf 101715631349897) (lf 101715631349897)) (node (lf 1026937276964839618) (lf 738667307118788620) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16040911015) (lf 3375481)) (node (node (lf 12148056227) (lf 9371999931821271629878) (lf 12148056227) (lf 12148056227)) (node (lf 7449747535) (lf 936839987327189012) (lf 7449747535) (lf 7449747535)) (lf 16175194321) (lf 1053954470104891403))) (node (node (node (lf 614411) (lf 123157383184480) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 9371981935014948159574) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769431) (lf 972878685588357156) (lf 66526963769431) (lf 66526963769431)) (lf 3178765)) (node (node (lf 1543675923) (lf 1008926174841929818) (lf 1543675923) (lf 1543675923)) (node (lf 136901614280857) (lf 5903633718300100444168) (lf 136901614280857) (lf 136901614280857)) (lf 1843297) (lf 3440973)) (node (node (lf 837755303000948874) (lf 1008926175378800730) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 663621) (lf 7453160222693544607756) (lf 663621) (lf 663621)) (lf 61030076604459) (lf 12080873483)) (node (node (lf 10846928735012479320070) (lf 1080989267377651812) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7583965261) (lf 1071971067906097172) (lf 7583965261) (lf 7583965261)) (lf 135255098540210) (lf 1144037459110920203)))) (node (node (node (node (lf 548899) (lf 1116987275789402136) (lf 548899) (lf 548899)) (node (lf 12416491657) (lf 9150593979034708475980) (lf 12416491657) (lf 12416491657)) (node (lf 14430150867) (lf 7969786155846221561878) (lf 14430150867) (lf 14430150867)) (lf 2039929)) (node (node (lf 7526974222789667537028) (lf 1144039660147687524) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282405043) (lf 8855464099248444571744) (lf 12282405043) (lf 12282405043)) (node (lf 136903762043033) (lf 7969930285327948841008) (lf 136903762043033) (lf 136903762043033)) (lf 3490073)) (node (node (lf 84023517546408279781031942) (lf 1144050656337707128) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 139650796044462) (lf 7010483398720960593928) (lf 139650796044462) (lf 139650796044462)) (lf 7181492323) (lf 3277151)) (node (node (lf 1318945) (lf 1117019163505655910) (lf 1318945) (lf 1318945)) (node (lf 129206509461699) (lf 7231979437793722482700) (lf 129206509461699) (lf 129206509461699)) (lf 69826438324327) (lf 119858847760395))) (node (node (node (lf 2483101701) (lf 8855355973274968883224) (lf 2483101701) (lf 2483101701)) (node (lf 129204227498147) (lf 8634085149367948017748) (lf 129204227498147) (lf 129204227498147)) (node (lf 118761551708356) (lf 7674638252865355120666) (lf 118761551708356) (lf 118761551708356)) (lf 17114718399)) (node (node (lf 1695889) (lf 1026920782142144566) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 9371981942711529554020) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 999917876880851032) (lf 122610245066955) (lf 122610245066955)) (lf 3227943)) (node (node (lf 48929945346057) (lf 123157786034272) (lf 48929945346057) (lf 48929945346057)) (node (lf 1613893) (lf 7969849198544423469064) (lf 1613893) (lf 1613893)) (lf 15369781412) (lf 3506539)) (node (node (lf 12013838499) (lf 9150503894947532996662) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082885) (lf 101165136265236) (lf 114912724082885) (lf 114912724082885)) (lf 140203773485231) (lf 112162668904459))) (node (node (node (lf 188423) (lf 9150638986443679940632) (lf 188423) (lf 188423)) (node (lf 96768634421388) (lf 8412697199984778100822) (lf 96768634421388) (lf 96768634421388)) (node (lf 14967038163) (lf 882806692772347936) (lf 14967038163) (lf 14967038163)) (lf 3260675)) (node (node (lf 9731940489) (lf 981901278542774356) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 828739306377019400) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105784551419033653416149022) (lf 8191327260602071187536) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3350935)) (node (node (lf 972865490711134344) (lf 1053958873117704276) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8412670172895966150788) (lf 101164465160204) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8121016421) (lf 3506553)) (node (node (lf 12148121765) (lf 1144026468021420108) (lf 12148121765) (lf 12148121765)) (node (lf 14027448523) (lf 107764488110100) (lf 14027448523) (lf 14027448523)) (lf 974947) (lf 1144030862041055243))) (node (node (node (lf 1663115) (lf 131953476206704) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 9150666042126304673878) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882073) (lf 855785095410728998) (lf 66526426882073) (lf 66526426882073)) (lf 3293453)) (node (node (lf 5570256915) (lf 1080983768879988826) (lf 5570256915) (lf 5570256915)) (node (lf 105015911276699) (lf 6493929528659879837704) (lf 105015911276699) (lf 105015911276699)) (lf 53332287299617) (lf 3342673)) (node (node (lf 88521223397517) (lf 1080983769416859738) (lf 88521223397517) (lf 88521223397517)) (node (lf 565257) (lf 6493947545257412608012) (lf 565257) (lf 565257)) (lf 1630363545428901930) (lf 125354795688036)) (node (node (lf 88859811120685952352403462) (lf 1144040761672581222) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 101553901350691461298487312) (lf 828750302432985110) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 8121147447) (lf 1080992560946429963)))) (node (node (node (node (lf 1335429) (lf 1026919681288339480) (lf 1335429) (lf 1335429)) (node (lf 96768164659336) (lf 9371972922318135263308) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698602707) (lf 936849887629803542) (lf 14698602707) (lf 14698602707)) (lf 136905775325369)) (node (node (lf 385041) (lf 112162267037772) (lf 385041) (lf 385041)) (node (lf 12550856883) (lf 8855473106447699329120) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930329) (lf 972881985465417790) (lf 136904298930329) (lf 136904298930329)) (lf 3277083)) (node (node (lf 118209782145171) (lf 963870387895713846) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926021586976) (lf 828753600028393480) (lf 175926021586976) (lf 175926021586976)) (lf 15369789603) (lf 3408225)) (node (node (lf 123705863938201) (lf 1144042960293183594) (lf 123705863938201) (lf 123705863938201)) (node (lf 8634004080183119200394) (lf 7969903243938975268876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 110621361578709332299202606) (lf 125356406300772))) (node (node (node (lf 4630618117) (lf 9150539907251877609496) (lf 4630618117) (lf 4630618117)) (node (lf 129205167022243) (lf 9150611997831264501844) (lf 129205167022243) (lf 129205167022243)) (node (lf 14497259716) (lf 7674701303260138422298) (lf 14497259716) (lf 14497259716)) (lf 140203773386943)) (node (node (lf 113261375783050) (lf 126456320852070) (lf 113261375783050) (lf 113261375783050)) (node (lf 11437512784544503480342) (lf 9150666049822886068324) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122060489244874) (lf 7674728344649111994430) (lf 122060489244874) (lf 122060489244874)) (lf 3162411)) (node (node (lf 48930482233353) (lf 139650460450942) (lf 48930482233353) (lf 48930482233353)) (node (lf 55531042086981) (lf 8191237149027105013768) (lf 55531042086981) (lf 55531042086981)) (lf 1892455) (lf 3285391)) (node (node (lf 15235080355) (lf 9371909859828724056118) (lf 15235080355) (lf 15235080355)) (node (lf 114362968260804) (lf 1071939182068416532) (lf 114362968260804) (lf 114362968260804)) (lf 9372026984762365821102) (lf 125356808953956))) (node (node (node (lf 9731907717) (lf 12483657884) (lf 9731907717) (lf 9731907717)) (node (lf 4228259887) (lf 8412724221582542372950) (lf 4228259887) (lf 4228259887)) (node (lf 135804653068439) (lf 7231979448788838760480) (lf 135804653068439) (lf 135804653068439)) (lf 3449251)) (node (node (lf 10805715081) (lf 1080980470345105492) (lf 10805715081) (lf 10805715081)) (node (lf 12416639157) (lf 720650709317615624) (lf 12416639157) (lf 12416639157)) (lf 140202833862871) (lf 3547567)) (node (node (lf 1269787) (lf 981902378591273046) (lf 1269787) (lf 1269787)) (node (lf 15503909059) (lf 936825693675880460) (lf 15503909059) (lf 15503909059)) (lf 991335) (lf 3416479)) (node (node (lf 15369412773) (lf 1008923976758198358) (lf 15369412773) (lf 15369412773)) (node (lf 1695947) (lf 936853181466918932) (lf 1695947) (lf 1695947)) (lf 679987) (lf 1144031961552699403))) (node (node (node (lf 1207006482449645572) (lf 123157785837664) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16040452263) (lf 8486511200076538052698) (lf 16040452263) (lf 16040452263)) (node (lf 8120901717) (lf 972878685722574886) (lf 8120901717) (lf 8120901717)) (lf 3260687)) (node (node (lf 12013756563) (lf 1053965469650600032) (lf 12013756563) (lf 12013756563)) (node (lf 104466155454618) (lf 7674521149379438624776) (lf 104466155454618) (lf 104466155454618)) (lf 1585320401054597152) (lf 3473749)) (node (node (lf 10537353356) (lf 1035951071677956192) (lf 10537353356) (lf 10537353356)) (node (lf 729097) (lf 6272613637970259607564) (lf 729097) (lf 729097)) (lf 131407411765419) (lf 123156846174304)) (node (node (lf 15503581351) (lf 8855392030659290234956) (lf 15503581351) (lf 15503581351)) (node (lf 132505178579089) (lf 8191075027137100775446) (lf 132505178579089) (lf 132505178579089)) (lf 7986798647) (lf 102265051611160)))) (node (node (node (node (lf 1597579) (lf 837769596450029592) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 9372062994310682837068) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 8191210135125922136086) (lf 14698569875) (lf 14698569875)) (lf 69826438225983)) (node (node (lf 647179) (lf 123157383315552) (lf 647179) (lf 647179)) (node (lf 12550824083) (lf 9150639026026098540640) (lf 12550824083) (lf 12550824083)) (node (lf 1117015867454570648) (lf 972885284000301124) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3244321)) (node (node (lf 117659959230615) (lf 1035927981933772854) (lf 117659959230615) (lf 117659959230615)) (node (lf 13624713411) (lf 882806691161735176) (lf 13624713411) (lf 13624713411)) (lf 15772442819) (lf 3375461)) (node (node (lf 123156108116112) (lf 954865387798429750) (lf 123156108116112) (lf 123156108116112)) (node (lf 1679437) (lf 8191291194421656813580) (lf 1679437) (lf 1679437)) (lf 132507192090831) (lf 131953476067440))) (node (node (node (lf 9463472261) (lf 9150548914451132366872) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 9150621005030519259220) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511432038939215151126) (lf 7969930273233320935450) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2089185)) (node (node (lf 3288473613) (lf 954875282731991116) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 9372063008604333998182) (lf 105015777091735) (lf 105015777091735)) (node (lf 999919527894007962) (lf 8191291221909447508030) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178801)) (node (node (lf 119307817394327) (lf 1080976072835465292) (lf 119307817394327) (lf 119307817394327)) (node (lf 125908377247941) (lf 8781650052977196253192) (lf 125908377247941) (lf 125908377247941)) (lf 131407143526567) (lf 3391859)) (node (node (lf 1351717) (lf 9150593966940080570422) (lf 1351717) (lf 1351717)) (node (lf 114362968211596) (lf 972865486348091412) (lf 114362968211596) (lf 114362968211596)) (lf 7584211025) (lf 136351925231736))) (node (node (node (lf 1138699) (lf 100067639001142) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 9150593984532266614870) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348821) (lf 7674755349754201849888) (lf 53332287348821) (lf 53332287348821)) (lf 3211529)) (node (node (lf 14027071633) (lf 1026938374328189014) (lf 14027071633) (lf 14027071633)) (node (lf 16711622839) (lf 936823494652624904) (lf 16711622839) (lf 16711622839)) (lf 1144037465621479638) (lf 3244363)) (node (node (lf 102814874558611) (lf 1053959972629332054) (lf 102814874558611) (lf 102814874558611)) (node (lf 15436792002) (lf 6124994649384040972300) (lf 15436792002) (lf 15436792002)) (lf 991345) (lf 3441023)) (node (node (lf 125906229436549) (lf 1026943872825852000) (lf 125906229436549) (lf 125906229436549)) (node (lf 1958095) (lf 936859778536783892) (lf 1958095) (lf 1958095)) (lf 2023603) (lf 1080983764853276683))) (node (node (node (lf 95118293082253) (lf 1117010365802020950) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030849709) (lf 9371972930014716657754) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288921) (lf 999900283755282474) (lf 6510288921) (lf 6510288921)) (lf 3195157)) (node (node (lf 10182981044251920580612) (lf 1117018063457157220) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564735) (lf 6272586614173472079880) (lf 1564735) (lf 1564735)) (lf 15101321377) (lf 3424599)) (node (node (lf 4228128799) (lf 1144037462735044704) (lf 4228128799) (lf 4228128799)) (node (lf 99739700883462732043010058) (lf 7453250294686092181516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 130857655943338) (lf 139649520484363)) (node (node (lf 11879637157) (lf 8855401037858544992332) (lf 11879637157) (lf 11879637157)) (node (lf 1080978823360118928) (lf 828753600967917590) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16712130775) (lf 1116978479696379928))))))
set_option maxRecDepth 524288 in
private def p25864 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8923abc0ff08c2042a3aac3230642179a3a9c2790c5e0c423a6c63f06191d1638d84f085a7037c1fe42cb8596177c169474380460d6a3a0c0511acd1cf60288d6c8e77347c22d473982fa375239bc17d1b651cc60be8d8080ab013402a415980c605620f3c05103cd01de030807682bb018c0ae407380c201ca1c0c067070107ae02881ea83df01440f741ed80a207b2087c04f021d042e027810a821b013c0864109809e04221bfc06706fd01d60308074844b0194112422380ca088a0adc06302b51cb63a687408dff1d3437f46e58eae1b92353c7450d4d1a063a286808e3b1d4c6d846498ea6192236dc7530e611b5e3a986da8dab1b5c36a471b8e3a1c6a385c71d0e151c0638e87008df31c7437c46eb8e3a1baa393c73d0e591ba639e86e88e4b1d6c39346cf8d9e1cea389c6cf0e491c4636787128ddf1b3c377470f8e221ce2354c7110d511a9639b870e8d431cdc350464d8eaa1932328c7550d4917663a185d880231944008464f8c9e0042326c64d0021192632480109acb01446b24deb82f637aa69bc06d1a6d34e60368d389be7036c67f4d0f81be343a1cac06f072902460348090872f01bc1cb439b80de0e6a11fc06d047d08e60368238847701b411d4cef80da33ba11ec06d0479023e034808e811b01a40464cdf80d6337a0b4c06b02d1059e03581669a3b0c9468e4df1808634426f7c137032537b609e81189bd7018c07481589bd3147c0134de78a6e379618c835c9b1703146c54de3827604626afc03f1abd3786011835c9bbf140c2014ddd81be100a6edc4e109c6376620b84bc9baf037c1ff4d8d83121aca370c4c711b91a4636786e08ce31d4c348464b8192019c6c684ef0c9619c26eac0e7024a04226e9c06b1b89374601180150699373e08880fa99ef010c67b4dcd84e616ea0f4c05103d119de06b805c815319dc0544d8d878636326e5c48d00b937260708dc787a202da6e2c0e11b870f4c05b4dc1860221d26dfc281016d35b66b680a89acb096c6b24dbd81c236ea36ec7550db936ee0368267016d0e6603783989b730a1c05b4d79815235e4085439d80de0e726dbc2b10d6536d61fb80b68cf719ec05443038c3e0c0a6d9c04d0256042a6d8c6710151359e6b381e88e7f1d5c39f85d89b5b01346d64daf863a0d6a6d6c02f00a9360609580c304aa1aca6b8c04d1ac51ace0268d810e221acc0f3800d000a35c26c0c04d0cca1a2c6c04d6d9ada07b2366c7370d9936ae34386948d7b1c4435e4d7580da35d26d4c0b50805369e224811a9b4b06b412546738ce602a26d1c40d098612a26d0c4c31525367e135830e844301941104d9d8d0e1a7a337c6bd0e2219ba32ac6550ddd101620284f29b371d74382c7570e091d2e3a6874a8cf319e40544d998e021c743b146f38eae1bca6cbc5f3098e18923acc75b0eb2355a6cac3d5016d364e1f084e09b0b033c6c24d91857e046235bc7530d6d1abe3a286ae8cc31d143304d8b80a2362a6c7c04f015235e40874d8d819a02a2360c0df0a06068235cc6b90d8209ea6c5c02d00a919a63aa86688d7f1afc13d4d898eaa1ae26b6cd6d0d5d360e0288d829b0f02fc13d4d8580d200fc04646558152195433d46758cea02a26c1c1a903d1360602a8003021135fe33486c18eaa1b026bec06f1af70f3c05b46c58d8a02a2343c7450d0d35e63438d6d8e8a19d2362c6771a4a0422329c6530d891a0e3a986829ac701540548d630cb91a5e39b86968d5735b43554d778ea61aaa349c7550d2535d60d6823e8c97192c6b9c69b032505ae035816a8d131a2439b86b09ae3042402a8d6f8d0635b63a9865c8cff1d5433f4d1b80de346a6b5c6530d6535a63ae87298eae1ca26b3c6b30152194c33c416d80d605b26b2c1a903cd05b6078816c8d7f02a435f8d638ea619c26b0c0ad0625357e067805c9abb01ac0b64d5b88b60f7468046598df2184432c874e8cb7196c3ac4d59822a0b426abc5eb0c49196e32d87470c21355614782a69aa717ac3084d518362009a6a7c40f090e10c26a6c5f50c49352e14882e785ce0a9a6a4c4f11a8f1bcc3ab87169a8b06540b94d43881e12242184d4185220a9a3a0c7410bb11bd63a686f49a7f03e469ec0f70bcd1a3e32c868e8e071bc4365c75b0e05195e32b86cb056934ee21e86f10df71d6c37d4d3984e208e269bc26f047534d619f83b6880b1d2c3a6871887f70fec05784049a671184698c409084d06be0d781ad05f534be17b82fb00da06b4138823a9a5b115422780fa9a0f0c946834d2b80de0f5c192839c9a5309ec35587530d7d349e1ae860906b5349639b86889a470a441524d218166009a0d8c1af0362179a68fc60907ae0d7268ec3d706b5346e1ec839c9a330f8405b4d178bb6178422d4d158bfa186a689c4c509e9344606b814900b9343e27e8d0d87a6100a685c0dd0515342613685b89a0f01bc1eb83949a0b075c29a4cf580de0c7c67a4d0387a2340618e835c99ff0f442014cfd89fa33ee1e984e099f30f441ae4cf781b6017267ac3af079e0e52679c3d106b533c60ef81cd004d33be0d982388e431d5c3904ced86fa12b2675c54719b133a607c817299cf188c672c74719c71d6c3ac4ce18bda11bc3084cdf81f205a266ec5ef0c21336e2098415004d33660d9826f03f9335e261840d094d33561f383eb141d) (q (ReplayFast.packedGroup 6 0x1bc2c182b50a77039c0758b42856b01bc6d58b6d16ea3c145b840ef855e17940a585df027a116c6d88f0307ba178c07782b50a762da45b1826b061602dc17682911e0d14ee2ef85e5029604f422d83dd028e0abc73b826b04e22bbc607853b018e30342fb8649008e0db460546499c8205bc27e82490c623b3c1d88dda8bef39040b78631008a17942ef81b100d20c3414f86ba8a7704f42ef85e50296116c1ee8e7704d609d45fe814715de3c0c0168271180a094409185f70a76067c074816f17d517de09e81470bbe17940a5845b07ba39dc1358aef005a0abc1388c0504ea2ff412881230e9a0bbc5f580e90a7701940d4805100aa19746bb86491bce360a15acbad168209ac73b40ef855e17940a585df027a116c78183dd028e048c56480b104a209d413886a717522d045d58ad3018a03bc27f819e81df0abc6d88bb707ba177c14685e505fe05bc5d180ef005200bc0188ba7176206c418e8631004e0a7c18640ef80aa197c03281a900a2015432e8d771b0614dc2fb853b056a1b2439f80ef1bca1932353c2af027a17940a585df08b63c0c3538aeb8c620c32574c0f71ab91a9e09e85e50296177c22d8db10d4d2b266d885e306160bb41488f088d4f0a7414f82ef05220bb42ef85e5029604f422d83dd028e048c2f18f090162094413a830915921a9c5768be917f603a45748d8b09c21974251867102b52ba660484fd06e6301a353c5e50bbe116c35d81231e221a9a35dc3dd004e0c945b346a78bbe179422d83dd0bc601145fc86bb0cc22d7c6ed84fd18022bac3538ae896bf15f45af4c019b1630041b98c0297f3089477a81a917f13c462ef85e508b60f742b18f0f96be2d9e27f8dda96bf0f741928d2b072e009c26a8087033d2b265648b6916c22d7c6c581a90cba1adc11285630ace2d9c6958f0d89aa3c2e0bb819e9e1339dc05b8b691e0f2d84037858316ce3c162b3879a9e0717940a585df027a116c15780ad0c620c42780c5630ace34ac5b84d79809e35e277fc0e71b57060c0ac8dab02153bf602480269df73bec148874c9df7190c1754ef98a36182c2f34ef7815e02b431b85b69deb094c0d382249de71134778c0f102413bbe2238eed87ba0d82752c3d71d493bae178827106153ba62b68ee785fe087c17a492b8e161d8c38487270b1215ac2e78620925312141a44613811605e2173c5df05ce18042ff85fb0bba0c3449b892b12220c04321892f0c261854218892908be325a772cce30c413b8e2798ee18e361d8a76fc2e5054d3b760e782a49db70b8c1534ed9882e12e276bc5890c453b562f0852c9da709c41884ea5864a0d721a8cea507590d1e1a3801906a13b461d883fa9d9f03540484ecd808e0ecc765c31f06913b262f185329d8f13142794ec5882210c2761c29105f53b0619b83ac9d7f104421a4ebd83b60aaa75dc29105553ae60458eb782c605da75ac33f08693ace37287169d633a942b74eaf8bc214bc296804906420d22756c40f08613aae11882fa8adf16242b74ea98a2615ea753c38d096d3a9639286e29d471bcc2638ea18e2e13c274fc60d022a122422d4e9d82c612e274dc517004d3a6626284aa8f731d3c308479984e20c3a3bcc7b90f320a441558779039e1e6274bc1cf05553a560c884f69d27145c28a80269d230f8c2784e8f882212da6dcc27f1b713a360eb82a49d1708c42be4e898a2614ba743c23105e93a1637487089d0706b411d4e8180ce01841d54e7b80ce019473d472b8e961caa1d5c3e9075539fe6d187071cfb1d2c30843f987a60fe405b4e7b8a1a15c273cc40b095939de03480d1016d39d6023808e983f060c60f4e4181be390260fc187030a307a6e1c0df1b8539ce019804f017a01cc39c8e718d06199a737c5190af539b601f808e9cd71364734c417096d399e2f381b1004e14540f04e6583120ac40844e0784b606a47034e63882e135425b4e61863a115470d4e5f82ce05ac07c84b68d73069c35c4e5d811605d22e4c5c9080537a62908de89cb714f42a185e69cb314dc1b04e578a46179a72ac329064e179a729c75506913946207842e9c9f1cb438384a68d5706946d686ab03cd393614782a49c970c742268cf29ae71a0c6b94e498a2614b2723c0bb00560152722c0b507f9390e251815c9c8313f40cf4e3d84ba19c435b8e3d001a089271fc26b1b9138f60c281589c770c3c71cc311052e0bea71bc0d900b938d62dc85b71c6714642c04e318b3e02da717c049069138b629b835c8e871d0c08d4e2b832601d4334869c9c531d541a64e1987c23862713c2c9058e179a712c2550a7217042ca4d1984f23462711c5130b013886340866a9c3f1a240f64e1d863a111c70dc3dd06b5386631b8e008eaf1a0434387569c2f14ac2f34e15874e01d2709c2af0615384627781929c1f0f441fe4e0d897a1392705c31d06913826012834a9c0f362c32e86b704493676275843b032636740854d2984aa14e42e08d2903d13816341867c9c071c746b94e0184f216e26ffc42501fd1126224811e9bfb06c40f04dfb87be34026fcc04100b91a9e0d482530072089435d86a7038137de3a9857e9beb09e46eac3df016d1ae612986b9044936ce13c862f061d36c631b82790621360601080f3054e07826b6c279016d359e33080549a3f03541da80908eb70c741a6466f8cde) (ReplayFast.packedGroup 6 0x3e9602281e09f470e641cb84111f430c7c21a4f9f802e006411d80b5072d3e760b184ba9f37058c7ccc4b90bca0bea7cbc0ad015e08ec01283969f2b0f847c9c273016d1f4e03387d319ae1f727c8c1631ef93e3e14b82cc9f1b17941684f8b85220bda7c4c3e10c6e1382781c1a91e053e1e26d8ed89f0b1834305835e955b156c2aa855f15591aee17d82411a5d00ae01586ba896303e42584f838d1204327c0c1431abd3dfe0d2826103cd39b60678e6c9efb104425c4f7b8bce1d547bcc51d004d3dde18e8cf29eeb0c6c1d0837e9ee70bec1894d37836634da35dc0bb0d753dc61ec84b309c136460788d909edf147c1c5857a861300b418445b3835607f22d8c5b1016a16ca7b6c231049111be023808c88c7118c234846f14613dae021805c9ed305bc0474f678816109a32dc65b0c413d960198e2a9ec712cc0b44f6182fa03246bc4f5f855e3baa7aec71b09ed1b4e38d86d2994f0ff432283fe8d531aa40e14c7f9966329c2b38c7e9eb70ebc67a8f599d8a0d223dcc43d0e021ee27abc0bd00e93d5601980fe9ea703fc7a8c6810d29388601980bd1c413d3e2f084349e9b0cfc76aced508693d2e250849f1e93103c21a4f4785621cc27a2c65d00a93d0e288852c9e83133c388868c8cab19541f74f3f8bda184279ec0c504aa1c746bc865d0006015279dc1a90e81360e12d8d82974718345d14f398a2214ba79bc2611b6d3cd65a2817d16813ad62078eb49e6717ac3104f31871a15ea797c08b077d3cb60d28f2296c7060c5b14f2b8c7a138a710c0751c4203fa0f2cdad0cba079438e4f29824a2bc25dccbb9025604c45d74bb99772049c5f74f2783de1a240874af795ee049456f4ee59dca1c523a2c6250e8a1d8a792c16302e52ece095813117653c8e12a87409e4308fc78fc29705ed3c76226814302353c6e0d2826303d13c6666d84329e2f34841ae4f1587be0d72789c5190b053c46057813f03413c3e1d9831f07293c36074815c896312c46ae4f0b894a0572181c18d04ca0c0a784c18301d6043a783c04f031619e2782c32d0bcd3c0e12d81ee9e0303d422881209dff06240874efb870a39aa603cc070b293bd61ed8573065a0e5a765c7270e1139062078e338c1a179a703c43708260d2a6ffc2d91aa9175620b8ea5096d17462628dff0baa17442b58d690c4137fe262892b1b151c8e1c683bc8dd71bac3914de78a5e14b40248eca9bcb144c115857c9b570a541554d8b898a129a6b7c08b0495359e037806d1c65356e0e782ac99fb01bc03483ba981f01bc03584ba8bb3176437c842689bb181426e4c0d80d201b41254c0b83a6091a604c597180f1c3c33c4c0586fa129a601c40b085130061be857097fb01a4036824c97f701bc035841709b612fa5fcc1cf0499195e32b875e97d71d3c66e4be988060eea5dbc4c509512ec6037806b1bb12eb6034806b02e92eae034806b02ed1cb6396875e975335bc0844ba7808e02422e7c5cf0baa10f25d1c115081e356c21741b9837206ec2f34b6f853a2dae2f381bb05f52da6382871709e52d9e03282530cf12d8e0758d7896173b641ce4b0780ce0f2438e4b0184c2063433a4aff89d2134257ec0d30486024257dc5f10c452bd606e80b695e7327c1b48ca88e9b0f7c1b045f784ce09040d68238856b17dc0d0819b0ea618fc3a682eb056a0c44058827504e20bec0af82ab03aa071c0e781d7004e2bd43228af30aae15742af8aaa95e72bcc4824af58c12146c2a54af38aaa154455b47598eb21d1a577c40b09512bb620b8e9c95cb12147564ae38a1a14a256ecac9016e01ac17d4ad987460e845a942b585220ad256acb59025e2d022e9cd9b09510ade06f80d116ad0ace15985d3056d1b6e252837e8cdf151c0fe45f78c86068215ac30b0e9a03be05681a0801f003c1578efb055e003c0d080ad06160a440774159830603ac0ac40ef855e02b418880778c760baa007c5e30bbe17941578147029604f422d83dd1e0636c42fb8ac901de01c4786864915de003c5838ad515fe2c2c019825f0ace01dc15a827504d62bf458081a9017e19bc03a407787ba0e7c1d186db1611003e0918147029604f42f285df08b63c0c1578db10bee03bc0388f0d0bc60f74564864915de01dc21c83dd15920abc6d88ae5001e3bfc56e400f9dfe060c075810b0d0a1b746c48ad915c6097c2b383cb001d2b961ee839f1dfe2b741d18adf0db713f41fe407787ba2b2457a8af915a62bec5768ae5006603a412f856707962d8c57b84fd19fa187436d8077073e0ff236dc66b0cce1a0436d80ff0b32109429b8d0315e52d8e1e5856704be03041d180750cce1adc36b800f8702003c1124b5f8746015432f8669017600ac03a4aef81de02ec01581230d771aec6b3866a8d7702ec0158072856b17940a585df027a116c2fb831109ae3c2a077c2b50d7603ba575c56704492b2e01d8dfe959301b413880b68d77048c21c86a781d636aa324c57d1a550c260628054856b03bc2f2814b0bbe04f422d8f0307ba051c091830904ea39dc15a43098d4e0bb415785f71b620f7409183091e1a192413582b486130a7414f82ed0bee36c41ee85e300d239dc184857d1e1d1a9e1578aea8c932db45b78b4315962dd45b58f011c0d17de07b82ef1aba136c18642b5855e36c42f18439061602dc176829105de))) (q (q (ReplayFast.packedGroup 6 0x425614881d705554236846897ca0e3424c4ca8971133225048388962a127157c4534fc989e23f24255481588fe119440a4fb59f6a1c62848c9791a5624fc4b78993211f0df4834497992f225cc261896492f3131c2628956894f259c4ac893b12f225fc4bd837d094d42362af897aa1171c14452889719da2272844d06b210241fa843c2f705f201b483c508580d601b417c5083881e3ff2840c0ab03422eb283fd079004e41f60af9046a0f7120c235883a89df41ec65f84ef18b941ee27584e918b1316e62d8cbd09da330a83cc29d053e009a83bc19502f2033c0a750758a2e06f2839c17302ee03440d0507187d60df457d4ff59fea0ef25b7c0d5080518a60b183890c522dbc013506f867e41b618f8396a0d70a7428b85e69dd30df42e84afb89863f9c66b450f8a1e163c7748afaa0d30f9466650678a22152a832c37d2055408629690210a69418e17f9052a0c3152c82fc3df06b541761ec84e09f430cac7d044a7881a133449584a6a0b7055c2564ff9881a3fe2829c601052e0bd417b8d3702be414a82cc297060e0bda82bc297060e0bd27cbcf9b20323e5a82ac43d0dfe1c1a4e3c5eb0bde271a7f7c4c51fdd414e16a8f8f05c2046a828c3011b2d26e64dc83011519413e2628f9ea09b13342628a5ea07b17ac4bb896b103213140c8903ca09734dc17a50498a2e14b2823c2fb05ee09c411d504587ca13c2821c2070b99089e1138d2aa083133452b503f8bc60bd281ec4050c2140ee2358a56a073005471c50378a2e07242974fff8c12179a113c22702ce3e4442a4227a012059c80582271ffd40d614b830505e93ffe1c2838900de3ffa2b5caa70ad62a62819c4112063012421a4d698b1e15ac6b48afaa05f0a5c30085e69f673ecc11d502d86220bd217ec29705f9059e0b38d2aa05715ac6b4902a9f67145c7d9502b8b1e17c4310502984760bd2813c5ff0bcd409614682fa9c7305a471c82f8a047131c3104e9b8a6a14bc1a18e9aa0231c042f98409098e10f20b3c1672022215480cc385203140862f18d2ea03f0a5c80ec60b05a1406e25a85e6a033058c7cd84b90bca0bdc5649017810205da80ac60d022a116a6dfc2891b7d1bae1d686eb0a5140460b390111f362152782c32b1e09404e0ff85cc8ad7143c2c7856a9f2f3e5c75b501182ce3e5c75b8854a01f0114047500d850a0922802c2852009059e0b39008a017107c0b284b8a0130c941eb8396a00f179417b500583a60922801c31f1f7d38e60b48e38a00305a417d416780de059c1c483851f3205947ffcdb90492092c04481c5004d3ff630285e69ff70f3c2014fd9815a02bc7ec4ff9899a129a7fbccdb08613fd61ce83cf077d089e1138d2a9fe721c42ae88689fdf131c527422780de10441c4838509723fbc04581611fda089c0134ff18bd639f27f7c41109723fbc4304227835a089c12780b701ba184a7f7c38900de05941168411004e3fb61a084349fd735740bb4fe98042008c11f80b507393f9e3828ea09fcb0bfc3124fe3850a093a7f0c9930abe26527efc5f50602188a7edc3071fb53f760af81769fb7181c31c41bb837606b42974fd9847e00941ce416782ce34aa7ebc3db0b6d290e2f8858d0c4128ee51d8a429917086c12082189477163451d4c47990e311c2768c8a9fab16242c78a96947b16242c78a3c944313142638a209fa716242c7898c9b17102c6c54fd1804e0a7c7e7c41b0bcd1c0e2058e790e06109a52cc4cd14b13f36024834c9f97338c7cf4af395e62c927e4c6cb0e293f163658e7882cf059c0458177070a0e240b0808b1f8a3f241274fc580de3f127e4c2831b753f160d68fc383a2009a520c08b02ed1d662c38a408e571d64308416782ce1caa7dac6ff08793ece0d685328e571cac430486580920efa395c4b90bca0bdc17f822d083e178476c8389043e0dec7d9872b10ca190c436887310de15bc2c487270ec2188c2f585f312c521961c4872b05fe0dec436887310ce3ed443287270ec2365a7dec56f0b123ec639387610c451cae037837b0c7e18ec183886310da009c7dc88671f6221a4438885f0a1a1cac66e4fb3897208b4114841f070a0e240378fb3016d3ee61a183f583ba14ca0b3c16710c208b40b28385071201bc7dc802707ea020c7de4fb38106009c1fb8287077e012412741679f66059a7dfc1d30a65059e0b388609c2f074c29a4167845a05940b38385071201bc7df8e1708053efe1c2806f07ee3ee270bcfbf004d059e7e1816700de0efc25a83891f8a3f2470b4d759aea093a7e4c5db1f8f074c2974e17837208fc1338027049e03dc70b4fc582ce0d327e1c22d02ca0efc1c4806f1f860d0c0134fc3877e0e141c4806f069a01247dd8fb89f8306cc137823e82cf00540b34fbf81c207441274fbd877e01247ddc283049d3ece1c480891f653ee611480b69f6f09cc2db4fb39f6605944304fb590de15bc4394fb380de009c11688609f6311cc22f89629f5f3374493472b8e5615c26cec1811b3901ce06480729ecb02f47b24b0180a22c026f7c0c31bdd2bfe1e28afe974712245d14f5581d23d527d6c03500e917462c485d09e17061c7854e15818238527d5c26b15e93ea601980729eeb0f0c7ba4f5780663d5a7d3c0f11e3919be13b866e9f3f0c046a64739809e1ce2677c26f19dd3e5e7cb8f9f0121) (ReplayFast.packedGroup 6 0x1c9c37a856a8de3073427a86f70522077c40a893b02ae057c37888db119e235414888bf098a0df41f2902b1f92185c23e86f5147d1bc637888f30de2230427a86f7039a1bc414881df1276057c40a833107ca3a8c41d88eb0aae23c2378c1cd09ea1bdc148893b02ae1bc241dc8dd0deb144430485e708324192378c6f51212233227ac83b1daa190451184f50676257c44f883b1daa190451184f50676257c0e6889910763b543208a2309ea0cec4af832f113a19042058471084e1bc436588ab0c52055c5f5495f92be0a4417d815f19e23a6a41dc83b1186073441d88bf1076230441d889710760734148893b02ae233437ac471098a18a438387050dea1c5c7ed8f66907707341cf896d052224ec0ab8a2b144223446a588e7066220ec381837d11ed20ee2308479107528861cf81cd12da28ac148893b02ae352c82c8eaf07ca41bc5108fe706fa289a515c29103be073449d815f102a399c8129064944341bc7e48fe7144228aa837c46508fe20ca832c34919e214c2812c419204940861488815004d2426198902108e21314381837d121141660e688cf1d5f0e7c0e6896d0522077c49d8d4b06620f9423886411d5e0fec812849b1c16331a812c5ff1cce179a0efc1df05553a8e2388d339d4634ca4b6c89f113a2264238896ca0430cc41f284711a923d9a80cc7070dea3d9a7d7c04702ed3e5e2c48fde9da70b7c30d44f59daa13d2750c2fb1da60bda6acc163039a0a5c49d4d458b0e2a6a5f5d0210686288c7d74bb787b20e5a49dc2fb05ee09c45db4921866234ca0b3c1cd0dee059c490493982c63e5c25d492182c640646f38eaf0979246e16e8d588df3087c81246f782ce07346a2893912361bdc4a0895312e2265420590648def059c0e689391236351449d889d112e102c19886f71ece0df437c8beb124125b6205833107ca1bdc7b3837d0de625b4750493b839a226248dcd451276246c4be894920b2259a835c40b06fa11c437bc33107ca1bda832c33107ca0df437bc42707521ba437b5059866219662f786589fb70d9c27846598cb23d9a4a7c3311ecd24e60b381cd1a8a419482c905702ae18f47ed84c11272227c44e840b21161c5c27883eb114d24e649c8947129e425c4a45065839a351414b816720ca227c44e906b0e0e22ac452889706fa362a835c6f51ece0cc444b5065839a24e44aa8947129e25241be84c507ca427c7e44fdb9fb609cc5db503d82e605dc06880909f67102c6764bb79f6608ec3cdc017004a0d22314c40b176d08ce26d8aec82cf059c11986291f0e3b5480c863d144614b419d879a9f5f4064296852f067606bc83f462982ce18f4511823302c63b547d7833b0c521e6e3cd852e9feb11e466546298c0a178428886289f5f058c76a81670c7a288c27a4ed58032021c1a18ff4946711f45194e6780d6129a0b3c233039a191c0b38e67203214bc69785e50bbe3ebc1a1833b1daa0ed40bb50198bc6145c8234faf882e12f476681769dab179c835829f1a420e741dd806920f1399e323816706860cec035815f0f363a6a6a2cd4512fa11c44a94d4588fa11dc4a44ccb908a11c441b462982be41ac78b4167a04207340b1816709c23dc41e983b682cf057c0358167077a021c29685350bc2178c2ed8e66846708cc0b18ccb1a8a18c417b82f90bca0a7c03684bd0c52363604381769a8b08cc665816309c6333c1a18385097a107c059833b004e179484c4ccf87a60e141db4ccba0323e725f4c3d909c5288e034806f015602cc5f44997873a0eea3c9c06b210d185e3c9861692bf06ec83f462ba0f20bd2231c61708e211f441b84631451185e30b84770c55185e511846b146108ce30b8232902b01ac00e90468f37072483f461786860cec5d5903720fd08ce30b81cd04651d9613082b1024e03146c6462b88c2297a119c2330a2a14b2119cff50eca01a404385df0c5608cc17a47659fea1d94034808721451e4e238847d08ca28a230bc4df0c2e191a3c4c11b059508ce7d9823320fd1d962f085e5084214cc0af8d2e8c2f07340b383bd00d2021c27ac52d094f145c28a907e839b3b5419e8345039a3b5419f895f0c820fec19e899707360d14253840f1a86121c2ff906b20fe1e4c3cf879b0f121d943c883eb08fe0df466544a792be18ec76a833f12be19041fd8997068a0cf426f84a7212225e41f584f5102a333c2168bab20fe41ac30b8caa89eb12546a2843102ae101c845871709ea063c0bc8ba7019e41dc0aa82e11de1257e76a8345067a257c0e6c29117560aac0e6907e92bf3b544cb8345067a257c7d7840f0c0a350c84447938f2641fa7d7ced5067e265c4af863d211a426c838499788223e440b184bd07b241ba4afced5068a0cf419f90a512be103c6a19081113e3ebc4cb847d08fe20724cbc997113d3ebe79c8609036241fa4cbc89707ca265c4ca899d12e2263c2629064932f265c27887190e963ebc2ab903c932f22ac262889c92db265c262896c92bf3b5419e833f068a227c850895f02ae351484090789a8b35145d38176a14b3b541a2833d052e42842078d430c1a4222851d06b20fd428676a833f113e257c84fc157213b411c84cc1bb05f5257e84d8979112e0f9484c895712be0df47e4509b88fa11944b14afb86fa0f9457d5099913a3f9e6d184c31fcd425e1be83e51f91)) (q (ReplayFast.packedGroup 6 0x24fe1f2893e96d70cc42388cc695c70c044754a538462022c515c1d3049912b620684ac945301fc1254a278c66179a4dac2310a2616042be83db20060e524b6c46b12c1240646c8479101d23de480847911ed20ce23b8483106524ee23b846b144d246e304854a920328a4236883691ef118441f48f38a9e15644c648f182c612f246ac8d519d923be056831091db07c416848d3863a0d7a460c21b1bf20852457c551157922b61be8a00913709ac18847078c8a059a2b5c55d0ad518d646e82a48ad715ac0b386450ab6242a2e9c5f30bea26d22b5c64302cd10862f984cd081a174c31041df88161034514416783be23b40ef816712da077c0b388a1054e0b5c2b582ab0e0e103c21a8ead08ba18d444d842111de077c0b388f70eaa17a4308874711d2338c457904f12011c1e0ef816711421c1c2b5c42111de077c0b388ad114223a4469856b120122b60b381df11822282383c63511de077c0b382ab1a5e055c3834815860215b2210c42102ce077c4b6442183be059c450889b102a22b421082a711e60aaa383c8e90e0e237a477c8ef03bf15740ef829111e1243e2f0890788264182459c6090bce1ca628d8f788c6b3e4431a84db0822058c31a893b0c1a241a0efc55d03bd1c9666d850f867210d20efc8b3084225f44598421121e2a9c0ef82ab1a5e058c53d81bf153e143440a850f14be41342f9872508ba10dc218832f009214a466d871f035a338c7f282f48e4b22cc21087251db62112392c1df055634bc0b18421116629ec4878aa7153e143c52f840d209a0a9c21f82d7137d10fe2f981071f3e366421f450f855606fc286840f086a0cbc02485290e3e338c392850f15321824394490f8842077c15582a711362054479490d8dde1a8a459c55d11651cae2f5872a8ebf365c7f8875e920f058c75048b3916623c621088a88c6b058c17b84111f2224e431a893a916723c445948f7838e075481048f18aba23c2383c4670e0d23c647b8421055634bc0ab81bf113623c426281c703aa40842098435065e0ce4465890715c60df438f86cb095523ce17188f291ef0aac153889b102a1084171890f11e707540e388dd19b610d421887550c0a127a478c421055634bc0b188f091bb071c0ea80268993132c26488e2916715740efc42103be22a2381c60d1235077e21088f911ba108445687031bfe243c4078475032222cc47884c503bd22fe20c8ef8916737fc46d4703852223744568421117e243c47888b306021c0c475c4c50c52366c6a648ad91d622b4476c16711e922b647988eb02ce234c4508167115a0a4423988af19ba1d2438288bf11d223b446f860505560a4440a81c703aa395483f48ad860e181c45648f391d623be0b3842111fd23b61488da30e07055c38146d78dae199a475c55d0842156c31e890a91cb075415548e3819a170c470c2590d7d237621088d8915b0b5c45648d591aa2b8a46bce85075117662fc85d8916302a435284ce915b0a5c8258f8e8adb17cc20684cd0ba61892210c4210ada227a44dc02120f920360438178900f3f546a28aa4900b3b8c31244d9832211d4279442182ce10842b688a08843156c2108641114d108631d84d90c8210842ad890d11de13146a58d4f101a235c0c8847503bf13cc38b870503bd1b8624785ff0c4d077e0ef90728c4f0ba430d456d85223b7a210c42102ae190426c86271a961b844538d4b0ada2274458889a8dc323dc313c42102ae190426c86e10ada189c47188ef101a368c0c8846916d1189e2b688071162201447081910b12189c3b1871b07d6344a313cf9f0c4e418c45648b18be6368c38587631f3e365c31082ff0b12414c45848078ada201c46e88ed032211a42f985891dca13ca408c4c5098e294a394c15f00d60a447bd843485b70b6c15346e18842055c31d84d911ca23cc40884691b46130c0c88b68884310848398d4b11d5108631d84d920e61084515456d898a1b82210c56d052e18041708421092a186a2b6cd4b12f219042b688a48df317cc2fa89168adb143444e8893114e226c2fa8f9f0b1210343ae87290e7e1be42b64a2ba0e623de6a588f694431254218496d852222824afc4ed192923de31d88aa919b3ec42b6c50d0ad9136631d816311ee257c576841709b2233425e495f82c624e42f29047002e40f247bc16311ee17fc5d88417097a0e2449d8d8d20f124ee5b5904691ef058c31d816711ee1794208841d208e005c1a6893b199e138a49dc1630c7623dc2f2901705ee0bec25d8385159124e60b18e9d12132fa425e48f782c612f474e838509c523ae0b388a091cf3acc1d448db82c641ca210d04705f6008421048d58d961c7a467ce5506c5108601284210371176620485d89183058c38141cd815e138a0b3c1cd02c623040b3864117d623040b381cd0c76058c49c8d591d42179425e83d9119b0e5c00c903c9183073445fc16305221c0a41dcce70c211c1e2f68e7e8e0734bc15541cd839a425431d81668def03d408e46f581be0682378c4191ff913d60eb8530894f10642f341df82ae18a20e6c4f5039a1bdc148909d02be077c40a84a70a5a14bc19d8cf08ad713142f584731cfa1c1c3af86291aae055c17f8f8a839b073437888d10de2239c47b81cd09ea1bdc14886f103be205449d815702be230c1be83311f661c0c38484770c2e) (ReplayFast.packedGroup 6 0x44de6af824ea26b09ac05b5133804e059484351318a26008c118829f1d16388c17d83db02ca0e52897c06d00de388a1fac34507e944b61188f6d22570934069808ea253073c124512787b6380288fd11f12a5449606b8df8a2470fac4b048f391e626042a98984a243039c0c5810aa23f0cdc4a041eb834a07aa88ec3b101aa0f3c1ff511b834a09540f4511983023d9288bc3b51ce944563348074a22703741275111835a4322887ca3708e22a42886c47708fa28b2885c0d302f142ae2d290aaa213182c16a51078a3215f2882c5190b4e15f2881c4471a390cae19584af0739440611682fa9c13005c70447938f26009a517c3e1145d3e761c68f9ca1ff0f841ec8e6ea1fb180c2d3854aa13b105c80b4bf7830605ec0c38bf69e67009400e80170c553a7e2628f329a7700fc84e4659881e3a7a239c4730cb134c669884091a7530162068c04a037406c17d50638a32418a87dc2d71c9943e62cd8e6ea1ef01b413990aaa1eb09840f650f3874a225a878c273047d43be1e8836081d703ac08550ed837208e272fc2f11cbd43ae25181689a7306e469c50e981c20ffa873c0f5024141b61e7906ca1cb0054011834a9c23009401182a10ea922160928b4e8ff722140c887fa98b7032c70844ef89de316a871c0f10235438606b81a0a1bf005402e50dd87ae0c941b150db863e2eda86ccd5f0425435e1c684bc918f213451c84931525231602481e0912f225c46388cb21aa2314320855b1191435617281d71dc5433e2f1852e918f433c2ab88c6a19f434486750d383ee02da3afc4670ebd43460eb8f38a19f157446248f98bc212e425e832d176d1cb6396862491b30f641ca48038bca177c22d447b88f62024239880291a3236447c8475101d11ee240847b11a11c36267815d0d261c3216dc28f05b543361c984b6a197336410a50c980922ed2863c4db1cd1431611a822902cd35ee03580df1af5430e18d803d0c9d4306036826f016d42fe074817b02b937be27581811bdd3d8e0788f62a17b036c27c8e7ea17715dc7db50b98a2615f285bc59d0af9365e28c8e8a8caf17cc32b8d96a00f058c803442985ba0b2a076c0ed01ce10a285ac409087942ce2f185db05a13d3e7a78532a1633a2c118903e80e700cc03950ad824a42b2857c08b07793eb605f8fac9f5302f47d441e580a207923abc1290ead1b1602786c4a15b05f45fa46638d62198c02a800503d12d8e0318b629aa301046a850ab81be3652854c493086128be1368af4927724ec26a847708fa28ba853cbd3164a049c60c4d4d898a3532852c0ad015e16da0ddc1bb0b3f075c76a41bb8376167c04581d31fc5167e322859ea14701a403783bca14301ac03784bca0f7045c1684e3b80d601bc6ed8c0e822304441684d57850216942e6459f8b3e22523c9cea31dc9167e0b381bb0a2614b41a1833b0f2640dc19d8343203241e4013815f05f605dc04083b31592167c754479380d601b40588e3b0f2506ee81b907b03a60a1480285350a5e093c03685e30bb61454289804700fe19147298fc91aae06ea84fc60b03f2418284ec0cf0121426e29a852f0a2a0d2284cc20505a9425e2f185db059d41ee83d8894a1231a4c32f45458a8a179a846c2d302f141fe83f8f38a11706840bc508999ce05e283fc1d91c1541f673580b6a0f719140b385130a5a14bc0ec81c920f60cf45d58fc9a0f23f2283dc64502ce144c29781d920e3382c2964fc999b63f240134db58a2e072c29743f187e236d2826c29b1ab9366e8268d9b14f54066013815f210d00ae0158b1c894f18342534d8ba032362a794c4d51db12ee65dc8b0d1e522b6a837c33d20cb104c21a50638b3615f27e7c6091f9d4166677902aa0a73cf40d0504f80d601b417d4ca39926328430f8ca2a0973abc2e64bb580de2ed2719cea31c65411e6ec84bb07a6138a815c91b1a39294e0b08a529c67105c719502584ce09b42be4e15809214b201bc0371c2929ae0788118915b29544568a6a977f1b2c74c4bb5863e009a57cc0b504712b8657c8bbf15c204ac5da4bf581ce042a57ccb1315f204c45fa4b13824a049c589502184e208fa80bc32b0729400e08d82d09feb09e42dd4ff187ba0d72623c3931d51257e623831512bd3f9667c8f150b9932c664b8caf0c3e32c27eac41f02c23f547edcbb709793f5625b84b9072e05846904fc99fee057c07d8173027e41ca7d9ceb3054d3ec63058ea30bcd3e6618e8eb29f2311f483d4f8b85a23de607a85e69e7b02b41874ee58c1a3f3a771c52f0bc60a9276fc5810b4208e276ac52f0bc60aaa759c293052a009a751c2991d45347e0238d1e9d5f02b405785ba9d470a6c0134e7f87a60ff241dc5eb107539f61f08dda8cb717ac32d4e6780a23cf26ccc1911bfd06ee0dd8d990b9937fe1f284f69b37131c52a4ccb9fea332c23f8a309b33391411f4d8d82c212f26accdab05560a4c01349ed93e2163c4f64d5784e606ec11f4d138c1a106c14d85e69467344c23b8a329a97022c1dd4d45822a0b2a4d0c3011341344e5268471154d33c664b8c89062a314a676c3011351333e3008cce8ba717ac2e94ce7815e0682667c29b059906560ca80b692270c044894beb8a263f1a5b5c3e516d52ec603f817894a7107c25c49b58a2608c42be89b502c63e6417c82790c6e38ea4daca531369)))) (q (q (ReplayFast.packedGroup 6 0x6402e40c7818e032c7844fd99b96100a7bfc2b11efd3de60dc823e9e4f14642bb854a9e473a945aa4f1b81920314784cb4500522b1a712cd0316a5387e2c98b509beb0f341e58d3d96b6440c5aa4d11980e2d32686c31516a1301e1028b4e8cef19dc6b84a4586de2d4a35acdaf16a514ee0cd80b71592094413a826b16962d245a681a90a7607a406286b50d9e38942b3904f16a90d8e1ef83628cef00bc258464987860c6c1c04029805215861048b4e8053035c5a485610cee2d640a48df10c9234446fc8b4b003200a45a391430352291233bc67706d62d4a522cf150a6e360c3568651038515862b08677a2a2010c33b456196a61584389c36b16b115865ae8a4516a62d2429c8149180e2d1c8a18f1b06ce1ad45ab87130a0615843078f4a980f05248924a458b82453a39ace1f021919261ef80d700da3e4a29dc19b0a7237d45ae41ef96ba170c1e380cd0a6e094405a84390e6a2d040278189001a2d24137854116962d9c38785950b2e159c30f8b5516b61924223853a801b062402782b1146619d46c786af001a07ba519c00900163c9a39ac3570e6924ee03281a91e4514ee1ab821f0b222d7421c853700ca0944056845509aa12cc5a08b43009e060c49d8b4d0a7639fc5db8b570ac6170c0668c068a7714dc2598b4312762d340c1853b1d8a128c5ac806504a202b41cf8a3316ae343432088350246042c342869302b924ee128826904d62d245a881a9056224ea519c183009e170c066865508fe2d8a49dc1ef0d123c222c8cb5d015a0f1c1e683cb16ae2d6c5aa844716b2441c2238d2b1d5a135426d8d0d0c8228cc2c8893b153e11c45224ad986e62b1a355c0f31ef119ee091812b0c9704645a0422184a608822fbc6370aee3832229c2f107ba2b2405c827108a62d3406c85f7158e2d1c095864b1692384c355464b850633ba258cb4f04022d1a229c2f109620f74564864b16aa34742598fd908a635742bc8d3c8c970bc41ee8ac9017209c40278067078619ec348864b16b238742238b5315b20d6c18d8381004a158c11f464b809e192a8b2c5191f61192e096864a838310e406d83d1038214e48b241c18d5a1ac43288d25021a042c1588003169e2d441078ac9168e07045a551659e36458e7b98b46a2c300340f4515981b202da71fce3f22ba45648afc13d169d28be04c83c3078a0f1c5aa8b5b16ba01bc86e8a2f1b862d328aec145169d38fe0a18e3e9b7b095412d8b4d1b7a2d2a71fc13b22ba38fc5ab515d822a0f0c68e8b54a2b7026415b80dd07860f141e38b4d16aa2d6c5ae8dc321b945665638b591c7e0dcc5ab4e3f822a38fc0aa82c3057639546795157864a33ca77ec7551df9455600681e6a2a7095c5a85151828e2d3a8a7cb4d04222d3a8a6c2c1169d0cae1ec832a8b270af45a7424185da1874057827104821aec14585630b5a16f42c98b5c9e77019479d4f4596963bac5a141ed83da1cf46bb80011e8941b61d7906ca297036c8a4c19b1a31451e2598d2aa283170489d800b1a5144ee12a80510d7d413e1eb8ac9169606a46944f73841e2d3a6e1c3dd03363dcc6e180b716ae035c7ffc375158d3dce2a38b4904aa14dc13985a51696360c35786c31a1e2d5c2e2827a9b6f2d0456a8db69dc708045a744d79dc62d146f6813d01e2047c5a18187030a2d6c5a882b511de135c839819c9dc705ec0c08b4316b63a3622a8ef08e6b09941e3835b06ba10e422a844d0a6e2d6c5ac861f031a165c57f86a50e6938fe0a08b4e9997066c2df85c116ae38fc5a641c1834e070241acccb08ee120c23e883499db0a1489449a5860226924d3c301134d112e22584430bcd16ce2d9821c974b33b44fa48d199ba271209bc12f026a04dc5d2447b88f6234222cc4590bcd2f7e2a3874c97bb2b645ee43a7874e2f7c1d28b56874f0e9c1d08b549c7701241a747bf8f7e09324ddc9b7098626ea4d1c5e30aea3dca3f5c5e705da16023bec30113451dd62708dd9016d1dbe6f383468337066c31e877c83371dd40cd876f0f6f075c1718ee28edf1dd43be81bb0ede21523cbc40f1ffd1dd63ba855d0f2e3b0c3db477d8efa1faa515c1f904351df671d8a2b0ef938ee2af877498170a3c7464bad9f8e21523f5c7750aba157c3f5476f850a302a0cdc19b175a1dba5fcc2d71aa91dc6034806d17f11dbe3b487750aae15743b790d10ee11efe009801d1c75066e0558bab03351dd63ba87be9c770a140f04dd9816638ea3c0c0b100da01ac89f87808eeb004c00f801d00363c5c5d580b3003e0d6c2fe8775091e189a3bac0b3003e0d6c6a780b3003e0d6c827913b0c82004c055805d016601bc034801f00d6100c3b490d505ca0d3431d821d0772073c6b38dd90ee944ee00980ab00ba1da405880ab05ca190489d81cf0515413e32187bf81621efc8a0904f061d45068a091470f7f42143df514781620c2c827cec30f453c4e037806d1e253ba610282469da73b0c3df4e359c6a15fa5e6c1271799225e0bb819f02991e0618882f88ef718047694777816218ec827830e8eeb1dec3be87810eee1dd47748896945701a40368a2a981701a40368c0aa28b02ac009805ca2872d1c2938b52a2831efc036806b060e0bf289fc297209d44f6037806d0b0144ee05880ab00d201b410e824d05153b0e036806b1d8544e601280230541) (q (ReplayFast.packedGroup 6 0xd6c20d843904ba2d0405180e503160f146c7806314662d0c5a480f7014d116612e8b4101ca008c22c826904d6099c5a48b5116960d6c1ae84390a6e3bfc3448f0288b3006c6e491591ffe2d5a22bcc0716910b2606e8b4502561aca144c3dd07ae2d6c2528b5484bb028c072802301e203cc07a8b4300c60974164828916ba09b413b8b4d16923c6c02884570aee2d6c22c85ba88af0a2457f8b5c851309741448b4d04ce09a45a58b4908ae1ab426b85371b05135e12e80b51bc1115e0788b4304ba0a245a68267169609a45a481a9059202d405180e500463624349822502ba158c2b384a3073a2d52144c2891692097405a802303ee0d72144c2c904ba02d40788b4300c6008c1448b5b079a115c5638e2d1e363cb48b1445784ba02d422b874309a71134267c37716b1115e011811306b50a2612e80b500460a22164c25d016a02b40788b43003602940c3817b030a2d6c5a28b511a3200a45ae853b158d09760788b430046133c12e818716b60a2622a835a84bb006c26780b705122d1415b82c916ba2bd45a685c3078e02e412e8b4901e22d0c031913a85130b245ae828901e22d0c0bd84cf004638b412e8b4900a203c45a180630146006c26780b7017219e438780a90d2e134c5aa82c916ba115c5a880e500460574251839d0ac6332c2ca44d3899e008c1ad84d70c3a0b245ae83cb0036133c05b80b904ba2d2402880f11686018c07980a3087234b45ad8187094a02a435284d289af0b245ae83cb0036133c05b80b904ba2d2402880f11686018c07980a301ca135c696859916b5135e1648b5d07960dec00d84cf016e02e412e8b4901e22d0c07a80a301ca17dc7068b5a8593115c5a880f101ea03cc01184d70c660b242f389a3022e15ca164c4d708ae2d44164831095ff03cc07a8e5a8c67135c267845716a203d40798e5b1fe917de02880630b33061c2cc44d78036133c05b80b908ae2d4412e8b4900a203c45a1806301ea03cc05180e5004618cc31b85e716b6061c26b85bb96aa0f242ccc0a90d2e3c2a2b9c51906c5135e2b98598899f135c06384ce89af115c5a885bb169e0afc26b45bb87ae03c45a1806301460f0412e8b4900a202a434b80e516aa3c2c1ee8b5a8b3312e41ce445986c62c2c22c457788aa0d8a22bc02301e603d422b8e5b1e29115e00d84570a7f02e406380b7099f0f445ab445796ba03c45a1818504ba2d2402880630146115c26780a90d4a14fc21c80f1168606140118455089a2d6c5ac861f15fe33e45ab453f80460d7a267c0f301e20f341e58b5b16aa34b486e445796ba09745a4805101e2008c29b84cf0c12180c22b853f0a8b0f1c6798b568a7f158c29b8b5d1686061403180a30cf202a438786970b32187c5ad90ff030a039472184e488af03c45a1818505fe09745a480f30146008422b44cf8a6e2d740788b43030a0bfc12e8b4901ea03cc05180210bce146422bc26316963cec144c0f301e2008c1e683c716b62d5c6968cf284c70bdc11f425da29a03d4079802103fa029e2a085490bcd028e05380a304ba2d54144826316b90a2601180210cde151c2b9829b08ad098e13180a284bb028c1448e1f0536029c051802304ca09745ae8b4b0a8e15d422bcee506c50bf600d80db1b8d0a261bd80a70146094401081fd0cde39ba053c0a3014e2d74131c2591a21096e5ad8f0b16a9029e1ef80a304a2006c01080b7014e08fc5a58253169a151c14485b4814f006c12880b70146008c00a802120f2029c12d81fd0b6a16ec144830722a62d3212dc53f0a89029e0518251004203e42a381fd0b760c1c79082fc8147025c12880e50046005400d80211692098c130825504b62d745a88b4d1696434c7d580b722b22d14563914320f20bc45a180a304761aec6dc8b471dee16d45ad8e5b01ea107c5a0839d02562d546d690911e15028e5a4825b169609845a8914305e2008c00d801520f2434c1318b5d004215d40518b5b014e106c7e8845701f5029e31b85f7083e1392051cb4904b62d2c1318b5d0aee2d541308b5122860bc45a18255169a006c8698fab168a36f45ab80a70146039401184ed094a3c2c34c8711099e10e482f5143969209441308b5104b62d2c1318b5d0046008411f857506161e6414d8ee50b4e0d8a869cb4904c60f7c5ae4dbd84c62d741ea8dbc96170f6c2b98b0aa17b063426b82bf16a13e0e1e383cb16ae2d540378dc89b2b2d145a68b4f057a3432389c029168a0f7c227853706ba114e18e9142889f0954064817d034a07a43588d6b0d4a113c5ad83c51e0e13b479d806716962d542bb8d1d1a5610e425184ce889f38748a1410d84da365202bc057063a2d4c086836716ad043602b831d16a60c9438983bd2179015e1ee8ff106b6111c5ac80571692066c1b88b5701b6434a02bc057021a2d5c1ee8029168a066c227825104aa45645a6444f9fe214dc1ee835b087211545a0817d03822d440638f3b16c62d2c2298b4280af04345ab8029168a0f741ad8455168205f422784391fe214dc05383c707862d745aa8e5b00de07045a88d190c6e09e439a82af0626015c83c41c185623e0c87a410d80522d141ee835b08aa2d040be84391fe214dc06d81c116ba452c5a8819b056202dc08682730d162d2c6b58f02838300a45a28b4102fa07028a1c36716a5413e1ba8b569e13) (ReplayFast.packedGroup 6 0x7041fc8ac91696159c1378b490352025412a8d830d5a362411241c1801a2d5403383d1014602541378b4904aa3c6c0e08f3b08b2135a0e0c09504de2d2412a8f1b001a2d540338029158e013405185371a0643bc0e08b5316b200c42268d630b322d0222cc0a3012a09bc5a4825500522b1c78d804d00ae1d0439e8005055e0ac46b1845916810fe65a883d1031206340bf8b4116b62d1422a8d0f09fa3caa006cea50a6e09bc04a83f916a2028c5a4825500522b1c78d8d1d087200342698b4087f30c941e880a300522b1c04a826f16923c6c5648b4b19e63a9429b83f912762d4c1b68b59089a440c5a0818b16b5028e0518b570a7e15145ae83cb1e45028e29c8b5b012a09bc5a482551e3600a456384e5014609745a883c707862d745aa806f1a31151629f8b5d07962d546be83c1012a09bc5a482551e3600a456384e5014609745a88ac90b22347229fc53916b602541378b4904aa3c6c0148ac709ca028c12e914916a114e604a826f1692095478d8029158e1394051825d16a20f141e683c916ae2d745aa82791af9028e2728b41078202540148ac71bea2d7429c8b5b078a0f245ab8b551afa3a9405185a51bbe2d1229ccdf516ba13945a080951e3600a470e844716a614e45ab814f1b861d3229cc02906d22b1a272c029158e015c27284d3023513960148ac700ae38fc2698120820b0abc02b8123020a192a137c26f08af115c5ab426f89ca09bc5a5827716ba025478d8029158e17047718b470d72158c2b38b5520da29121fcc3f920c641b2272c45716ae0f44267c19b016d113e2278b4e88af00a47ff444fa17a062c5a04095812a2d321fcc3af07fd0c0e33d8b44812b115c04a819b0a720c0c5ae409587f22d740cd8029180e2d242278dbb016e2d2c04a826b00ca360c5a886af00522b1c1b7837716a62d6470e8df516022d6a22cc1230231113e0cd8029158e02d46e4904e87f3066c181c26d1ba90ad612c86748053453c7b9802916ba2d1c2a28f1b034a34a2014c19b056a2d5c06d83d1016e00a45a282791a190ad62a28057056a2d0478e82fd86e22d6215ac029168a05f478d837116b20ad45a79141041e2d743898b46856b0f0c1e28d3c85133bbc29d425d968206246db41c186da3892063c5130a6502565638f1b169a09a45a4826d16ba14e41338b4b1b061ac4366826b16a2030c5a2809522be015c08d811908aa0abc1818b5a812b030c5a280c716ae2d0404a81230d822b5204acf1b169a09a45a4826b16a209b45ae8539018e2d5c04a81c108720dbc7bb8b5284b70604583410d81c204320a7c19b029e09b46e2414f968a2d346868b45158e096c5a483c10146040c31b825d09c63e242a384471c022d640a78ec50c8220d212ec3f90a8e386212dc7311e8e0abc04c40a384ee09e45a48f4716a102666d88b5080af09745a0804f0146116415a853700ae02645a4854716ba09045a1806303060bf433c870f04b62d446038b4d0b820c042cb425b84ba2d040278057056a02645a482411686060c051806305fa19e438786730d26151c5ae81f70a92150429b8459055e0394011801500360084665830b20f23f44053841f02ba165c2ca82890ac634ac30e84e504b50bf615a8099169207dc00d853e848303dc07c80a681330264563825d1682008c120818b16b60f741ad8447099d0906011801b002a09745a0845905622d4405182b50a6e015c17e82af089e2d3418590791b922d5c0638311009e3cec5a58eeb168603ec031841b0e8219e40d2870f168e09041ad444f856a113c29e854307be028c02b853704ba2d0422c82b116a20bf41578023002a006c010830b1fa20d6a227cf1b00ae45045ae42fd84d609c45a68b4b1e363cea04cc45904ba2d042b08545056a015c12e8b4100522d140be809905fa2d5c0638537169e08441078b4d168e3cb48a0806316ba2d0c2a1853d1a7d026629b826b03ee09c45a68b4916963c6c49d405781322b1c22c825d1682113c02b856196a20ac42a2c5611691015e04c8ac707820ad4011801b00ae02dc56482790b2215145ae405781b6015c5ab83c516b5113e04c8ac700522d1415a853704ba2d0400a8123025a221402e8b590422082410780db1bea2d345a48b4716ae113c5ae409987820ad422c82af04ba2d0401180150036008404c8ad5025637d45a28b5d0cde150c29e8b4905622d4413c80b706163f448ad4099813202941e082b50a6e09745a080a301ca008c1ad8439021634943318b490a8e2d746fa84ce89af2d445648b4a856b008c1ae8459055e09745a080a301ca008c00a8021016a02bc1e083dd07ae0f440fe8b5b16aa2d5c5a4818b00ce031c1588b51169e135c6bc812306be017415a8ac702562d1226bc02308720d7a22cc45907ba2d6c12e8b410782062c1e88b57018e039405183d716aa019c3628123015e005402e8ffe88b309745a080a3004600541ad835d087214dc26b8b5708b22b1c01482fd01b62d1402e817d03ee048c39a8b4888b311645a684d716ae008c1ad841b08720d7412e8b4101ca133c2238b5b0316043c69285770b33048c09586c1168915de78d853704ba2d0405186631692029c2a380f716ba2d0c1e68b6289af008c1ad825d1682135c5ad844716b22b640148057025a2d122b9cb5b088e14ee1b98b5889af031c011835d0a6e))) (q (q (ReplayFast.packedGroup 6 0x165e2d38e6e8b2716042bd82730b71164623588328aef140c169457381ba06822b0d1391ca9152626d84171d4d1516027804d027114fe02b854a8a7737a42c04539866a0ccc4fb452582fa064a27ec13318b513960998aca89af39541ad44d3804200943cd8e9b069913460238e2889630f2436d44ab808a05da22cc231226226d480044579b9a3fd417a44539caa0d7a227caa7092a211a1fcceb30bcd0f2e2628b6909510cb61f583e5140d0c0e891895885fb160412683db1e1d0b666cd8aa685872ab4161855d0aae2aaa161caad05862ada164c3e511ce37fa161c525155a22ba11ec025047208f41398f6e858308c412642bb865a0e6a15bc1d11fc50ad62cd8d96855316847184153851e0b6415440418082054a144c1cf21f509be1e783b10731097603783d9016d089660b8bd1024e2c8a110c4c514b907be2618a7083db29442638a7683cf29e44088a8a83cb008c1ca41ab852e4132097d0a7025e2ebc09a8af0825f04bc0948ada835317742f282ce829f0df449584aa82570df446b8c048213111c1ee84e2820b18f40dd40a5872615ea04cc2310b0102561c68580811b1c940134077876e0ef406a808c80af178c2ed82cc8063074c79c402f81920ad2014c81f060220aa006c2b10e721a2487a4007878a03041d184a502ba1a6434b86910cda0dfc0038074800b011c5da40038b6216e41ed8580800300045a48c0700062d32000c0011b7a115a001c00104ae2d441298b4b04b22d7412a8b490b2633aa000c095001a02e40148ac70002015c00182b7145e0f141e3803116b62d745a4844704ba0262001c001005201dc00680e3000a2d545a2809516822b1c0178b49000619743418d771a3a3a9421c853722c21cda002c095168200a41e583c90009000e5a2802f169202545a08029158e04ac03b800d01c6015c05c80550356000c5a98d031eee14dc21c86631a4a1cda017c4b1012a2d040148ac7025601dc5a6800d017236b432e86b7014a00bc5a540a58cca194c03b8b4d00ae003405c8ceb16ba170413d407780ae000405280951682003405c80ad00522b1c07080dd1f062d5c5a28b5d078a00c40958b5b169236c479b8b5080af000405280951682003405c8029158e0abc02b8b49059200041578057169201dc1e28b5b07c6029404a8b41001a02e40148ac701c628bc359844715a901de04a8b41001a00a45638b57056e03845a287311699015e006803116ae0adc0708d94806300a456383c5078e2d6c5ae8547051100165ae814f16b500060028b4903520034056800102462d3c15e820111de0c2c75d8076800307bc000402f834e0882000c1a9000a2d24000800d017200a433b8ac6800302545a0800d017202b40148ac700ca018c04d800100122d2c5a1805505e219743418e13021100160148ac7000a2d1c0d2800d017206a4017865d1aee079c15780570d6e00c45a68221169607a404a8b4103da3bac0f281831685015e0028b47034a00bc32e8d7703ce06a400680b900522b1c0268105044a1c72017c005168e00a4563802f012a2d0400680b900aa04ac5a28375056d001604a8b41001a00a45638057000a04ac5a282b706d22d4c1378d6b057601940338b4b22222d5215dc029158e003404a8b4102562d1415b836916a62b5405c8f071c3a2d6a137c00d012a2d040148ac7000a04ac5a282b706d22d4c024826f01ba2d3405c81e903ce14dc082914108a63c545ae426f80522b1c1b48b53001a02ac02b81a303810896032806300162d2c5a18f5f03cd00160d481ed000a07be0068095168205f45a282b703162d6c0148ac706d22d4c1b98e1d16b100160188b4d012a2d0400680b9015e00a4563804d0cea358c73386af000a10e472c81e883db02545a0800d017200a4563806500c6026c5a58b431ebe1aca018c1a9012a2d0400680b900522b1c06e8b4502fa1acc157803100ca018c7a24031812a2d0400680dd168a05f405c80af00522b1c0268d63000600c46bc8b53087236ba0e0c31d004d06ae0148ac70062003405c8029158e015c1b48055056e0c0a0d4cb5100522b1c1ba800d16ae0adc0708b45062a2d320aac1ab1df9028e27684d0812b025401484d3158d025602b811b22ba015c090811b1c7e048c157800d017202bc0148ac705fa2d5c15b80e1168a05545a682c1057e0b0c15d8b4916a2233c12a817f0a6e07b2006c095001a0f742278b5a801b028c0068b5700522b1c1b486b4814702540068b5700522b1c0518b41031615ca051c00d16ae00a4563844d0a7502560068b5700522b1c04a836916a5025618e81a9169601b40068b57012a028c1ae8ac9016e0d6c5a8827303dd028e04a826f1692095478d8029158e013405183d716aa019c0068b5707be2d742e186be835300345ab80a3012a09bc5a4825500522b1c78d804d03523cec5b385370d7a0da45a9831d1d4a3c545aa8aeb16b90036051809504de2d2412a8029158e3c6c1e8800d033602dc1398b4b03823cec29b836f1c49070600683d1033602dc13c83f8801b0f440148ac7012a09bc5a48f1b03820fe45648b4b044a14dc6818b530062003436f86610d5e01540828d64801b0f44112853706ba0c64877800d16aa2d740e083f915922d2c2b380a307020e7c707845916b606042838b4488b3115427e8f34844b00345aa8b5d07a2) (ReplayFast.packedGroup 6 0x345a3dcc41708b51e6e6a08d5506191d5e66885c1191d172618690791d41015601680c302620152070c0e10805170e2e485c28e9708c485c47418bca104c20a88dd05551cfe2ef85e30a9511be1dd846f076d1cf614d8dce8e6f17c426286248dfb3eb46bf8d868dcf0f54201463987b60e522fcc12d15a517be13c830e8b9f08ac2bf45698bc617842b3c11701f509d60d482750ce515960e28fc2889f1bcc601443d860224421fac0fb0e510ea61d48c4b0b8231821d4c5c50b7e3132185c3c709ed0b264d289ea8573177c2f28f78836b178c2ef85e503723f04878854a825712241af812b0bc6177c0da90608257122468e905f0bc615ec09541ab8bde17ac4db412b825606ac24484950926048c68e835b07ba02d4059905f19e60a342f28423057234d47f690791d463acc11f830b0cca258c22e832d0592278a196c5d30bf22722185c45d0616271c308874719c61bec196840d087a130c2668aa0865b296c53684c513421892185c45d06160cb42ae8a65098a2694395432d8aba295a185c45d0bda10341648f3f0e921d1c39f86fb0a1a173c26688c685931034261843d0dfa1c1439f8cd70aca15a464242b99a3a0d6c1ee8e8f01660d7c82f8cf308ba0b2415c83f5065a3a3c22e85e50616280c21a83e506fa0cbc66683a90aba1b9c532874b068a337475189ba8617113c2af89ff061615744fe444f898a423a1fac35f20be33cc196855f14d215741858a60865b17b420684c30f710ae6196840d09860ae450d8ac3208a17cc7da432d915a29cc5008d9b20d10ae626182b915f6287a15cc40d0be60ae421e87010ec63e7c4d7829713990b2668e835b07ba3a3c22e82c9153e297c16c844f141e17cc15c42c988ba0b245508a5b099a17ac20687b885930d6c059835f20be33cc16489590522275a164c45d051a17b420682c91422133421e86fd0e7e14342af8a0b06162832164c5ed08ba179421182b9099a10d44bf855d1d660d1446342b9881a4154602412b835612241ad8d1d07ba3a3c1af905f092a124c2ef85e50c7a18e415c8fed1cde10d41978345008e04ac1648a910ab62a8a164c55d058b157c547412b88ba04ac16285ed081a130c21e855f0dfe1c64822855d14250b162ae855f14c504ae09588ad14020b240c7817910fd04ae162812b1582156c55942c5943a156c50a412b89860f9409541ab89120d6c1ee905f0bbe1794162863905723fb40d5430b8bc6177c39e42c589120d6c68e83dd1d1e0d7c82f8cf3092a124c1628a7b1d1e0c2c2af8a788617178c2ef855d0a961d5c2e642c58912125468e8cf320be0d7c1ad83dd1d1e0c2c3cd85e30bbe0cb41628cd306ea2cfc821854a858b122468e835b07ba3a3c22e849519e6417c059830b06be1e6c19690f907ea02d42f282c51a6a3fb483c855d13b50b162448e8f21f211742f185df0bca108c0918741047e159c574881f0e6e3a8c43688330d2e0b14423486d808e10d239bce8f08ba122439b4847830a05ec60f813f18b9159e5f28bc90ace2f82419cb99173e159c5c1481f985a30f462085678ace0f945024741852e1cde6a987470e9e338c38d904513f641444d643f59d1e02d42f28a8714aa17cc39b83f51fda28241f28745199a159c641823f052e26e21fac0b307e91cde05985e519a60f945048fed07eb41e44ee432d9a3a0d6c1ee8e8f20be33cc39b832d150e2a241f5858919a50cb668e835b07ba3a3c05a80b320be33cc1968d350e810cb674785e3065a3334669881f0ace1624641823f047641e41fa855d14f9207e2af8a848f372a343cd855f15151e6e2f185df0aba29fc39ecf392026152a185c48906b634741ee8e8f06be417c67984950926178c2ef830b0c720c4c2ae855f0a96079c2e687570f361cf453f479b8e7a3fba3abca750e7b07fc79c47378bc615ea189cd9b15190c2e2448d1d19e6417c1ad80b3016a0f7439e8e8f092a124c2f281ab061610d41a28736861702d405990791d460c4a162c2c520c106ae2448d1d06b60f7474780af016a179431e843505720d140d542b9816a02cc83c8ea3061506ae24a84930696010c023875703560ae416388968eaf0c2c177817711021d062ae855f14f91cf674784950912124c2ef85e51a6a3fb483c8ea30e6e0c2c31c47378e6e1cf452a855d149d1cf62638a7f0aba2a3239bca750aba0b62230c46120211cd62f990228d7b008435e4649874219222ddc0e10b751cc61718d5a8e4b146487e471382764382387c3db21751b7e06a91168db7063c4af46cd81ce1d5a35fc29b1f150f1e1e388e28d7b00547ea46b9802a3602094c129162516462c888f68d6b0c7483246b387a215da358cf4117e91a9668e8f7707751a662bd858107be3e4a2d9c5b304351a5e7868f511ea91a460688f6881d7060c07546898046046233dc6870d5e45547324679808e0c7c1d9834a8cef04b46ce46738bba3e320c6c18d0c3e3022336c5db0bc6114a332c66d130619942ae89948cdb21b43368105132519b62de8fe10ccb199432089928ccb22942ad89830c82264c01885551315198e2638744880b101479f4661835a43c2329c5f50c9713143a24637832e05ca2dac1f503f216d2319c477129d17de83f8f428b93172455e858f158117262c4858d1575170e55f8ac50b0e2b0a2ddc3d50b91166683e8391016d)) (q (ReplayFast.packedGroup 6 0x40e29f810303f20b3450384670b0a168c2f5883b140a0bfc14b910908a2396a233c53f020616944ad82cd06b2282439a8191140e066c31e84671b7e354c2e6874f07c63d72504c55d102d281e29f8103059a256c50342cd8b4a18f41664a0788fa1cd22d2c1f9022a0b743818d45203e1cfc2d185a5061d28162ae8930859b07e430582cc820714fc31e86450205256e322853e82a7157441e410383f2182c0a9846702060b3614782d70599040e7c886fb02061cd2233cbf90bd5054e0fc82dd02a617ac37d84670e6b15744ba46fb8aba256a2f5c55d1311040e6a987470df6338c2f5875f0e6a131c17f85850e7e040a220c55d1471040e884810308811ae620886b8940711f42ae903a8c6b26244ba895b1aa611843a742cd8c6a0b3479e8d9f1181054e16e81f90c1604440cd815294030a1442a49ff8ab221ba0a9c28f02a61ca44ff453f8aba2802135c60b04d609b429f411185360442500c55f17f22612442c1611109119e305875f08ce161417f853e8d7340cc6fe46359a460a2414b819b0c1607e416886b91caa18d24ffce55213d196e35f900282a707540a94467898e119c32d48b3883222ca4fec085069527ee0e7886c93ef058c1488ea089ab13543dc46579db2105c32b8e688e832eac3a0473b975627da32bc4a114d61cec1ab8ea4820f041c32b49f78e8210c22d4c5a90b5602da4f9c5a907ae39ba4f5c40f1165276e13e8283016d275e708834a9393086471b8214938f086410a80431c6d26ee8719072936f29ac83946f18a3e1bc24d7c29105c63b72202c4c3080926b670785cc934b022c3098f2f215e35ec0bb49a386f643e24d0c08b215e05dc1bd905a932b1a5434080fc9327022c126498b8c86126a4c1cd070b2d14ee06a83fe80fb435c0b28ea7071a0bc429d857f1a320fdc03e83ba92f308c481f809892cf401c478495f8bca23c24acc95905e2435a4acc38d012a15fc28c8e18929f3a9c7ce85e1071a025472f84ba92771da48668026925737a42f3491183ae3a2247bc5a71b2d239e08187b891c701fc45648e19f363a741168768919f22b4118810d0afd1aae355811a825704ac155487f961a2c9c2768b2290fb073c75d486d8116093a369c6d3062d18de21a85e5054d16862be81668b3b08c475582f90bc60a5c3a98e8a857315ec2c0827321d9090613882b88257179421a40078b3a3474679805903e6001c0348027041204ac12086370b4221b40a4817290db345478c8617193e0d9c65446d98b7e171464845a19a3a33cc09585a08c6f18dc2d0c3b71cd91676003806903ee016c1ac80b6899f3f04124448d8ab627ca003c1f700b6001c26740e580d602da003c1f303ee07e410380590412151c09580b31a42001c0a48f190482052409d83d1078203940a48d1506b2185c0cb863f0622421c1b5887f1925039664f80e506ce2e72072c0e506ce30fa072c36700c2308c6478cd10eae013c0c180bf11c1001e0f980591a4207e40038f0101e6029a003c12b040e0164104820303e6348407283d107ae151c1ee85410af605e4120824f1a6e0ee424686d90b4221b42ce800690db0d9c61846d9993a43cc6524007800e0d9c64d40078746001c63f887c8cb325e44368966891b2e2c1b38b8686f30f5c84e8d1c82570824021831d04060de4246812b11a60d7405980b503fa350c269412b891a010c18e82030cb21b6405981f319b6029c66d812b08611b6618e865906b6122436c448d840e010c18e820319ee01746af80ab015e0d741ad81f30db2387424646d99d5a1962246c31d06ba0d6c013841b0a82151c69386d9091a15f47e8824f19dd1b6612084b88cb33ce41a6448d863a0d744cb8f3906950de602188cf00ba010c0f8831d03f23c5c14d88d3040e106c7f2835d1fe23e14197820300a6405432c845d091e12347298e4d1df6238c4c683790db21bcc473855f147d239e7b3855f15010de61bc855f07d62a62471c5550aae2662467c31d008602ac0578ea306ba0d6c0fd8541094d1e4e030806716e112be25783d9202d06ae2f681aa894f129c3c94769883e107401343f58bc20fd22d0cbef17da30545b28c1b02f6001a2cec10302fa2fdc0c58c2683cb07942d0851911c621bc2ce88f68b43079442a886104623a2c85b85a712210796430885511ce3a2c2d081e511ae02641188769062202dc17a82f9053e233c0b445a18b561684488c8e310dd239e0f2885510c208c42f1851905ea238c188886f04f223da0f2c85510c208c43b4829705ea0c140f28f6d0582034c05b88d70a32238c43782a911ce15fa46bc09907b63a2a0f2c86110aa08c414b82f5060a244404c8e8b07b62b740f2886f0006235c0e9886883cb215443082310ed236e44568083119e0792488c5130a3221a443588e310de153c320887091ef1904435887110aa218411890b90a9e21a2473c2311eda36e41c38391207244b2471c86b10aa153447148d790c2215428c88d70ab221c2471cbeb10d1235e46b8e8b04621d4c17a48d7813208c48178601052e406c66f8eaa919f0a0c456807b1eda02ac1c9856520f2059475541e5815e02b40f28e38918f1484117857c915f2f3458e48ad8462092a452c8071539225e0b28885883e03ea440c06d1f2921fe6e0887a90db25fc2668958908f4104549483399ba33947ef481f9fe2) (ReplayFast.packedGroup 6 0x29d62be857f00de37a2537ccc706ea2cd2070c3d101c101de714807691f715542ad88fa94bf0f746d74a5d84024182422ca7506ea0d9c58f483f94de2a242668ac488db11b423f8465107d11b6422846d14bd07be19f83fa83cf07bc0f3481187ca28720f3ca5d154a13340f341ef902207bc0f3440181be100253acb2306de327241ece931d463902235c48308d620f252cc41114b20c7c25e4a6d90da264c1338f7894c7431c7c3838902c2009a4d0c9a11ecd1efe03680690f7e092a517d019145e009a162c0310589295e235847d14ad134601282850aca1342249c19702f2021430990a90926381a52cc4111fb63df2522c1bb0c8d28fe68d8226945f057c2e44a2d9e5e2ed46a54a259d76215a461c3eb118528161428a0484d309a40fe4a118e8210d2504c1d31e9d2816124824f19b24362443c191110d10be1af8327085d0f361e6885491c31444504426b84d209aa2f6cc0f11c10cb62f6832c802f007400b40a3878a028a1f9c3f3077d1af601186bc94071454508479380c61e4a120c2ed0481143e209850e85fb0bf42be46db89821b6a386c06922691b360c3870c89a700b43664017802e134a051c181014527ee84291329107019c861462ba10a18aa3fcc7f90322220a4f7c15f11b927560418fba938b0d5c759423f849e08fc12649bd932621b411fc27d047d04ae0958339068235624cfc9d50602267a4d9c8e51c5126c60ea82ac935f0a4471481d51d751d5e1718fb28db31b643ab41bd83e606f24d0c32f1341269e0bb8ce701c91fa63f78e7b0fd1260608e8415086106f611681bc9243162455748e787aa16da44bcfef0b450ade04282b6899f133c10b488f844e12ea445c9a713dd07b60f684c514b11cd614f88968df70ab40ea8fb2879b059c44a418d879a06320a9c293055504e609c86fb0c1e0b0c0a987351f8e178c75e473582721bec2af855712051bee0a9859f0aba04e42ab815311f6040c31acced039e0a1466c824f042e08541718d5e8bd7057c80c817705f605cc07d807f0a0a3c4456442c5850a385c0e9824f0c7a29120d5ca2f0491054e09c855f0aae26340d5813902a60a967e382850a2a3f920d5c5570272228a0a9c5570aba260209cc1390062054a09cc2a50272157c0d59095114d0a9609c855f1175054e09c855f0aba054c0d5c1390abe157447e41398c8a0b1401882c50272073c09c8ebb058a04e41428ced054a093c7e08d5f042d04e62ae863d020604e450181ab0c221d1c6718103123a17ac39a90510df511ce1f8834a82732814162813908e618d416281d102720d5c207819b20f2396a31ac47303a2103c14281030c1e0d5c2e68d4305d618d4410c34b086918d6394819b07e111ce14281030c1e093c6a18a78888329fc2618a64858b0b1479c81d708820b1209cc139006211ca26cc167117511ce23990d1027111ce8498139006204e48688139088318f452741398aba157c09c88fd02a729ec4c241398c7a04e408181530aba157c2208ab914c6270c180872b130a133453e89e713ee222a0a9c1390c1e054c32286168883157423584771449054e2ae81390206054c4d88441144a0c043af86451459054e09c82c50aba040c0a98a65138a0a1466e87490de6248450b85eb13f6223a0a9c55d02720b14081863508e613640a983010e561d7c266864513be220c4fb8a7482a7054c4198cdd050a16143a785cd0e360f8c3228e9514ad11ce08189b3104211cc670463582720b142ae82a509b3191431a44738e9e118432289bc858b157451f88b4827326bc2ae855f027211dc31e8a34827326bc2af855d0c1229b431e89850e6218fc2af855d0206270c66e874f0e361a3c4248a350c1e0b1425084d90322130427b836706ea11cc09c88e714f926be2ae8a7714da157c4d78a7b839e3aec4f349af935e29dc53681cf050a33b41278d5f042e3aec7e049af94da1cc453b42a5839e26bc1718ced036a0a92509c331142529e66af82eb043929de2f58a770aba11dc4a54a778aba29dc2af898494ef157453b8d530e8e338c1808f9f0982191449888690e6a2bb46a6896894ef040c48e4a6d8aba22d45008a3f8e0e2162500c55f11f91ca605681f7118107ee394854a8207040c51f81fa8a7f02bc14541fb83f614fc31e8a0094d342e471185ad072929860ca81789473144418e9060857b087415e82168bab136c2ea4a018abe298229fc55f020628fc0818a010a7e29842888a39213d14fe2af8103140214fc51f8a618aae263252dcf3914ab40dc0ec802694a342943734a4f83762152522c6df1cea034c8254a018206280451fc2d7181528e618e852c9403040c0fd81bb0206280428a8bac940328047f24a33976e089a517d00f0495286e5928bd30262314a508c33b0a59283e29a833b1d35282e1f883be9413145440f45f79d4a33e41dc41fb8206066c3058f431e7214440248a0903f6040c2fb8a091416040a506c0af033d2826081853f9e863ce40248511033614fc504906f081e3ec229fcf431e7201240cd833b1d460124288819b0392129a0fdd06f20c207ec29f4a0b9e86144419d909e94130d5c1a44a079b7e085a081c5570205256e1428f6c820715740818981051223ea423c285046235ba2d2c557155d168e4238a748a7f336c7d844d1845a0922233c305016d0b361db84d10775))))) (q (q (q (ReplayFast.packedGroup 6 0xa4475d81c703aa28bc28d872880f315ac47f404b8896284408e82e305ca2eac2a1830d009601e40e381d5054629e43cd8757174901e61e8853a8097146450882e305ca1ca441685e50bbe0a4c151849d06ae0fe402580791096085c525873e90971464677866f0af914ee1558bab0a762a0c7678dd702f114ee02580870a75210e57282911d76071c6d78837816a1064814482f920220ba225c11d05ca112c446855b112120be2808a9888971d5c2c1844b15ca04e476182911d76071c0ea8cdb0f6d112e22587578abe15744f3444b88963aec0ea875a889704e408e82e50b060b8c2a1830d10b61e6c22585e505260a8c3ab830d023a0b94171885b15320d5c30481390a3220dc102891b04da210c1458d670a0a35640258089105e1fda421c0ab01a6012c1fc483795320d5c30481390a320b8c17282170cde3c4c1fc804b0afa33bc2828089109220be2af855d14261a223cdc49d0b222a62225c30d02721464225879a8a87146408e82e305ca3b0c1488ebb0e52071c0ea8a7907a2347426b85431cdd1ede68e8e5b1cdd1e6e54c875789061fda394c82d08961272344cbd5165604c462b463790960cd441b45c388623ab42ee890e8b070474172864689b313640238fea89eb32f41ba8b2e84e7148413944a1941a3772156cffb077909ce6f48a6700da29d20a6c1210299047613986451a8209cc321811d055a16c409c830d0b850ab6153811d0bc60ab40e784a10526160a250c8570bc644f437d80190bca09cc25082ad039e136614a8a831aba40f208ecd41023a0a9a0cbc8bb0ab222d208ec2730c86136442b811d0f6e1cc40cb817902e63bc40a68d3b0eae04e4246411d953a0a5426c811d04e6190c15681d70d6a164424e8849025e0834421830d19e113661ab8a9c894342845578e6284e735041394419816a0c4215cc419204d09ce42b84a104e60ae439484d91dba33b40da863489b309cc15c8729063a04e418686371a0a19045d288ff0d1213d41ab84d889eb185c24c84f519711ca628f83250af51a2665d84f5866a274a26cc9ed13e909ce15c82731ede215c012868909ea1364186872919311d663ac8a3d1475136642b82b904e63dbc09c8ba521aa009434484f509b11a260e789bc89b30b24445854d09b113d61ab827309ea215a29cc90b0ab623fa27acab3063a20bc1db427384e60ca418e84f50c6e00943cd8689061a14e447d88fc8a730fec2ad8551143214e454b83e5196d1e6e6ad879a84e70ca418e88570c6e2acc15c830d06ae0fec2bd81391172185c24c827291730d541ab831d0c6e0ca400c801f0bfa34542a5849b03ee1cc41568195207a080c779814c8f370b242ad88ba8e5322ec45c8587116d09ce5d2827319791a260e78731151209a215cc85715660ae45d586fb063a2ab434485c7076d1a2618e8a51076d0ae642b82b909432eac37d42b990ae2acc012831d065218dc15c84a10c8200948788ced02722e94193831d00320c340dd8859196a1a241ab8eaf1c1e024465b8b8f0746232a250d0f9151e073c3988a0485730094337885707be128415c85b11f6e16dc68a826d0e52086c8948a9a85730ca455983df0b260c7431b832706522acc1ab85431a2a126c39882b889430c7431b832715660c3425081390b622e941ab8689954226c2250c4a10e622acc1948327054e177c15c44a1863a18dc012866f00320f7c25089c9142a1a24421879a956701bc557c3250df52ab685190af0df6147c552c23d12412a8625b83e109c52a7e05680af0b71299e2d88de90aea02c45334a9d83361bea54dcd3b029205e2525c26d0515291e1c98d5c937f3b3c84649b9a21a443a3acca4b0eb2291a310c6230c4226e42628fdf137d28de2ab855d155e20cc4e04a1594f643a410d49f9a25609224d8c4990c2e137c16c8cc290b70b242ae8ba490b3216442d8a368eaf26c43ab8519055a071c11c4269843a09a410c42398b0208e42bd485b86620cd450a485986660cd44fc485190b6156442c43a987522242424c84910a12a6665c836f165d170e5d285c3193121262af855d109114fe05a853e90af356c42b4a899512357c548c0d9049d2a0e1488eb3047a2a0a545d0630a3243e42cd90588f3720d42508d410f362a440148a8a95232ee41068cf0951f3b7c2bd48579a82215a546c1691d412a2e1fd84a1106a0f9c65e458386c22be42c14a838bc624847594a7f9b4229fa0f6c1ed03cd110626f844094cf147c53a8d210b7124861c585809213161c49045a3921212e2220c2d9195d0c4e1c88e6a83db0c4c0f6854d1fde11020f6c1ed1506130c5334313862615342d1431383da2a6a16ccd9b05b20c4c2618a72951337e41564a358eb620b2457c8af1821284e5098a34891b12344f44a878716388a542ca231bd104ae09584a0950314041fd4a7d8766092c2bc8fe894f7382c416c82d06ee0dac1b88b3294f31464459cfcf1166009a537cea51e2a3aa21d3c3a717ba2f6a3cbc5190f2d210e89282ac905f0fec68e83d1077a0204201482d94de0d9c1b78b3a87cf20bc42183e71059160e68e8582949334743a68ea890a321442ad884a905f0f941f5882e88db3e44236475780de0e2c3ab4a1d9a3a1d34336857a8b071d342c1427399aa28745248b6b1545000e001857c847309cc11c4a7794ea3424001851f1a41) (q (ReplayFast.packedGroup 6 0x4ac147821705ae22fc0cb8ed30df504ae17181970546085c02582ab0c7e136c32b821700960aac31f84db17f6075c7628e8f0512073c0958359040a3e8a155c2170512073c6d5840517563fac04281cf0556075a10bc217023b0b9431d811c85c7065c39888bc842f085c0cb82a39ab622f210bc4050546085c26442a3880a0b5c17181d7032e085c265828d054611f423189d3139a0a24018820513d227c419b850d13b217644d444cb9d2e0a22102c1d705ae012c30185a71ace441c4c18e6f1e4e0e441c9820487ff21f41ff44c98512073c39883c6893b3c141de41d783ae35040eb849d023b2fe408e449d83ae356c31d8288891b080c16544838bc2147c41043e194d20c7c71141d785ae012c31e82e503ae073c76a82c283af0b5c02582e507c2075c240c63d058511f617182e5093e1cea23dcbb315ed115e19b88d4889738243aa8522880b065c43c43e19d760f821ffc19710b90f861728289832e22f20eac57d0afe147c1ca4197832e356c0cb82890272012c0ea85970ee2073c39289f3064a08161f08205049d0f862d391071ab201ec86043c793aa022c436827d134e05e21c7c38f0b5a15ea0eac1970512012c31e860f03aa0b0a191ce890271065e0cb81d5922204e20e3c2a90af9065e0e38196814b29d40368de9014a009a0cbc1d5032d0a9e5fd8a62832f065c0e3c28f038e0a9a185c3e10b25085e16b863f0095071e16b804b0c7a0b5c0cbc1390c1e065c025863f009618f40e341d58c7a012a0e3cd4100963aec0a981c711fa153c48141c790a23aec0e382911db611ec2ac82911db6236c75d8ec3009623a447a880b0322101446f86f1042d071e0ea81c705223b6c761804b0e763f24378849e82a70804392404b823a0b940a9830b03ae3a2409c88bd0616012c86886348617012c322815300960474172830b02722e944f888bd039e0a14676824f043e26a44f489f510f217d4045807f119a16144d642ab938a0aaa185c11d02a60b9442d811d05ca054c18589e30616012c1918285039e093c038815313be27941e388771aa621b43a489cb0dca0ffc2a783ad134627821ffc32f066e28444e843c782a604741718483104d0c2e0258323050a073c1278ced0456303408e82e502a60b8c1858829032226a44fa88790bea01fc1e3880508ba11d439d89d2878f131c26289d90b322772185c47d023a0b8c0a9832300960a140e7824f07fe33b41158c0d061a0c2c41589cf135633743a7871b1b310c2e395883b0ebe354c26584c50e9e1d44347871b0daa0c2c03f844b0322151427b8317078e1ecc2cc87b0889720942cc8822861706743fb876d0ed606441858c4887ff0c34045819d0fee21d42408cdd0e9e1c6c0c8876d10f61dac62484f309ee132441d43f98efa2792191c11d05ca054c45e804b02a62a2c0a988b50a9e22da14ac19111110a4e587812717e1054e43e859f0096054c3838153052a047417182911d86012c17289f70c8a0a4c1558a110e7641cc0df81c703aa28bc19783230eaa0c7c22e815f011a17a42bd858507f223fc1ff87170eba18844298aa71b32287a1ffc7210a52142c48243f98aba18443a7871b0e8e338c1ff83f911d10ffe50b8a931b3221321fcce9f11e90a4e0258645023a0b8c172883505260474172829511fe15444824293852a0a4c2c28a368527054c0258645023a0fe475d81d504160a4c2e6851f137e0f3c2bd43f980961914761811d05c63dbc75d821793de41ca0a9c29507f2054c48883fe82a70a4422b80b5106e085c0a943ff823a0b8c22583ff09061fca225c11d05ca21721ffc3f90b0a0a5451b43f9823a0b941fc804b052a0474171829104723aec10583ff03aa3b0c39a88dd1bd202921ffca8d00463f9214ac87d07fe012c14a870687ff21f414a811d05ca0fe609c885c852b0474025859b21f2146481582011d75012e2cf804a85273aec1488ec311ba057c750423994d63a8210bce832059066628c857d19de152a025c11d05ca012c1614079816a07f2025c583023a0b8c172804b041e082403c819902723aec24641999abe05e41558bab033216a439f4079823a0b8c0258211041e357c1278a248097160c08e844b009601e40e78bab1d760aac2f285df0bc6085c536834715ca06d47cc8019010a3ba4830421780f2073c22585831756012c4f98217068e2b946d7421793b621b203cc11d05ca085c09c848d042e01e402588430b05085e08e82e5042e1d5c29c4217889601e42c18ae50e820a443db40798096112c2c1811d05c60b9411c807905560a4c4d940798b06112c0258217023a0b9403c8139174a0c3411c834717560b8c14a8f990a0a203214ac2950b2213d214ac2950bbe0d5c1a68faf008e29ac26a8fea842f012c1a385830896047428c823907f22a9410b88e506990fe617182e5135e3aec149c60903aa127451a42399a3e141c0bc4217852a0a4c2f18bab04720e3426c404b8896160c08e82e305ca284402581cf1d760aac18685e50bbe0a5410b813914da2e9442c88490f362f545958689024e0d641ba8ded1bae308210bc9f3042e141c5d8861307fd085e5d5882d093a14141ab8179010a3562025c44b1422160c08e82e305ca012c09c821700f20c345d2882e80f304e408e82e500f1085e225804b02720474172848d1756284408e82e305ca) (ReplayFast.packedGroup 6 0x459204ac513136a08c406382fd012a101235cc5110bfa297232dc6e70901105620a863785d21b52316cce706b510562ee864319ce103c209c5e509ad055620985dd081e178483084150bca10dc0aa8f388c1707740e580268c0f176c2f19099212d17e62f381b101ee43222f5cb21164e129458141f183e2225c5324551835a012c0f0449f9d56178c04c448180fa144c3a582311f7214ec315907904f23aac2c18cdf144d11b62ff861a88830f747f88d2720cd08761778ae883e3225c53f4137953e0682094cae1026e07c4094813315cd07c609b85f915ad07b6115824c83d715cc0bc41db99ce37720e7c0ad1c8906a675e81db1d9104be1b0835f015e3c2205ac103025e02d430385eb0bb206a429b863d0c76127c23688610c16084c0e78c9f15e618dc1e88ddd1435073e5928c77039e07ac04588c503d907ae5e9802d073e0abc5c681eb18ce23147e68613063e339c6ee83ba835302d431d8480816b02d40f881a883d707ac05d91150d59084e6af87f883e3345439d887083db084c4078573143506a605a877b08da209422040b5825e127c24d80b50e621d7c39a873f086a271c3db862d00460a6c872901d21c606a410d88c11abe33dc057899683531aec6cf40b5825e127c39f866d06c240bc05a830f0e8104be08181a90c7a06a40f8828503da190424f846d050a3224097887083e306a432088a8835306a40f881f910860fec41d41f1840e07b61019136835307e416181f1108a210c3bd81a91abe1fe424d82c30c0207b421a85e508a507b60ce804321ca01745da81cd1d1e15440f641a983f20b0c3bd849b10aa1dec0fc81f503e208744dd86b90f36085c0d4865b02cd21160fc863b05851fe6870817883db07b462a45518ff215443fd484383f20b0c3bd88430935196e2f082f1000504be4dd865b183204bc0c1817d031230d46298c9702c6414a421c1f90a1e0d7a420c8c3119120f61ea85b8839f1bec0e7465b89be196465743098bba196a097cc19164a0abc0978bd30612039c5d4483b91a6211241bc86f10e6163443548318f32367c125482f845a41d2415cdb5004e07745074827898a35246014621904e3b1a13ac2750c41209e6a38c028ea318343a8441b8536106a412ceed21ba0d7c19384b69047144c001481f87e20eea408c665065e3922406c5f11009202e26387f28fef19b4469852c8fe713c47708a4288c311843b146bf8c023d0c79c851103f21afc18e8a548f6f180424385d90e7e1e6e46284348d73180424386b90bb207847d284c886870cec1a18ea28f13163455a477da04a29da3b8c3930616146a1e5c40b07951db67978d4b065e0dec6c542ad855a0fea3b5c297050a22b4755823100fe1d5c0e344db852e3a1c3738eab060a1d5c26d828311c51d7e0fc8d150596333c226811a8eaf147c0af8de90aca02141604751853641ea392cf050735182e30585d903f2127c3928ff68e9f05bc1254741999e1e2239ac1f90e6a438c2d1873f8c02196e2f085e50cb51cee4dd873583f2407c80e82cb0bdf17bc39f47318c0234540fc85190a96196c2f283df1b5e10d424d47299fda3f22392c015086217948014721852e3a1a352cd1d0d4a0ef238dc51f103d1c3650f8337149917ae30385ea8e0f2a7c52546fb99aa204455146e7852e0c1c743401d803a009a36ac4951a291ac620885a28d1f12543bd468983f2407233dc5a90af9198e7e986648caf29d42c083db1ad9087610c821d03ea0a2c685910a8acf172c1dd441b8836159a31ac22d1e6518b635a85648c430c3c0d445eb860e3e3a2ecc021053207c480145cf850a22b22cfc08710c9166e0af82fa86170c2c2bd438b8716009a095c12b0b3e17842cd412b82c604aa28dca530a35169628c85a48b5f057c0b945ad870e0f541db40cd953e1b9a062c0cd018a2c8a086c10d1fae352a2d5cf6f0afa08dc01345a58b520aaa2cfc38d11e10aae2be857b218a0aaa2cdc38d1e623e740b18e7c800b382487280048b2f29ac08c829f05ed034e11880d30a8614ec14f856481a708c47b682c10a760224315841901a516461c68dd9082e3bec75385910776020c3ba82a90b9d16462e385cf07e1160e118902c8ad7376403e45458b0a365a03ec38d013225e42f0807c8a8708c46cb85ab2059147602584d1064621a2268c04b02722154430854f10d60ad44ff42b18aba169200ec01d09a106f628e81bc84c30ac4130438f8a3e0e3a196c439065914ee28f89208a7300842f5429d97562982132c04b1bf90636132818c837b0a740de451b981e24ea03ec07d12b2253a27ac5f30cc50986130867a81a7034c3864169a25a101400a80191d7e13cc2f181691d5513ce04c88d70729136e1188e8b0b52000a26cc04b0799135605a830e89970d1419e883c899300547f544bb8096225223ed0791fee336c2f5802688c7010c1a442fd84620bf2202d12d008e0b021ffc04b10c102962d480a487eb062c35842e58eaa0a22171c84106fa20c216bcea51e2a15fa155c387016d0a8e86e83630afd0a260d88e56842f12ac81e42058b5e16b405b41d7a012431a0e7c3fb1951065e1be86ea82a7178c1fa412b871a435c25d85e10c5a3cc208ece490271012e5fc804b0c76075c0258603023a0a447618d411d76073c0a98d2f0256057c72a88dc82570ffc08ec11d03ae))) (q (q (ReplayFast.packedGroup 6 0x8146c9403398ee2f14067807101d6311401980d918f205ec61484b319ea31c4212843317fe039c710839f1a0d10ce0bc8f6282f703ac6228bc501b231dc074817b062a1a04272846f18e21a7467a86931c8503ae07583f3962e31dc1b680f981aa31c2075cc77178a033c055832508aa31c421280d919e633e41f9843308722ffc07c8c291eaa381407540f99a5614640378d7b01f219ec11a8d5c81f30c941eb8d271d4a34740378021002a03e407b845b14f2451a22ac4d301b110ce09d8c7701563474752805d08a2010c68a843318e220d41b284b080672f140198c77019e02ac05e818109d638ac06c839f0bf10fce5e28c77015617e41d78c71084a0e7c19283d71a4e3a9468e8071019e115463c87b907e6100c2738507223231121f9cc79178a31dc63884251d5a0fcc3208f43106a26e42ae8a3106da13ac58b813b188911562518bc5019e11542598bff1852060c34b45f987ae329a2c5c3d70156347408986850cd2162c62280c3017a13f458b8b7907fa00fc6e5458b8d660ec45bc80bb162e14f60a486c088c731dc6398b1708c60dcc63a446398ee2c5c23183af0a79118e63b8b1708c614f61b68c7088c733d48368ec50ede144c1a343a3828602e21bcc31f1eb2341a06cc37901b231da1bccc7501822f1401980cf06f22c5c1d18b5f18e50e8e06a846286f3118c6f88c4501563dac0a18bff02fa31d45e280cf1c3a0de463c8d1d09da31cc1d18f6488c731d41b38c7087db0d94638437981822f1401980cf088e113463c8bff0226039c34286690cfe00dc03a80ff18e20e7c21180431c15044e5e280cf087211348908bfe800b044c05583b3008e39d418f80cf12523b340028489020a447429e41139d5a3b3206ac0d52206162c63b8b1709a603661b88c7481ab347421c8ea5063e01bc5e280cf015631e406a8c290d4619541cf83af0766010c63a8b7900ba00cc0608d4300ea0d343358a5b0d0e044c06c40d5863e0f5c6938ea51a3a02ac3b48d0720120de425185190bf2035463a83fd1e722b941a340d588722f1406780ab07c60f1406a8bff07ea0fb427686ef188a2de40b78e7481ab113406a8ead08c51da668e84391d4a0f5c18f806f075e0ecc63a8b7901820f143778bff089a03540788ead0086296c1a646ef80c22f1406780ab01ce062c6bc825101c9195658b858b1a3a10e45e2802d019e30a4351839f075e0ecc63a80d516f203045ff865500e91a8e68e8ed91a0d162e68e80ab220631dc1b98c7519ea0ebc2598f291cfd03f65e280e70066033c85686850cfe03f2282c3cf0156329a237cbc501d2033c63b846f15962c5c2698c7089fb2f141cf83b11eae2de218acbc50d2a37aa136c26d04f231b418a8c6e89a70c7c0218f5a88df2f140bd84fd18ea11bc6f7836d18f23984638446f82f62f140748bff08de2c5c269836d0d2a31c40ae84a319e911be0c7845d02a22ffc5e280e9019e33dc6388acb0cfa1a0c075843922ad110605583d515910d262528f0c836b31d405581b5063a1414021834d0692234c68e905f00623aa4220864519fa18fc63d846f206e190c09c8c790ed216fc41f450598ea0f0e1ba8b1687430e7c1d18349008e2de20dac7fd0a0a1ff46388c75188a06d41b48b16836b34741d08bff1f4e050c0da43a198e231d463983a10786019c06584e7178a033c055804f02fa3d945bc80690a4a380c34e86a304a21b7437780b70c920fbc1ef858b18f51d0e0a187428ffb31c463a836518ed1d7e8818c7881ab31d458b837301a91c8e63d825918d9195673880ea8b4f0e7c707453d87ce31d206cc0eb17fd033e0558123019e31140d080cf188a0364258c50718e903660678c45024602ac0d080cf188a2f1406c8b17026a141463b40d986ce31c409180ab1ed503562268c76819f033c06a8bfe819f03643918b171f4e033c63b40d98e462c5c09180ab178a04cc06c8c76836b02ac06cd0df1b4e31e45e280ab1ed631c401d8c291abe2de405e84b118e6113468e40d5824a2f12067c133178902ae06a8c75015602e61b88c768157035463a80af01560dd41b38b1718e2036406780d700860c746d78e1d18da2de4622835d087211342218c790b8a13b40c08bff009e02e412b825904a631bc63d8c6b0a7a396c1768fb1036902e606a8c75078a018405c865511620e7c1d184a31a0e31ca0dac25704a631bc6358d610b4e06d232fcd732159035606a80db16f22c5c3af8e4701be311406a8b79178a197c3348fa88ebf036c06f8c45162e1c8e0988bc48aff022c39187fd071a3cc4463857f0bc2178c2ed822b21ae1d7c77e824e904b058c2ce47698ed23634013480f83a60c8a3fec161083e435a095c12b02cd19860e2851a821b1984136810c8cc321b43308d6e8ff3221c3fe47b7977a0dd456b479b809621c23afcd4b1ba612da11fcbeb0ebe022c0e98bfd1b6a08fc415475f867614547df423f9fba08fa063c9b5018d1d5e81281aa893f0dec04c8757093d1d0603f911317611cfe114824a8e77012c4c747359ace16a213bc5b104ee336400147318096199236bc15119ed1b5625988d889630c6c1d284b10dae01d207dc5e10bc603ea366c4a309bd150e0138ea311d9101607484a50d990c2e18584b685fb123c23640c78a263ee403e82311d160264543862b20f2449c755854319be) (ReplayFast.packedGroup 6 0x268201fc02500320782019c04b129100160028c71006601d2002c00508723ddc01f8c74800b00cc58b800518e62f14055803f18ea0f447bb809117fe025c5bc80bb06ee31dc0478c790792062c08986ef0d0a30a43498348812f0ed407e40918066056a01fc3c3006700fc63a80b9007e00cc62281491abe03645bc403f8066311429e8033188a03e47bb8d03008633dc304813b1d5a1d6c470854b206e066c45988032156343a01dc2f1204100ce0518181006631d427680cf019603645bc803b18e202ac01f839f1cea064c34f8687008e024403484c1031e00146398bc5063a0e841a58e8f02e6025c5ff90ad087200c4469409782da03c483c847d0c1620ba01fc03301b22de463a803f009e01345ff8b170746357a01fc0a3006631d427680cb000a31cc1e4818100ce033c701803301b22de403480a318ea13b4065800518e60f240c080cf015609446ea8c7b04b231b401f85bd07de24340c9403f84a200cc06c8b790156097c6358243051500ee019836718e900ce075809701aa31c40518181000a31cc5e280cf01fe00cc5bc80bd074a3d5c0bd866b0cce130c343825b215a01345ff8b1707a2044c3a140338142108c0758097000a31cc06a8c7106362f1401d80a30792060403380cf01560f440198439089a044c5ff86851a4a013c07386dd0152193c7b080c318da2c5c0a8803f05023f6207fc0a1084603ac0028c7301aa31c418d80a3000a31cc1e48bc5019e02ac0198439089a044c5ff868507ea1b7427385a706fd00ce1e885010066100a050cbc501aa31c401d80a3000a31cc067815d185203a425280a101fd05ee1d28f6482bb03ac28080ab19fe0354051800502f6057475f84350bc2103c31e85c70c8215ec09c82d882f7025c5e280d518e200ec0028c7301460f240c08067019e2c5c0618d7082bb0f4403580eb012e03540028c7301460f240338bc5019e02ac1fe83bd1f022ffc6df864101ce31b424c84391ec103ae63b80d501d503f61e88ca681433d4485f409781aa31c403a80fd18da09445e2809701d230a40358dc8812f03f4636820d18c6028404b80d518e2028c0c0800518e6033c0ae8c6b04be069c63d88830b761a84273819282bb03f4636825100da37220a8c03f03460014639820d18c6069c635824315fa08ec1cf8563070103f612b825304b231bc635844118f503560a88bff178a035485686870d3e033c0ae80970a4a139c05580fd16f20ed468f83fb07fa0a141ea872282bb028c0a88bff01aa2f14073800518e60f240c0818f00ce033c6bc8f61017a030c6368b79162e0ed468f86d7050a2a020a8c15102b72c5c1bb8e4b18ed05460028c7301460f245e28cf7028631dc27580d502a21014614415199ee010c03580f107a20c747bb8d27004e350c2288d51002d035621c8f768147035405180f998ee03ae1b58c7081ab31e407580a3031e03e458b80d519ed03e6051837718ed03ae0518c7718ea088c63c8c75014603645bc818f18ee0d946af8c7101ab39840a840a398f202ac04784471c3a0f741ad8327014610d40da40a3888e0f74051863b09c5028e22383dd06b60c9c70e84350931023e22383dd09f2100c1ad86b50067190424c4005800a1d7c0198c450302023c5bc8bc501b20f3c05e8005019e02ac68e8439089a044c5ff86850cbe19a427384fd07f9023e04783b118ea00cc62280f918f213b41e280cb073e035463880050156347421c80eb02261bb4346836907de1c4458b85bd014600fc6af861d1b96123c32340f9a2060012047c005220600cc622850518ea032c0678c79030213b40c9869b01d63472019c00500662de404783cf076215da047cc7501aa31c40028369162e052404740eb800a1a0c223811318f1023e0198d5f16f100ce68e8005088e31e401980c10b1631d203ac36f162d00ce06c8d1d178a0354638803b000a1acc223839f18f201d47388112800b00cc5bc83f3007e001463883b306f1001619283d701d630a40028c79030e2f14074803316f231dc0678acb0cfa19c40ae84a3072a0ec41b28c74800b00cc5bc8005076231d40bd8c76800b00cc5bc8c77000a31c40478d3b01f1023e0028c7100662de463b808f007e03e61b68b16811f001463884af01f20f645e280eb185203a40198b7918ee033c055808f159619f4338825d188a056c1cc86bd11f2128c0ae8183030a0db45ff8c6f162e389c6f1425d978a31dc0758c2901d2033c56586810629056e2b184af07b230a403780ab02e6097427f822b18d638f46378d190c6215f453a81d50b4615a41864005895e0f64075803316f201bc0558005174e011c18f90db1cea10c40b9834f04ba13fc6f2820509c503e6075803316f231dc5e280ab04da03e4212815a84db03ac0198b79178a02ac01d815b98e20ecc5d3859d21b503e65e280eb185203a40678f5301f2128c5e280eb185203a40ad422386e62c5a07cc0ab04ba34ac2b18bc518ee00cc5bc83d91e1e31c4212803b01d630a407480cf04a208d463580ff0cfa1adc11140eb81d631d463b836501f105ee1d983ec81d702ac0198b7907620dec6be80eb1cda118a075c17b015600cc5bc80eb07620f3c037837b02de294c6228325072e118c01f8d3b004e09b4463417b80662de41d88d0681d70ec403784b30daa09bc01180190a3e35740488e8b09f6)) (q (ReplayFast.packedGroup 6 0x82e0c183fe81fb012c07e418382d608c447b818303af14ec16b418382d6060c0dcc63d0c7623dc4da82c2830705ac47b863b02d2175431e818308b20b0a0c1c605081e06c40b585e3053e0264864843482d718ec09c8605081e1e6c0b581d704663fb453681b1054d05ae3cd863d1a8618fc02e840f03ba05ac67381db03061bec695832d086a10c44db8df10449060e04583bb1e5e0ce41ce416b8f3618f431f816b0c260fea0b5c79b0c7a350c31f805d0c261bec695804b03ba3144196819112f9054e6d2824e822f012c4c34115804a030e290822f0629020e01390792201017604180c300ba0a3c0d6860d081e0b9421a4083818607441478e410c1a030c20781b11df206e412681f9022e0b543a88115003601746a781ad15ca10d40a98283010605940b58647218e19e4105824a82d718f4418830f076a355a041c01b1a5605ac82b90350c8e0fc41dd808306b2119a08ac11700360454147840f1fee060c442808c849b06e414789eb19fa30342e58ae5144506e6207828f1df201744104115851e2e8c20780a70e05030e7a48bfd022a0a3c0d6860d081e030c124824f008e06e47bd81f90505030e207843117fa093408a805d0cf2011c147860d081e3be47bd834b0836022c223828f1c823a3c2a080c302d50936207843117fa045414781ad049a18341338f7903f2030e306844d01850a564fe84348507183408b841b00760b5208ac1150a1e103c147805d1a9e06b43068e410a4606e414a8248822b017414781ad0c1a103c720844b0869030e1ac82d50506119a02ec1d317fa017408b84cb1e9101761478e41022a074c5fe85171a9e06b447084851d6a0c8c50483450996017420d82c500760af44fc90050ae605840af83fb0df60aec061847b1051030e3db8bf31622317c09380c2858b18341478e410a2e04540e988e114122ff4265841b068a01741918eb5090a14546a781ad0c0e0b5412784cf0d223f2436f82c5051239d405785b50751045608a848911c10cb686380c3194907565dc81d4851f3ab42438297051e040c49a432b841e123214cc06f071506b614c81d103590c562be86390b0106b614c804b035a0a5c15c851d1a9e24d215cc013010a1324819874103da166214cc1ad05360a6415c8bfd004e0b8e18e8f4880bb357c548805c857306b42f1829905360a5c15c83ff081e10d40bb8bb5048a160215cc1ad05320a6c03586b5004d06b672087970a3e06b411882d6835b0ae47568487035a2b94720851f0a261484025840f086a01240c082eb011a05ac20d80270f7e2a12046c40f086a2b9404590810c260234360857314fa0eea15ccead090e06b45728e410a3e144c306840f17fa0ae4495841b1e920d2c17182eb078e05aa175c5490b22191a171c6e712b6191a15ccead1c821e5c2078435090e011c1278513052b0a1416141ad9c82045424481ac8517092442a4289852a1ffa140c3430a56129a13fc63502cd09ce5d5843700863fda137c5d3065a29ca136c0ad1b51097e1a68047049d09766f680f31f9d096e469882c80f30d7c1b0802500f1096610585cc84af11940da42538a2615f44118a9f0ead02f60b180bc84a3012c4a6423b900e2a52111c15f0a7637a431587530af9077602582ea83ab012c40941cb8096206a095c2df0096121c05a40c78256031a0e3c51314920ae453741bd824e308a0dac3eb101503e689780f881c7038c51941ad8a321c6a0d1d13d038d061e0e281bc830b02844cc4183803614e20c0c513090505ee28c827282db041c0aec5d7087d0546289912f013226d48648481226104ee0a8897b027625dc44f80310ab625d20adcf971fbe151433240758de61c1403a4151913e04ec4bb8151056a24ba0a8c641027225f209dc92f027625f4320855512f504ee44f85530272153c4bd8231200a25d2095c23f0cb5044e16f86be81ff09fc39f40fda2721bc207cc0a3012903c628181da81d7012c49740d592e2258c06a894081c7005451f40918096023e06c808f0121036606c881b011f023c40040d981b2205c0dd87f481b30364320881c81b3183c09c88011026038c06c881881c7207415a8559103503662a7881c811f15542ad808e81ab301433240cf99ee37e429a40cb8a6a14b428a8a5481870b8c42740898096293a010ce150a5d005602580150c8a04ac42a40158096005431e86451bb2032c2b58641011604e44384015850a00541c4806f0aca093c1248089045a009a00aceb9071a030c1958389070a12cc0378021002a0a7c4fd82fb159236e4114808307ee093c505863d0c8a172406784e31c66183408b80e30a560a241078203203d033e31e8015004227ec2e486450e7a0672061cc0f0186402c60784b7083a032c044801c81970eec2b3873f07e1030e03e804b044d02f64af82fa8177012c49140b98b52365a055c46120a102a60e980948147144c04c81cb03ba44c41c980268143229c2ae880f1309025e0508103012e18fc4cd4097812e25bc05183232066248c3cf813910660c0428985850e5615f462384c1035a009c80589328147025c4b78411130a040c49184d119ba1d1c671863f13363e7c2608e9d1265025e04b84a30c7e040c4cd89230272229c4998833046216140ea841921610286572896c812f15747a68984812318f440d408f902e00c440c40758816) (ReplayFast.packedGroup 6 0x5860018d06821b18ec20c40eb80c201941708b7a814b000c68380830c764224041806100ce1e4c0328b7f05e22e4411880030c820066030806700ca2dfc7db84e117362e6430f824d0fe1000e0418eb70096000c31d8083014a006449b40a580be019c0308065071a15fc1dd8b7f21ee184a00cc0030c76020c320805f00ce018408687bb014a00645cd40a58c82000c31d87bb0276020c0528f71096a0e2431d805f0c820434052816100c21ef42c48ba1098e1ec42ff856514d90296031806100ca1e4c5b6838d0e1e2dd449b87bb003316243de40038c76190404180eb000605d43de87af0f26018c030823307d20e442008b7280071904075826700060064259805f00c2019c032808316fe08ac83e822f062605845d88741053a438456880a5172601240e040a580ce01841b68b970c322e2200cc003082e17fc0b081a90c82020c02f8e69072600642cc80a503da08ac6f28d511c7605ec24781ba8033000c734839302c20912001c003039a02bc0b08019096e0e4c122c05f0aca1d020bdc1eb049500662ee84128007017c00185e1096a1a62001c05f010619040018019048a02940bd857d0af608ac1c8829c82f71464151822b0af20a741ee84b6814b019c03080650e6a02945bf8575061502961c8870f1a12092a001c16102f602940138153045e231c8128735000502960b0817b004a02943b842458106422a0d4c0830822288431d908b0822353c51081a9096e1ac40b0843503d61d040a990c883530734845418380961e12041c63b0c82020a061c06300ce01843f087cb0f9e39e438486e9075a0cbc19b87a503521fb2041c0c30116020c0c1824d048a03ac033806105421b8c153424d80c6019c3f387e10f9609347408d4f0dc63f143e742458186020c0c1807f010a022c031806700ca09143ec82830fc6053c2b784cd051e1cba141ceab052204ea122c05f04863aac11885e3053e195c17c424380ce0a643e185d10f8d060e03180670fca1fc43ef87bd1d321314384870b0e4e1d8c7cf87ad052e3c7c17d8eab05fe09143f487371e721de2041c0c301160a0c0c180830f921fc41f2824305fe0c043d68f1f0f79090e0c1807f010a018c0338065187630ac61b8271061e17b41ec87748107021404580830116090c1f487ae8487018c0338065187630ac121870f185e170462141839da2411a041c05f104a17b435e88f90982020c20e902f13ee1e94033806503061f1c3d385f506023ef20c1ce8103061b8c7e587aa8507030c042808b00ce01943f287e7050603ac41285ed11f21f8c25785890ade40bc39387a90ec23f7a141c05f097a107c20e808301d5030e31d864101860a0c0b180eb02c20ab40b1808b04cd0ab603f808502f615ec2c0822f1102146a141c6410c76022c0338061050603ac15086e30f7a0a9e1d587ae85431ecc365806300ce3a643e042838186190431d80850116057c04c82830982137c6a7814f04160a5414c87ef0fbe41ac3e6429980c6019c03083ab03061b8c5df87dc852b018c03380610fe21f843e783ab1d0a2bba0a7c0630f8a1f8c3f287e7029e1f6204cc17b01310a0e06186410c76018c033806505061f8c3f287e70fb215bc2c4872f08420a3e38587d11cf2353c01942838116018c033806104160a0c2ff8d4f051e1fc43f087cf07563a1473c428f851e1f740c187de851f057c042805f00c6019c0328e99098a1c2464086e90e4e091417982f1045a3a043f490191d261d542994283849a0a3c14182db0f390936031806700c21fc43f087d707563a146d140c38c8218ec04580c304990a0e141828f80ce01841d581830dc61b2c3e9428380c61f7c3d688150fa9030e061863b1ee20214330808b1a0d030e31d864100be0a0c061807f010a022c412815f04623db405c811502f61df2061c2830186008c52340c380be0a0c31d8f710c820214045828f0492030c28d8d06818701fc04580c3118e0e4439a8d08851f05bc042822f048615e40138ce901ee179c30085fd0c2a432a141c63b0c82022c126c283041609340b1832507350a0e03380650fc61f943f3856f0e4e1d847cb80eb0f52058c30082970e49099e105824d8f7a08ce3dd81830f81082e03387c90f961f1c2e887c302c61eba0ddc06100ca2b345c0836d16f9060e033806100ca3ac41d5416b80961e82058c2311bee25e2043c3b7077e021c14c406f80da01bc05880b31c6903f6015808d80963fca015c02b1a862b94839404381160ab4797402b881e10d45728d4300ba29ac03580fd05c600ac021808d06960a5481881eb049d02365728d43081e022c39481eb02a500ae02e81391a9e350c572808d174a010c015808b0c2607ac0778d751add010e6a78ae5011a2912015c05d011a0c346a78d4303ba103c21a834b052a010c5c288af005503f66a7840f086a2b940468647037603f418e840f086a0d2c14a82b920620b0207ecd4f15ca350c207843105d6022c30981eb0d8222b457483bb0f2e3a92046c05d0c7e05ac0c180fd0416350c04681eb0572022c1218181220a175418a408d8416350c31f9073081e10d4046820b1a8618fc0b5908100ba060c07e860500960ae40c089d7210603dc150860b045e0922046c20b1a8618fc0b5908100ba060c07e863b0c0a103c175886d1fda022c0d88ff7004e05dc07b808d1ff9)))) (q (q (q (ReplayFast.packedGroup 6 0xce404b40ff856a08c40eb40fb896e0062055cf250031025e1a0847c811303ec7494083960a129459840678206019a03ecec50229019e041806703a601f40259092810f1a941e88b6e81070c8c033407d80ce203c033863d0111019e2ae80670096021c31e893103522802035d03104c9019e02588a1009621a4025891d00ce01f402581390abe05ec412806b05620ad455c406b860201aa03ec02b08d6124c52b406b80561cac0f88645012d019e025860f00d604e44a58ff3114224c423b882500ce00643a480750de618cc49e40679aa62342032c11d11590066025806500fa03fc00c85fd0c4d01964b580650156019a032c06512ae0064320896f04ae020a055c63b003101f607f806512ae00640ae8919092e125409d8947015601f207fc019010601940ae8919011e0064273863b020d019600c807d00321b8400c808f0c86006409d847f032203fc4b4864112de0fac0ae89190c3a13dc38a889d19c624b47ef815b00ca198a0aec0190c82012c07f896912de1e4400c81130aaa25aa07fc0ff0096156c4b7410780ce0c044ab8659020e11a40ae40ff8c820062049c08b01fe44fc40f40198096024c00c855d12d1024e00c880f012506ee14b846705ea08d405b409b8b0a163404d41af8e4208c42798305004638e20c6c04b131100962a3866f004a0d720a8c1510b1e161c55c415f9552242455541518f122ac2005c00b0c5100262628008829f13140a7406580de26d4032414f88161cb208ec07f010a1c8414b84671d56235c0af8de88153027409d40a19a3a1a6428c866c812b02540a88e48811b296421a406b8272183c035808d00d6012c430806b009602a442a40878c1e0232035c13900d63a2408e406b829e04e4035863f0c7a06340d4804b035e12ac0f081730142008c1c7833b1bba021a050c14f031a01ac0d781030c7e18f40d4804b0956078409c85131446183c050901920f23f4431785e70932439c155907720e5053e0c681a9037601ac08e81d9207901ae035811d03b20c8a035c18d02be01ac0818139014237a40e085ab040a02040a741c1837604e4035818d02be058c050811d14aa39243aa82f307c104762ae818d035204720ddc18d0aba06a402583231141053e0af806b044608dc179814f004d06a60dc8138831b12ec407855d02f7012c498411d80962282008c6a90021028631f818d0bf60284301804b129a18f42a9818481430634301804b014216f4479818d0bd2180c0bd80a10c221d243798605023a10242a980dc81430634025863d01410476213832f023906360c685fb009618f44cc418d8bf6180c2aa873a8307235c4ed417b8c0a17ec30b416b8a2241c20b0cfcd04bd053e3aa849c825b00c4152410b802a038c1138f050706137482e40f98a2608c46f38e2281bb012c4ae40c7912a08fc430400380060632017c003005d030e00186c4814b000c32640a380061c7204fc0030ce900460018010813b0fac49f409ba20e1cea049c04b1139020e321813a80fb18ec033c04b12e5018e22286f680c303746dd405f828a29aa021c043191a171465640438b7e1704643403b99f2036c7844019809625c2005cecb1801002603a876d0e2e3a42001c0030206000c2af800900961e0a004c18300861d7401d805f06023f7c7cf8585001201843a580188013010c3a4800319ba1b44364803b0ac6024c0058009013e026c04e85950e661b3c34386af0d8e07a4159843b021604b413d831680c3000c2a780a480bf000c02f85570ef1017e0c1803b00be1fc402588f7114d017e01d8183056a18f43bf404380961e14021878b00be00ec00c800300c213443ca851301f241bc279406180321c140a7405f80c61e1403080190076000c02f848109a21e52031c785007600644da816080c3040c001404380c60064372803b00be010c033807d01461e1c030879480fb019c372807d018e1ed203ec06303a60062033c07d0031010e38284230085018e211801902d6020c03380630e0a39e400c86e50186031e03087868107031c041416b8646000a0b0c0030aba1e520a7c03b00c6019c01588250f1a12b43c740eb870e16b42bd407d8076017c03e8182818f00ec001805f00fa15743da40c38076000c191851d0fb620943da40a580961e52030c06700c23b02041c7050087018c033804280cb08c4063825280871e2c73c878e807704e4001401980961dca001c00300961d9a001c16b0c86012c3b981830006020c00c863b0c8200ec82e808302ee006431d808301260024030806500860bc46b78b83113603ac5bd85731b2218645bb8b610cee2e02021c63502be020c00180190c76190401d80a5015a43144c990c9008502960af80830006006431d864100760294516859f058234aa052c63b0c8200ec1d789a4807708fc02f806700c201941dd8b7f0f26233c11682290076239c5c88b9b19f62e6430f87f10ab61fb200cc08300ce0184052816100320b845c4401981060184033816100ca2dfc11682310f2600ec5c8800300321304320863b09c2137c0a783d31a9e082c5ca829507d20c043d6401981060184033816100ca2dfc11682310f2600ec5c8863b173200646a7864102f500660b0806700c2020c5cc806516fe08b41188793007618ec5c880030c820064061861f07be2e6a0bdc00303ce093412183010f51) (ReplayFast.packedGroup 6 0x190432182e105fa01ee04383fa804b01bc03d823105ea0a7c858897907b60be401290eb1a12026c0d5407b84620bd414f82f912f201ec875809520f103de11c80f30231034604980188057353c068802b01f9034602580f68057350c015405d95be0ddc5f1402b9a9e01740ee8d4f01222b9475a802b03da0fec5e880d1044a2c8c09a844d195103466a78ae501a2035c7b58f4b1ca103466af8d4f01222b9475a802b03da0fec5e8805d18a2049460b8a6b02e203e2015c40f086a353c75a8ae500ba3ab4244802b020a03e402580d081f307740ce822b18a103de6a781e081d72ce42528b3c81a306a41f2813a80bb353c02e80648183055c7f38092817f37a4013892b064203aa033c0671949002e025800a811b024c0bb406380c6006203ec0c1017e2f2a035cc17024a3142033ccab094a30ca014c19b0226019c0cd806b0a2217f419f833d068a00ac31b819d1a9e28e40f980270bce41e4079863b1e720c3435c820317720f9c0148c9480cf00c40cd806700d710b40aa40678a2217f42f3833f067a066c79c8a5b01ee085a015c02b1a9e3dda015c0d1005607bc033855b00960612015c07d00560adc032402b8336012c681802b03ee01ac18f90f9011a0782035c10508e500ae681802b0bba178420789068057066c08283d1063a3ddc693802b1a8633dc0358a0681c711a4263830102d903564778419080503465728f76819f128c27040bd8946357200cc4b9003102e625e8018816312fc00c409b871a006204ac3930031024e0b1801880e3105c00c40259ace02e200ac3df0049002e00a81850416002c038820a802b0054096818500621554111408d8c7a191404640158ab6019a005c1d90c7a056c00a8645027603540af809512ce006400582f905ea055c14b8ae302f5002e00a809512ce006431e864501aa057c13f813b0e6204b4033850d02b6087c862800b02f617d4180814f11d60a340ab82628017005404a8967003218f432280d502be04ec398812d00ce14340ad8f1f0126055c00581a8812b0c94071407183ae08c404a8185002a07644bc90b1108e0f6c77a8db9145201c204ac1d903ae026c24f80948137026c0dc815a81371d7411881d701363f7c083817a812b025400c87050162056c7fc81c10056057c73c81570b3902c64da806711ee15341114095904a01f203fc0db019d01c689e82a880cb012c0f0401d8ac20d7200ac63d002a0074322804b01a9007600a801d01fa06b46da8094803b01fc831801d115a0a1c0d1851f05450076322807f002a18f407f8071052e0bec89f811d02d2019402281cd01623a3c0b28393003902c600a863d01fe01c489f811d02d201140c081ae80e3005431e80ff083223bc2e78065104a02c47d0839480cb403c0b4401580fe403431e804b002a01fc32282ff00ca03e40ad90630446019c0df850b03e204ec29481d90e3e20946718737003101960df804b002a01fc03282ff0e6204b403381d901a2088c038815702c6040c00c40718e6201c400c815b1ad20df40d440718a1a02f41bd81751ad201c40ae82050dd5034600a804b03b201fc06890090179034600a804b037e1cc40968067003203440ab810382be06a4205845681a3012c0ec807f00ca0bec068808502e1037e14f859a81a30064398804b025a019c28687bf0c8a06fc00a807f05fe0a3414b9079050a092c03880d106ae00640f381df045a1cb2068c50d02ba08140cb40158096005403f864500ca076472e8d6f043a172c081407f80960764068801900960bc4032807f02e9034610f823101be012c0ec82f100ca04b4033873102ea01c406881a881bf0bc40328e5d00f901fe11882f104e2191431e807f111e0f743ba40d18a1a0df4600833306a10196142806501a2191431e905281a3191403e80df04960bc4839806580ca0b7406840df81a20c14322830700ca01f40258c0d00fe39dc08e808501160684046814702960f4453d40d180ca01f4322863d0622106413c82711ade0924169825880cb0194025820a80cb019403ec04b03b1019606f806504f21732032c0df0c8a01f403281a101a218f4456824b05da012c096808d0206042a032cc0d032a18f420c80650c8a037c6068d410c7a04b40ca8419052e040c03e808d021707a41a38c9d06ea2c7a03ecc0d01be19148708d41032a18f420c829700fa040e423810b1a9501f6322863d21c23504096814901be01f40f48347193a0dc464f407d811a01f413940df8c8a037c0cf8c0d02060fc4707410384e235bc0e740d583b20236096802b0f7e0234045820b002a137c11390af0ace054c04b408d841606a40158103045a1cc409680670a1a02340e087310032079c206837d1c9e0a3406a408d8822058c0464103841604b439880670a1a08bc01582970206079c06ac0190e6203540ad81a90e121c2c2f9837d0e4e1d8c3128ee70ae108be01581c0822f0c0427a406780ce045a04dc067013508b6033826e81ab019c06a422b80ce0a22111c0670e75082e0338934840b019c38641f180ce447a0f6c0670df507a6033885883cf019c16c41df80ce077a0f0c06711510766033887083af019c3d141c180ce258a0d4c067128105ee033892482bf019c4a9415d80ce287a0adc067133905461788798827305440af4115852e179a083c76b09b5040e2088938812f)) (q (ReplayFast.packedGroup 6 0x267c23883f8810f0c340438cbd06da2cb2043c99f066a0b22005c087001503a60e3800a819f105400540c988da002a063c637001503163bd800a81871ddc00540b9a05e002a05bc2e70015028e68a800a813f125c005409b891e002a042c48b001501f630a800a80e71804005406b8bfa002a033c61b0015014630c800a806b1254005402d844229c2000c00b00060ba40288bcb005a08241078bc7178609540d28d5f000201f401a8d2922362f9c29b85551d4a37ec1d386fc806b00d435686af0ca21b0c0e1855b1b0d018e7e880c680a3000c108802d8016000c30c805c801f0ba4005400d8016000c16f80078016012c01c8003001a001c008800f005a10e402887170de60c0403186190006023c6118be301da3bfc03381270d1631f459d8d6b1efe083c63440678006023c093820916750156049907280a3002c01685ff0072012c00680070022003c21e84f709e2063c26084c500e202ac22d848f00cd00b602586f90072001c008800f0602245c26384f10e321bfc85a400f8016000c23a8050800f002c0068007009600e40018bd7183a01442738123024e049459690e118b10036003804b0072139c001800d027a1c4c08f808f0b2e10f45eb8b2d026a113465e400d801e001c025803909ce0034016843d00aa048c2cb402d8c3a000c5eb8c59197e01ac65e8133011e0504596802d1d1a30dc03983dd019d01ce0748995217d01ae0a28448801b000c26084c5015610f400684ee801f002c00182e900cd001e0058003000e187415f830d05d203da003c00b0072012c003806b001e000c16f800b02ae0bfc273861d061a106448a80930bea13140678d4d0ada1d143ae894508ba1c142ff845b080e12a2007c00b00060ba40478191001611d40ab861d000613dc38b87050c52024c007406b8016000c03182df00cd001e003806380160ba40014007800e018c033c00b009600e4431808f08ea3a5442f81e50e2a19943208ce31f2e21ba031c00b05be000a003c03909ce001c839400f85be0c32003c00b05fe012c01c84e70c3a000c09182e10832001c26280cf17ca309462080e70d4e056427a845f01361a52003c00b0c3a0b84186878109ce05dc0b98ea10bca00640038063001e021444940638832376c19285c880ab0154005405f904e2454008865280ab000c028c2e9011d013665e8c8f18fa2f8c59d8765184500e60258065027500461808914801b002c16f82e900be1124031400780322fa405c4003801600341578003000a044c09c8497091e01ac68e8ca5000e321c12a801100722c8c0a18149182e2f44628863b01ce04240be80c3079232aa01cc00b001a044c0298086801b002c0018005022604e42478007007201340a18149182e2f44628863b00a214dc2fe800d192a0c3468e84d70bca0bbc0334051801604e408980070072123c1b0404d800e000c10d40078016000c00381130272123c24a820d16460dbc64e88d3063a03f47e6403980160f046438039021a325201cc0110006001412a80510272044c03580390146027c32e8261182e050c09f8b2317a2015462840398272044c0c4817f182e04fc62840118272044c06280c902923142001c00b000e044c09c848f04062c8c02680110a6e07e40ff8c87018a18ec1b78bdf193a32b40218daf14be10646558003192900460058203091e021c03c40078016190400381e30432002c09c81130286305c5e880e718ca00e402c814d194a001c0d28051092a01cc79c875b193a149c18d801080e7002c0cd811300b603ac09c848f092a1d3433688d3195a14c464e80a10235001e0028113028e01cc0fb819b00b6001c1aa80b680cf002c0898139092e123c05c86cd00cd01ce0058147040e321c09c8113029231440a18c1717a218ec247814b055e1ce434286870cd21a7c0398b8b11a6053464381390226052462880c90286305c0be806b076e39b469d817304923bbc0c981510db632aa0a6c00b022604e42478d1c8297002c0898139091e01e20a3c00b1646044c09c848f092a021c1b78079193a3ce41a3875b008e1a9209cc00b1a2a32a409c88d306d6327209cc00b0dc2044a08dc139066a1d62089c04b011e01ae03582250016044c0158643023632a4098c47908fe00ca08dc44d0227002c0898c5100d62c8c091811b17a2008c09a8ca90262124431641318016048c4c5411380d62c8c0988bd080d7051c089806b17a1044e005814b0096051c6288113091604ae0c8813a8227002c08981231316052a089c00b0246438c0a5814718a212448a28d5f023e04ac0b8864102261fe42aa87fa8297051c6288ca902662f420a3c00b0c86048c870412d809625fa08ec02b11a610ba08cc2df0015042e320800a81a3130426280d0820f17c42f980dc802f005c8244105898a01c2081c3eb0fe5040626084c51d4a03ea075c63b0015020e080808302060dbc0758b08820733142528c3881070dd41b38082820304041ba8367166d040659e836f199103fe04982f681c725844cd80e3124500a600580291e8503f600585fd14723d0a07cc4a102990196321800b8016019204dc6810201025619884711ecd021e17082fd0d1e066c043809b164634741b38b1f063a0254469409b83360b8417e868f06de0dd464e831d06be347404ac0950776011c089875a812b38bc79c8346810f) (ReplayFast.packedGroup 6 0x339c26a82cb0052357c103824f1ed617dc06580388053005c593887f16522c7430f812c800b00fc0098443001202e47528447089a042c00b8439055e34041ae831900362c7c5788b2715b600f4027818b01ce043c34280a5034a069c0028b190b263f0200dc03f0026012c04d8d011d4a042c6af803b0772018200bc10b001201cc01f8013002e33e472a82970136113402980f103a9005e1ba800280270024009801700a6002a00bc03f1dde002400980170016004c01f8143005a0024039810b0b6200d40258e89005207d441e85b900060f6c00d8297059a02a200dc03f00260024039810b028600b401481f50b720f6c0a4804b1b6609d416780fb053602f400d4029801201cc0148214805b0024039810b0b620cac1018e01224e42cc33987eb09a9005e0048073007e004c00b802d02860cac10190b30ce6045426a8360805b00240058012802f0024009801700160024039803f0026050c1038029a16619cc16581151b3d006e0b98860802f042c00b8b29196637cc1af83270082010c076802c802f00a400b810b007e004c01a88d3163e287408d4017801201cc0318059003601a4009803f0286005c00480731f820b4412082ca80b3018c12480690026016c01f814900b2050c69d8d8500da004c01f814900b2012c44a85af016d01b6004807300da06cc6778d37052e16bc05f81ba80db002403990b30ce60b2c08a8d3880c7004c0148063049e01b203bc04b015101b6036805b007e052402c8143001201cc0858035007205e403b807919de08f4088854280f30024039803f006a0a5c71482cf05a20ee41828add070e34da03bc00900e6042c1368d7d00f20a5c03b4079801201cc13a90ec80c7004c01f814902f2018a01cc34707f600e4001810d1081018e025824710a900e600482af18262f3c5c38e73189d00a60048073007e004c01a804b0016433c10a814300b205240fa852f059e426c0618a0f01120c3c0a885af0515007e43f80a31651006e14b845280271fdc00480730096176405a80130036007c78b40098216002401f844d001200e4004803f00fe3bc409f817300f203f404f80350052018c03d812080f30024090800900f203cc07a80a680ff047c0044029801200fc0148009007e050c53580850e26357c0b8808d010201fc048c00307d6012c433408381ee0c3203dcd1d004603d46e88e1b010602c2031c03f013633cc01180f880730d7c0118120802f005c1b040298286047a00bc0af014100260048065002e10e40148d1d007203f45ef8ea903a61362014c029001100e60048f390053005c21c87f68043012c45340178012005c08580650052005c085806500960084181807b0005008600485111e720724010806b00ca042c025816b1406288c0314033806222aa00bc0090066037400b81d30096228a00bc0090056005c01f809b0a6a271c13481fd015a3daa019c009021601940258555011a229c09d823f0139002601f804b001200e404d810b006603742aa89608067019404b810b0066002401f80390136041c025813b007e11742638091036a34c485a83350e02270c3b19050812300fc22e8091155627041f58116812300fc22e804b066a035c69940338216025c04880650066002401f80390136012c22e894504a206d44a840398096023c032804b027600e404b80c10216002401f845d0096032405d8103123d00e60608097001200fc22e85f5060200e40c880c9100903060328091093600fa048c0c1007e00d404840c180120194060802b007e00d46738360818f019437a40c1807e00d40158009025e2ee204bc0eb012e012c4c4854d0216266a04bc009009603ac4c8408180960202046c04b10dd0026025808d001202062ad88688013042c0328039011a0fac001809d1446012c0408065007202341f5804b0012156c4984009807e042c04e8003148203ac22e804b0126030404b80c7013625140048964812f042c072408d80ca042c01c809d01d600fc22e804b10de02ec49988a713361e7c2fa8301030e02341f180d50c961d1407f85e501a1023602588a710de022c499803f08ba0efc6a5832f012e0dec0468950813b012c1fd809d000502366c5808c81cb076c3094081912a0f344f985a51bba0202064c1050201028e051812c818b21cc180885e814708ec2c688a4807f032401f8003014643ba01fc0c90146234c06283e3007e028c07580e518a60d8477683df083232bc2848cb109da04b2072c0c507c600fc05180eb06ca0d8477684190a120392086c33107ca00ca072c3df07ba328465184e90259035e09d83eb131902de53a816680cf23bc0d0403f80ca00fc67380c901460d8201fc067007e02da020cd1d1dda03ea01fc0eb00ca031403385df007e010406480a30216012c17b82f50452336464580d7033e03940b786a507a20186054800280830c3447784191592226c750874f033d00fe03385db018a0194075803f00820c344778419159216840cf40418226019c2ef80c501920434051810b09760bd417b8cd91de2010410a853f00c101060208550807f019c2ed80c501920434051810b01d6012c3838277042a00fc1b1411380ca028c07780c50216342c87085b2821b028c06487f6821310f449b40878152021a040c08102f103b626184cd0259005e0e48016810f0c340438cc7196e))) (q (q (ReplayFast.packedGroup 5 0x84075806f000a003c13e85830bc6060a007c06500423db400788ad008a08c4075806f000a008c01280df0aca0c9404c4025915a08c40378005004a23bc20c81ab01a63802011c1232162020c033802280430084014804b0ab62282014c04b01d600840028065000604ec09883eb1d2a1c5c38a86f319c6224c44c88ab1f2e2044215402781ca0fea009c3fb0001000e0098003001a170c08e4023801a04a2009c0050056003400a8981002603ac094804b01b1004e032810b001a00ac004801503b6004c12d401f83221b4c74a40038412000a00dc07d0005003e107800280130024006c05100050026001800f001200340028065018e006c0ce8ce701de007c3a081a0803f000c018804b00d60194840810b01d6083c10081d1038a007c5178023064a07ec04c85b6803f0d1c043401b806201940ce808b1e5e352c18f81eb02c10036004800c802f055c1e58092802b003c001400d80060194085800d001e076a006c003001e0034009c06521c10036001800500ca042c007819d0096004c006801502622cec4db81bd00b90056001800f03950036001810b00ca001400780ef1a1603ac00a8131001a11c4404400d801a20e200ac00301d601940338ce701de042c59d86d906de16dc66385191b5e005412e804c8027019400983eb113d004e08588a68017248c180899a8013033c21840058232000e0758065001200140058005000600240fc8a2b04d6004c165901f061d004e004800303f2004c0028219145600fc00b8d9f1c4e0b1c28c86bb089a438a00bc00900e600fc1658057089a1aaa009c009007e0c242228672800b000c01f80050426050c00481f90d1210a480f85ee800b042c6f9810b01220232001c03f0096004c04d810b000a005c6af8df9224a036c0018179011a0fac09d40178216005c025801b002e002456d810b007e004c04d8439055e11342238ea515e22c9c590804f01ce062c08783c90d0e007c07080f104da20f458d8b0d005e2ca200fc0170012004c01f80050136420403984430362009c58f82af08722b6c2268af101ce111c593818b021e1a1433486dd1d4a2c8408580030c923dd401b85630bd62b3c2d8816f003d009e015831d009238bc1408fcc8037023409d883707d62ca40668002800b0014009810b007e026c194835d19f202bc001801b1abe3dac2fb8076803700fc009832919f2000c004844d06ba026c67380b31e2a42cc0db85e3088e042c00b802b1652007c0748367163e37440258027008e05e441b4005807e004c22180170012344c05c80290036001458a40298026042c01f8447089a026c0158009016602bc1e8835307be) (ReplayFast.packedGroup 4 0x22ac02a809500ea0072004c065025500060328003001a0abc09180eb027604c4000818f0012019c09b81db001e266c071898d01922032007c3eb00363302000c13b0322000c098813b024603ac00780011abe05c4009899b12a2005c4994013800600340078131027603ac009400f90de15542ad886b10d200c442a4001800604c409d800d01d60004007801387d6156c27b871519c6004c2aa899100363f7a009c0eb02760fac27b871519c6004c019818c8027000c035813b07d60abc2fa80071a9a188c76b83fb0156161433286130331003e15781231336038c2fa88050982131403880ab00320c345358292801b03ac03280050246248c493885f1126000c09d83eb004e001a000c065009603ac002800d002621cc000830101750006075804b001e199409d800d00260644091819d10e616245e083eb14a20002009c04b0276001400884750212048c09580550c42004c4cd4011800600444aa401382460014025810900aa04ac09d83eb0025007648989428027000c09d84f700be1c5c2278954801b048c00280eb001a019c025813b00420354009861300020fac43740138096004a00dc5c10b7e007a006c003001a04c45ec40138152004a007c065000a012c075800f02120c34091813b003606445dd401b8012339c00d801c801f)) (q (ReplayFast.packedGroup 1 0x12c047804b01d60004002800b00060024032813b01d60004002801108ea042409180c507d613dc38b800d002e001c0ed8172801b1bcc08480110276) (ReplayFast.packedGroup 0 0x10b002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25864 : (runProg 6 (evenMask 217) (s25864,get4 s25864 0) p25864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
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
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h52 h64 h74 h79 h84 h96 h99 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u116 := (R u52 Z2666 52)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s25864 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4768 u22 22) u26 26),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z998 84),Z5723,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2080,Z7222,Z2080,Z2080⟩,(R u121 Z3048 121)⟩,⟨⟨Z288,(R Z5034 u14 14),Z288,Z288⟩,⟨(R u84 Z1215 84),Z5830,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2261,Z7675,Z2261,Z2261⟩,Z3415⟩,⟨⟨(R (R Z463 u14 14) u26 26),(R Z5302 u22 22),(R (R Z463 u14 14) u26 26),(R (R Z463 u14 14) u26 26)⟩,⟨(R u32 Z1560 32),Z6768,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u128 Z2497 128),Z3722⟩,⟨⟨(R u7 Z714 7),(R Z5403 u26 26),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1894,Z6978,Z1894,Z1894⟩,(R (R Z2770 u118 118) u125 125),(R Z4252 u22 22)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4807,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1044 u22 22) u29 29),Z5753,(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2131,Z7267,Z2131,Z2131⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z312 7),(R (R Z5202 u22 22) u26 26),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1282,Z5849,Z1282,Z1282⟩,⟨(R Z2294 u100 100),(R Z7745 u28 28),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3472⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5323 u26 26),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u65 Z1694 65),(R Z6842 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2551 121),Z3776⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5422 u29 29),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1925,Z7035,Z1925,Z1925⟩,Z2855,(R Z4307 u26 26)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,Z5782,Z1103,Z1103⟩,⟨(R Z2214 u35 35),Z7389,(R Z2214 u35 35),(R Z2214 u35 35)⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R u7 Z338 7),(R Z5260 u22 22),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,Z5869,Z1375,Z1375⟩,⟨Z2401,Z7790,Z2401,Z2401⟩,Z3546⟩,⟨⟨Z580,(R Z5371 u26 26),Z580,Z580⟩,⟨Z1756,(R Z6884 u74 74),Z1756,Z1756⟩,(R u99 Z2655 99),Z3837⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z5494,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1977,(R Z7081 u74 74),Z1977,Z1977⟩,(R u52 Z2885 52),(R Z4419 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4938 u14 14) u26 26) u29 29),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),Z5803,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2244 36),Z7482,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3353⟩,⟨⟨(R u71 Z370 71),(R Z5281 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1430,(R Z6744 u74 74),Z1430,Z1430⟩,(R Z2451 u79 79),Z3670⟩,⟨⟨Z632,(R Z5387 u26 26),Z632,Z632⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),Z6905,(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,(R u52 (R Z2688 u20 20) 52),Z3884⟩,⟨⟨Z915,(R Z5567 u29 29),Z915,Z915⟩,⟨(R u71 Z2023 71),(R Z7160 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2961 121),Z4647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4777 u22 22),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1004 84),Z5730,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u57 Z2086 57),Z7234,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3058 121)⟩,⟨⟨Z292,(R Z5040 u14 14),Z292,Z292⟩,⟨(R u84 Z1227 84),Z5835,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2272,(R Z7693 u28 28),Z2272,Z2272⟩,Z3427⟩,⟨⟨Z514,(R Z5309 u22 22),Z514,Z514⟩,⟨Z1594,Z6774,Z1594,Z1594⟩,(R Z2502 u110 110),Z3738⟩,⟨⟨(R u7 Z722 7),(R Z5407 u26 26),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1902,(R Z6995 u28 28),Z1902,Z1902⟩,Z2827,(R Z4272 u26 26)⟩⟩,⟨⟨⟨Z35,(R Z4824 u29 29),Z35,Z35⟩,⟨Z1051,Z5759,Z1051,Z1051⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7322 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u128 Z3243 128)⟩,⟨⟨(R u7 Z317 7),(R (R Z5206 u22 22) u26 26),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1338 u74 74) u122 122),Z5853,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7759 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3495⟩,⟨⟨Z550,(R (R Z5330 u26 26) u29 29),Z550,Z550⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6847 u28 28),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R (R Z2585 u54 54) u58 58),Z3803⟩,⟨⟨(R u1 Z823 1),(R Z5429 u29 29),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7040 u74 74),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2863,Z4343⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4891,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5786,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2222,Z7435,Z2222,Z2222⟩,Z3317⟩,⟨⟨(R u7 Z342 7),(R Z5265 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1386,Z6714,Z1386,Z1386⟩,⟨Z2409,Z7809,Z2409,Z2409⟩,Z3574⟩,⟨⟨Z590,(R Z5375 u26 26),Z590,Z590⟩,⟨(R Z1760 u100 100),(R Z6888 u74 74),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u99 Z2659 99),Z3859⟩,⟨⟨(R u84 Z894 84),Z5508,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1992 7),(R Z7115 u74 74),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2914,Z4543⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4946 u14 14) u26 26),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),Z5811,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2249,Z7557,Z2249,Z2249⟩,Z3373⟩,⟨⟨(R u1 Z392 1),(R Z5286 u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1440 84),Z6750,(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2459,Z3675⟩,⟨⟨(R Z647 u79 79),(R Z5391 u26 26),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u36 Z1831 36),Z6916,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2738,(R (R Z4060 u14 14) u26 26)⟩,⟨⟨(R Z940 u20 20),(R Z5575 u29 29),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2044,Z7176,Z2044,Z2044⟩,Z3018,Z4683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4783 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1013 84),Z5737,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 Z2115 121),(R Z7248 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z296,(R Z5054 u14 14),Z296,Z296⟩,⟨(R u121 Z1268 121),Z5841,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2280,Z7729,Z2280,Z2280⟩,Z3441⟩,⟨⟨Z522,(R (R Z5313 u26 26) u29 29),Z522,Z522⟩,⟨(R (R Z1604 u79 79) u96 96),Z6788,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R u121 Z2535 121),Z3756⟩,⟨⟨(R u32 Z777 32),(R Z5411 u26 26),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1911,Z7003,Z1911,Z1911⟩,Z2839,(R Z4284 u26 26)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4857,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1058,Z5772,Z1058,Z1058⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R Z7354 u28 28),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,(R u128 Z3247 128)⟩,⟨⟨(R u71 Z325 71),(R Z5218 u22 22),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,Z5857,Z1358,Z1358⟩,⟨Z2334,(R Z7765 u28 28),Z2334,Z2334⟩,Z3503⟩,⟨⟨Z557,(R (R Z5334 u26 26) u29 29),Z557,Z557⟩,⟨(R u36 Z1723 36),Z6857,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R (R Z2610 u116 116) u122 122),Z3818⟩,⟨⟨(R u65 Z847 65),Z5467,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1954,(R Z7045 u74 74),Z1954,Z1954⟩,Z2872,(R Z4387 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4901,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,Z5791,Z1129,Z1129⟩,⟨(R u99 Z2230 99),(R Z7448 u28 28),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3325⟩,⟨⟨(R u71 Z362 71),(R Z5270 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1391,Z6725,Z1391,Z1391⟩,⟨Z2426,Z7845,Z2426,Z2426⟩,Z3615⟩,⟨⟨(R Z595 u74 74),(R Z5379 u26 26),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R Z1764 u100 100),(R Z6892 u74 74),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u52 (R u36 Z2669 36) 52),Z3864⟩,⟨⟨(R u84 Z902 84),(R Z5544 u29 29),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z7132 u28 28) u74 74),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u57 Z2940 57),Z4595⟩⟩,⟨⟨⟨Z247,(R (R Z4950 u14 14) u26 26),Z247,Z247⟩,⟨(R u71 Z1169 71),Z5815,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2253 36),(R Z7589 u28 28),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3382⟩,⟨⟨(R u65 Z424 65),(R Z5290 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,(R Z6754 u28 28),Z1487,Z1487⟩,(R (R Z2475 u46 46) u64 64),Z3707⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z5395 u26 26),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z6926,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,(R (R Z2744 u54 54) u61 61),(R Z4104 u14 14)⟩,⟨⟨(R u84 Z945 84),(R Z5582 u29 29),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2059,Z7193,Z2059,Z2059⟩,(R u57 Z3029 57),Z4727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4794 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5744,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u121 Z2123 121),(R Z7253 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u128 Z3116 128)⟩,⟨⟨(R u7 Z306 7),(R (R Z5198 u22 22) u26 26),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),Z5845,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2289 u100 100),(R Z7740 u28 28),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3449⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5319 u26 26),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1659,(R Z6819 u28 28),Z1659,Z1659⟩,(R u121 Z2544 121),Z3760⟩,⟨⟨Z799,(R Z5415 u26 26),Z799,Z799⟩,⟨Z1921,Z7024,Z1921,Z1921⟩,Z2851,(R Z4295 u26 26)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4867,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1070,Z5778,Z1070,Z1070⟩,⟨Z2189,Z7372,Z2189,Z2189⟩,(R Z3263 u125 125)⟩,⟨⟨Z334,(R (R Z5231 u22 22) u29 29),Z334,Z334⟩,⟨Z1368,Z5861,Z1368,Z1368⟩,⟨(R (R Z2344 u110 110) u125 125),Z7772,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3519⟩,⟨⟨(R Z571 u28 28),(R Z5363 u26 26),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1743,Z6869,Z1743,Z1743⟩,(R u52 Z2620 52),Z3824⟩,⟨⟨(R u65 Z854 65),Z5486,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1973 u118 118),(R (R Z7072 u28 28) u74 74),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2876,(R Z4403 u29 29)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4931 u14 14) u22 22),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1139 7),Z5797,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u99 Z2235 99),Z7456,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3337⟩,⟨⟨(R u71 Z366 71),(R Z5275 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1423,(R Z6736 u74 74),Z1423,Z1423⟩,Z2438,Z3653⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5383 u26 26),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u99 Z1808 99),(R Z6897 u74 74),(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u52 Z2677 52),Z3880⟩,⟨⟨(R u84 Z906 84),(R Z5557 u29 29),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2018 71),(R Z7141 u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4623⟩⟩,⟨⟨⟨Z284,(R (R Z4977 u14 14) u29 29),Z284,Z284⟩,⟨(R u71 Z1175 71),Z5820,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2257 36),(R Z7594 u28 28),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3388⟩,⟨⟨(R u65 Z431 65),(R Z5296 u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6760,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2485,Z3713⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z5399 u26 26),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u36 (R Z1840 u35 35) 36),(R Z6961 u28 28),(R u36 (R Z1840 u35 35) 36),(R u36 (R Z1840 u35 35) 36)⟩,Z2764,(R Z4235 u22 22)⟩,⟨⟨(R u84 Z952 84),Z5715,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2076,Z7202,Z2076,Z2076⟩,(R u57 Z3034 57),(R Z4745 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4774 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z999 84),Z5724,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2081 u100 100),Z7223,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z3055 121)⟩,⟨⟨Z289,(R Z5036 u14 14),Z289,Z289⟩,⟨(R u84 Z1220 84),Z5831,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u36 Z2262 36),Z7679,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3422⟩,⟨⟨Z493,(R Z5304 u22 22),Z493,Z493⟩,⟨(R Z1579 u29 29),(R Z6769 u28 28),(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2498,Z3733⟩,⟨⟨(R u7 Z716 7),(R Z5404 u26 26),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1898,Z6979,Z1898,Z1898⟩,(R Z2771 u125 125),(R Z4255 u26 26)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4817 u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1047 u22 22) u29 29),Z5754,(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2136,Z7283,Z2136,Z2136⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z314 7),(R (R Z5203 u22 22) u26 26),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1316,Z5850,Z1316,Z1316⟩,⟨Z2295,(R Z7747 u28 28),Z2295,Z2295⟩,Z3475⟩,⟨⟨Z546,(R Z5324 u26 26),Z546,Z546⟩,⟨(R u65 Z1695 65),(R Z6843 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2556,Z3782⟩,⟨⟨Z811,(R Z5424 u29 29),Z811,Z811⟩,⟨Z1928,(R Z7037 u74 74),Z1928,Z1928⟩,Z2856,(R Z4308 u26 26)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,Z5783,Z1105,Z1105⟩,⟨(R u99 Z2217 99),Z7391,(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨(R u7 Z339 7),(R Z5261 u22 22),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1377,Z5871,Z1377,Z1377⟩,⟨Z2402,Z7791,Z2402,Z2402⟩,Z3547⟩,⟨⟨Z581,(R Z5372 u26 26),Z581,Z581⟩,⟨Z1757,(R Z6885 u74 74),Z1757,Z1757⟩,(R u99 Z2656 99),Z3840⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5496,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u7 Z1981 7),(R Z7090 u74 74),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2888,Z4523⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4942 u14 14) u26 26),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z5804,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2246,(R Z7491 u28 28),Z2246,Z2246⟩,Z3355⟩,⟨⟨Z386,(R Z5282 u22 22),Z386,Z386⟩,⟨(R u84 Z1434 84),(R Z6747 u74 74),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R Z2452 u79 79),Z3671⟩,⟨⟨Z635,(R Z5388 u26 26),Z635,Z635⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6906,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,Z2719,Z3885⟩,⟨⟨Z917,(R Z5570 u29 29),Z917,Z917⟩,⟨Z2030,(R Z7163 u74 74),Z2030,Z2030⟩,(R u121 Z2962 121),Z4659⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4778 u22 22),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1007 84),Z5732,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u57 Z2089 57),Z7240,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3059 121)⟩,⟨⟨Z293,(R Z5044 u14 14),Z293,Z293⟩,⟨(R Z1232 u96 96),Z5836,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2274,(R Z7694 u28 28),Z2274,Z2274⟩,Z3428⟩,⟨⟨Z515,(R Z5310 u22 22),Z515,Z515⟩,⟨(R (R Z1600 u79 79) u96 96),Z6778,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u57 Z2509 57),Z3739⟩,⟨⟨(R u7 Z723 7),(R Z5408 u26 26),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1903,(R Z6996 u28 28),Z1903,Z1903⟩,Z2829,(R Z4275 u26 26)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4825 u29 29),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1053,Z5760,Z1053,Z1053⟩,⟨(R (R Z2162 u46 46) u58 58),Z7338,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u71 Z318 71),(R (R Z5207 u22 22) u26 26),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),Z5854,(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7760 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3498⟩,⟨⟨Z551,(R (R Z5331 u26 26) u29 29),Z551,Z551⟩,⟨(R u65 Z1703 65),Z6848,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2596,Z3805⟩,⟨⟨(R u65 Z840 65),(R Z5430 u29 29),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7041 u74 74),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2864,Z4355⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4892,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5787,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u99 Z2223 99),Z7439,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3318⟩,⟨⟨(R u7 Z343 7),(R Z5266 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1388,Z6715,Z1388,Z1388⟩,⟨Z2411,Z7833,Z2411,Z2411⟩,Z3575⟩,⟨⟨Z591,(R Z5376 u26 26),Z591,Z591⟩,⟨(R Z1761 u100 100),(R Z6889 u74 74),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R Z2661 u116 116),Z3860⟩,⟨⟨Z897,(R Z5535 u29 29),Z897,Z897⟩,⟨(R u7 Z1993 7),(R Z7123 u74 74),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u128 Z2924 128),Z4551⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4947 u14 14) u26 26),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),Z5812,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2250 36),(R Z7568 u28 28),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3375⟩,⟨⟨(R u1 Z398 1),(R Z5287 u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1443 u96 96),Z6751,(R Z1443 u96 96),(R Z1443 u96 96)⟩,Z2461,Z3677⟩,⟨⟨(R Z649 u79 79),(R Z5392 u26 26),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z6919,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4065 u14 14) u29 29)⟩,⟨⟨(R Z941 u20 20),(R Z5576 u29 29),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u36 Z2047 36),Z7177,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u57 Z3019 57),Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4785 u26 26) u29 29),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1017 84),Z5740,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2117 121),(R Z7249 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u128 Z3103 128)⟩,⟨⟨(R u7 Z302 7),(R (R Z5193 u22 22) u26 26),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1270 121),Z5842,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2281,(R Z7733 u28 28),Z2281,Z2281⟩,Z3443⟩,⟨⟨Z523,(R Z5316 u26 26),Z523,Z523⟩,⟨(R Z1605 u79 79),Z6789,(R Z1605 u79 79),(R Z1605 u79 79)⟩,(R u121 Z2538 121),Z3757⟩,⟨⟨(R Z780 u14 14),(R Z5412 u26 26),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1914,Z7010,Z1914,Z1914⟩,Z2847,(R Z4288 u26 26)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1060,Z5773,Z1060,Z1060⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z7357 u28 28),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,Z3255⟩,⟨⟨(R u71 Z326 71),(R Z5220 u22 22),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1362 u28 28),Z5858,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2336,(R Z7767 u28 28),Z2336,Z2336⟩,Z3505⟩,⟨⟨Z559,(R (R Z5337 u26 26) u29 29),Z559,Z559⟩,⟨(R u36 Z1724 36),Z6858,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R (R Z2611 u118 118) u122 122),Z3821⟩,⟨⟨(R u65 Z849 65),Z5475,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1957,(R Z7048 u74 74),Z1957,Z1957⟩,Z2873,(R Z4391 u29 29)⟩⟩,⟨⟨⟨Z141,Z4903,Z141,Z141⟩,⟨(R u7 Z1132 7),Z5793,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 Z2232 99),(R Z7449 u28 28),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3326⟩,⟨⟨(R u71 Z363 71),(R Z5271 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1392,(R Z6731 u74 74),Z1392,Z1392⟩,⟨Z2427,Z7847,Z2427,Z2427⟩,Z3618⟩,⟨⟨(R Z596 u74 74),(R Z5380 u26 26),(R Z596 u74 74),(R Z596 u74 74)⟩,⟨(R u99 Z1802 99),(R Z6893 u74 74),(R u99 Z1802 99),(R u99 Z1802 99)⟩,(R u52 Z2671 52),Z3866⟩,⟨⟨(R u84 Z903 84),(R Z5549 u29 29),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2012 71),(R (R Z7133 u28 28) u74 74),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2941 57),Z4607⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4951 u14 14) u26 26),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u71 Z1171 71),Z5816,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,(R Z7591 u28 28),Z2254,Z2254⟩,Z3384⟩,⟨⟨(R u65 Z427 65),(R Z5291 u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1490,Z6756,Z1490,Z1490⟩,(R (R Z2477 u46 46) u64 64),Z3708⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z5396 u26 26),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u36 Z1836 36),Z6927,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2757,(R (R Z4191 u22 22) u26 26)⟩,⟨⟨(R u84 Z947 84),(R Z5584 u29 29),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2070,Z7197,Z2070,Z2070⟩,(R u57 Z3030 57),(R (R Z4734 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4796 u26 26),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5748,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u121 Z2125 121),(R Z7254 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u7 Z308 7),(R (R Z5199 u22 22) u26 26),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1277 121),Z5846,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2290 u100 100),(R Z7742 u28 28),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3469⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z5320 u26 26),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u1 Z1666 1),(R Z6829 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2547 121),Z3762⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z5416 u26 26),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1922,Z7026,Z1922,Z1922⟩,Z2852,(R Z4300 u26 26)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4869,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1072,Z5779,Z1072,Z1072⟩,⟨Z2196,Z7383,Z2196,Z2196⟩,(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨(R u7 Z335 7),(R (R Z5232 u22 22) u29 29),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1370,Z5864,Z1370,Z1370⟩,⟨(R (R Z2345 u110 110) u125 125),Z7775,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3521⟩,⟨⟨Z577,(R Z5366 u26 26),Z577,Z577⟩,⟨Z1744,Z6874,Z1744,Z1744⟩,Z2626,Z3825⟩,⟨⟨(R u65 Z856 65),Z5487,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7073 u74 74),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2877,(R Z4407 u29 29)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4934 u14 14) u22 22),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1141 7),Z5798,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2238,Z7457,Z2238,Z2238⟩,Z3341⟩,⟨⟨(R u71 Z367 71),(R Z5276 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1424,(R (R Z6738 u28 28) u74 74),Z1424,Z1424⟩,Z2439,Z3661⟩,⟨⟨(R (R Z624 u14 14) u29 29),(R Z5384 u26 26),(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),(R Z6898 u74 74),(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,(R u52 (R u36 Z2678 36) 52),Z3881⟩,⟨⟨Z908,(R Z5560 u29 29),Z908,Z908⟩,⟨(R u71 Z2019 71),(R Z7146 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2955 121),Z4627⟩⟩,⟨⟨⟨Z285,(R (R Z4978 u14 14) u29 29),Z285,Z285⟩,⟨(R (R Z1205 u20 20) u22 22),Z5821,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2258,(R Z7596 u28 28),Z2258,Z2258⟩,Z3390⟩,⟨⟨(R Z436 u74 74),(R Z5298 u22 22),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6763,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u128 Z2488 128),Z3716⟩,⟨⟨(R u7 Z707 7),(R Z5400 u26 26),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1871,(R Z6972 u28 28),Z1871,Z1871⟩,(R (R Z2766 u118 118) u125 125),(R Z4240 u22 22)⟩,⟨⟨Z958,Z5717,Z958,Z958⟩,⟨(R Z2077 u100 100),Z7215,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z3045 121),(R Z4746 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4775 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1001 84),Z5728,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z2082 u100 100),Z7227,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u121 Z3056 121)⟩,⟨⟨Z290,(R Z5037 u14 14),Z290,Z290⟩,⟨(R u84 Z1221 84),Z5832,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2269,Z7686,Z2269,Z2269⟩,Z3424⟩,⟨⟨Z499,(R Z5305 u22 22),Z499,Z499⟩,⟨Z1590,Z6771,Z1590,Z1590⟩,(R u128 Z2499 128),Z3735⟩,⟨⟨(R u7 Z719 7),(R Z5405 u26 26),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1899,(R Z6992 u28 28),Z1899,Z1899⟩,Z2825,(R (R Z4259 u26 26) u29 29)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4818 u29 29),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1049 u29 29),Z5755,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2151,Z7284,Z2151,Z2151⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z315 7),(R (R Z5204 u22 22) u26 26),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5851,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2310,(R Z7754 u28 28),Z2310,Z2310⟩,Z3489⟩,⟨⟨Z547,(R Z5325 u26 26),Z547,Z547⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6844 u28 28),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2560,Z3800⟩,⟨⟨(R u1 Z814 1),(R Z5425 u29 29),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,(R Z7038 u74 74),Z1931,Z1931⟩,Z2858,(R Z4311 u26 26)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4887,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,Z5784,Z1108,Z1108⟩,⟨Z2219,(R Z7413 u28 28),Z2219,Z2219⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u7 Z340 7),(R Z5262 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1378,Z5872,Z1378,Z1378⟩,⟨Z2404,Z7803,Z2404,Z2404⟩,Z3550⟩,⟨⟨Z582,(R Z5373 u26 26),Z582,Z582⟩,⟨Z1758,(R Z6886 u74 74),Z1758,Z1758⟩,Z2657,Z3854⟩,⟨⟨(R u84 Z891 84),Z5498,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1986 7),(R (R Z7097 u28 28) u74 74),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u52 Z2897 52),Z4527⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4943 u14 14) u26 26),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),Z5806,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2247 36),(R Z7526 u28 28),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3357⟩,⟨⟨Z387,(R Z5284 u22 22),Z387,Z387⟩,⟨(R u84 Z1435 84),Z6748,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2453 u79 79),Z3672⟩,⟨⟨Z644,(R Z5389 u26 26),Z644,Z644⟩,⟨(R u36 Z1829 36),(R Z6907 u28 28),(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2731,(R Z3988 u26 26)⟩,⟨⟨Z935,(R Z5571 u29 29),Z935,Z935⟩,⟨(R u36 Z2041 36),(R Z7164 u74 74),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u121 Z2963 121),Z4663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4781 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1008 84),Z5735,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2095 57),Z7243,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3060 121)⟩,⟨⟨Z294,(R Z5045 u14 14),Z294,Z294⟩,⟨Z1235,Z5837,Z1235,Z1235⟩,⟨Z2275,(R Z7696 u28 28),Z2275,Z2275⟩,Z3430⟩,⟨⟨Z518,(R Z5311 u22 22),Z518,Z518⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6783 u28 28),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u57 Z2512 57),Z3752⟩,⟨⟨(R u7 Z725 7),(R Z5409 u26 26),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1905,(R Z6997 u28 28),Z1905,Z1905⟩,Z2830,(R Z4279 u26 26)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4852,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,Z5768,Z1054,Z1054⟩,⟨Z2164,Z7340,Z2164,Z2164⟩,(R u128 Z3245 128)⟩,⟨⟨(R u71 Z321 71),(R Z5213 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),Z5855,(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7762 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3500⟩,⟨⟨Z553,(R (R Z5332 u26 26) u29 29),Z553,Z553⟩,⟨(R u65 Z1704 65),Z6851,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3806⟩,⟨⟨(R u65 Z843 65),Z5456,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7042 u74 74),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2865,Z4359⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4893,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5788,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u99 Z2224 99),Z7443,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3319⟩,⟨⟨(R u7 Z344 7),(R Z5267 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1389,Z6719,Z1389,Z1389⟩,⟨Z2413,Z7834,Z2413,Z2413⟩,Z3610⟩,⟨⟨(R Z593 u74 74),(R Z5377 u26 26),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R Z1762 u100 100),(R Z6890 u74 74),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u52 Z2667 52),Z3861⟩,⟨⟨Z899,(R Z5540 u29 29),Z899,Z899⟩,⟨(R u7 Z1997 7),(R (R Z7128 u28 28) u74 74),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z2927 u116 116) u118 118),Z4579⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4948 u14 14) u26 26),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),Z5813,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2251 36),(R Z7578 u28 28),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3376⟩,⟨⟨(R u1 Z402 1),(R Z5288 u22 22),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1484,Z6752,Z1484,Z1484⟩,Z2463,Z3689⟩,⟨⟨(R Z651 u79 79),(R Z5393 u26 26),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u36 Z1833 36),Z6920,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4067 u14 14) u29 29)⟩,⟨⟨(R Z942 u20 20),(R Z5579 u29 29),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z2048 36),(R Z7178 u28 28),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u57 Z3021 57),Z4691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4790 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5741,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u121 Z2119 121),(R Z7251 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u128 Z3104 128)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5194 u22 22) u26 26) u29 29),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1271 121),Z5843,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2284,(R Z7736 u28 28),Z2284,Z2284⟩,Z3445⟩,⟨⟨Z529,(R Z5317 u26 26),Z529,Z529⟩,⟨(R u32 Z1614 32),(R Z6796 u28 28),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u121 Z2541 121),Z3758⟩,⟨⟨Z795,(R Z5413 u26 26),Z795,Z795⟩,⟨Z1919,Z7022,Z1919,Z1919⟩,Z2848,(R Z4291 u26 26)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1064,Z5776,Z1064,Z1064⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),(R Z7358 u28 28),(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,Z3256⟩,⟨⟨(R u71 Z332 71),(R (R Z5229 u22 22) u29 29),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),Z5859,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2339,Z7770,Z2339,Z2339⟩,Z3506⟩,⟨⟨Z561,(R (R Z5338 u26 26) u29 29),Z561,Z561⟩,⟨(R u36 Z1726 36),Z6859,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3822⟩,⟨⟨(R u65 Z851 65),Z5479,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,(R Z7049 u74 74),Z1963,Z1963⟩,Z2874,(R Z4399 u29 29)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4921 u14 14) u22 22) u26 26),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1135 7),Z5794,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 Z2233 99),(R Z7450 u28 28),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3328⟩,⟨⟨(R u71 Z364 71),(R Z5273 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1393,(R Z6732 u74 74),Z1393,Z1393⟩,Z2428,Z3619⟩,⟨⟨(R Z598 u74 74),(R Z5381 u26 26),(R Z598 u74 74),(R Z598 u74 74)⟩,⟨(R u99 Z1803 99),(R Z6895 u74 74),(R u99 Z1803 99),(R u99 Z1803 99)⟩,(R u52 (R u36 Z2672 36) 52),Z3868⟩,⟨⟨(R u84 Z904 84),(R Z5550 u29 29),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2013 71),(R Z7137 u74 74),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2945 57),Z4611⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z4952 u14 14) u29 29),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1172 71),Z5817,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2255,(R Z7592 u28 28),Z2255,Z2255⟩,Z3385⟩,⟨⟨(R u65 Z428 65),(R Z5292 u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6758,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2478 u46 46) u64 64),Z3710⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5397 u26 26),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6931,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,Z2758,(R Z4224 u22 22)⟩,⟨⟨(R u84 Z948 84),(R Z5586 u29 29),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2071,Z7198,Z2071,Z2071⟩,(R u57 Z3031 57),(R (R Z4735 u14 14) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4797 u26 26),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5750,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u121 Z2126 121),Z7260,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3211⟩,⟨⟨(R u7 Z309 7),(R (R Z5200 u22 22) u26 26),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1279 121),Z5847,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2292 u100 100),(R Z7743 u28 28),(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3470⟩,⟨⟨(R Z543 u67 67),(R Z5321 u26 26),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6839 u28 28),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u121 Z2548 121),Z3763⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R Z5417 u26 26),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1923,Z7027,Z1923,Z1923⟩,Z2853,(R Z4303 u26 26)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4870,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1074,Z5780,Z1074,Z1074⟩,⟨(R Z2210 u35 35),Z7385,(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R u7 Z336 7),(R (R Z5233 u22 22) u29 29),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1372,Z5866,Z1372,Z1372⟩,⟨(R (R Z2346 u110 110) u125 125),Z7787,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3524⟩,⟨⟨Z578,(R Z5367 u26 26),Z578,Z578⟩,⟨Z1746,Z6875,Z1746,Z1746⟩,(R u99 Z2651 99),Z3830⟩,⟨⟨Z859,Z5488,Z859,Z859⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7077 u74 74),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2878,(R Z4411 u29 29)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z4935 u14 14) u22 22),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u7 Z1143 7),Z5799,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,Z7458,Z2242,Z2242⟩,Z3351⟩,⟨⟨(R u71 Z368 71),(R Z5277 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1428 84),(R Z6742 u74 74),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R Z2449 u79 79),Z3663⟩,⟨⟨(R Z625 u29 29),(R Z5385 u26 26),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R Z6900 u74 74),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,(R u52 (R u36 Z2680 36) 52),Z3882⟩,⟨⟨Z909,(R Z5564 u29 29),Z909,Z909⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z7147 u74 74),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u121 Z2956 121),Z4635⟩⟩,⟨⟨⟨Z286,(R Z5008 u14 14),Z286,Z286⟩,⟨(R u84 Z1209 84),Z5825,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u36 Z2259 36),Z7623,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3412⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z5300 u22 22),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R Z1499 u125 125),Z6766,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2489,Z3718⟩,⟨⟨(R u7 Z710 7),(R Z5401 u26 26),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1879,Z6974,Z1879,Z1879⟩,(R (R Z2767 u118 118) u125 125),(R Z4244 u22 22)⟩,⟨⟨(R Z969 u67 67),Z5719,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z2078 u100 100),Z7216,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z3046 121),(R Z4748 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4776 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1002 84),Z5729,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2083,Z7233,Z2083,Z2083⟩,(R u121 Z3057 121)⟩,⟨⟨Z291,(R Z5039 u14 14),Z291,Z291⟩,⟨Z1224,Z5833,Z1224,Z1224⟩,⟨Z2271,(R Z7692 u28 28),Z2271,Z2271⟩,Z3425⟩,⟨⟨Z503,(R Z5308 u22 22),Z503,Z503⟩,⟨Z1592,Z6773,Z1592,Z1592⟩,(R u128 Z2500 128),Z3737⟩,⟨⟨(R u7 Z720 7),(R Z5406 u26 26),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1900,(R Z6993 u28 28),Z1900,Z1900⟩,Z2826,(R Z4271 u26 26)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4819 u29 29),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1050,Z5757,Z1050,Z1050⟩,⟨(R (R Z2157 u46 46) u58 58),Z7304,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u7 Z316 7),(R (R Z5205 u22 22) u26 26),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),Z5852,(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7756 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3491⟩,⟨⟨Z548,(R Z5326 u26 26),Z548,Z548⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6845 u28 28),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u52 Z2576 52),Z3801⟩,⟨⟨(R u1 Z817 1),(R Z5426 u29 29),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1937,(R Z7039 u74 74),Z1937,Z1937⟩,Z2862,Z4327⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4888,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1123 u94 94),Z5785,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u99 Z2220 99),(R Z7434 u28 28),(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R u128 (R Z3315 u96 96) 128)⟩,⟨⟨(R u7 Z341 7),(R Z5263 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1379,(R Z6713 u74 74),Z1379,Z1379⟩,⟨Z2407,Z7808,Z2407,Z2407⟩,Z3551⟩,⟨⟨Z589,(R Z5374 u26 26),Z589,Z589⟩,⟨(R Z1759 u100 100),(R Z6887 u74 74),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u99 Z2658 99),Z3858⟩,⟨⟨(R u84 Z892 84),Z5505,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1987 7),(R Z7102 u74 74),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u128 Z2912 128),Z4539⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4945 u14 14) u26 26),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),Z5810,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2248,(R Z7527 u28 28),Z2248,Z2248⟩,Z3372⟩,⟨⟨(R u1 Z389 1),(R Z5285 u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1436,Z6749,Z1436,Z1436⟩,Z2454,Z3674⟩,⟨⟨(R Z646 u79 79),(R Z5390 u26 26),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6911,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,Z2735,(R (R Z4059 u14 14) u26 26)⟩,⟨⟨(R Z938 u20 20),(R Z5574 u29 29),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z2042 36),(R Z7166 u74 74),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4782 u22 22),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1010 84),Z5736,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2112 121),Z7244,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3071⟩,⟨⟨Z295,(R Z5046 u14 14),Z295,Z295⟩,⟨(R u121 Z1265 121),Z5840,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2278,Z7723,Z2278,Z2278⟩,Z3437⟩,⟨⟨Z519,(R Z5312 u22 22),Z519,Z519⟩,⟨(R (R Z1603 u79 79) u96 96),Z6784,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u57 Z2518 57),Z3754⟩,⟨⟨Z758,(R Z5410 u26 26),Z758,Z758⟩,⟨Z1909,Z7001,Z1909,Z1909⟩,Z2836,(R Z4283 u26 26)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4856,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1056,Z5770,Z1056,Z1056⟩,⟨(R (R Z2183 u110 110) u122 122),Z7348,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u71 Z322 71),(R Z5216 u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,Z5856,Z1341,Z1341⟩,⟨Z2332,(R Z7763 u28 28),Z2332,Z2332⟩,Z3501⟩,⟨⟨Z555,(R (R Z5333 u26 26) u29 29),Z555,Z555⟩,⟨Z1712,Z6852,Z1712,Z1712⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3808⟩,⟨⟨(R u65 Z845 65),Z5462,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1951,(R (R Z7043 u28 28) u74 74),Z1951,Z1951⟩,Z2866,(R Z4379 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4899,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5790,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u99 Z2226 99),(R Z7445 u28 28),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3323⟩,⟨⟨(R u71 Z361 71),(R Z5269 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1390,(R Z6721 u28 28),Z1390,Z1390⟩,⟨Z2423,Z7843,Z2423,Z2423⟩,Z3613⟩,⟨⟨(R Z594 u74 74),(R Z5378 u26 26),(R Z594 u74 74),(R Z594 u74 74)⟩,⟨Z1763,(R (R Z6891 u28 28) u74 74),Z1763,Z1763⟩,(R u52 Z2668 52),Z3863⟩,⟨⟨(R u84 Z901 84),(R Z5541 u29 29),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2007 71),(R (R Z7129 u28 28) u74 74),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2939 57),Z4587⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4949 u14 14) u26 26),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),Z5814,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2252,(R Z7588 u28 28),Z2252,Z2252⟩,Z3378⟩,⟨⟨(R u1 Z405 1),(R Z5289 u22 22),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1485,Z6753,Z1485,Z1485⟩,Z2472,Z3696⟩,⟨⟨Z680,(R Z5394 u26 26),Z680,Z680⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6921,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,(R (R Z2743 u54 54) u61 61),(R Z4100 u14 14)⟩,⟨⟨Z943,(R Z5580 u29 29),Z943,Z943⟩,⟨Z2054,(R Z7192 u28 28),Z2054,Z2054⟩,(R u57 Z3022 57),Z4711⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4793 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5742,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2121 121),(R Z7252 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3107⟩,⟨⟨(R u7 Z305 7),(R (R Z5197 u22 22) u26 26),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1274 121),Z5844,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2287,(R Z7737 u28 28),Z2287,Z2287⟩,Z3446⟩,⟨⟨Z535,(R Z5318 u26 26),Z535,Z535⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z6808 u28 28),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,(R u121 Z2542 121),Z3759⟩,⟨⟨Z797,(R Z5414 u26 26),Z797,Z797⟩,⟨Z1920,Z7023,Z1920,Z1920⟩,Z2850,(R Z4292 u26 26)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1067,Z5777,Z1067,Z1067⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),Z7365,(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,Z3257⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z5230 u22 22) u29 29),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R Z1366 u28 28),Z5860,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7771,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3517⟩,⟨⟨Z564,(R (R Z5339 u26 26) u29 29),Z564,Z564⟩,⟨Z1729,Z6860,Z1729,Z1729⟩,Z2613,Z3823⟩,⟨⟨(R u65 Z853 65),Z5480,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7052 u74 74),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2875,(R Z4400 u29 29)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R Z4923 u14 14) u22 22) u29 29),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1137 7),Z5796,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2234,Z7453,Z2234,Z2234⟩,Z3333⟩,⟨⟨(R u71 Z365 71),(R Z5274 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1422 84),(R Z6733 u74 74),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2433,Z3620⟩,⟨⟨Z599,(R Z5382 u26 26),Z599,Z599⟩,⟨(R u99 Z1805 99),(R Z6896 u74 74),(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u52 (R u36 Z2674 36) 52),Z3875⟩,⟨⟨(R u84 Z905 84),(R Z5552 u29 29),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7140 u74 74),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u57 Z2947 57),Z4619⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z4972 u14 14) u29 29),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u71 Z1174 71),Z5818,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2256 36),(R Z7593 u28 28),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3386⟩,⟨⟨(R u65 Z430 65),(R Z5294 u22 22),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6759,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2480 u46 46) u64 64),Z3712⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R Z5398 u26 26),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6934,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,Z2761,(R Z4228 u22 22)⟩,⟨⟨(R u84 Z950 84),Z5714,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2072,Z7199,Z2072,Z2072⟩,(R u57 Z3033 57),(R (R Z4737 u14 14) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4799 u29 29),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z5752,Z1023,Z1023⟩,⟨(R u121 Z2128 121),Z7262,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3231⟩,⟨⟨(R u7 Z310 7),(R (R Z5201 u22 22) u26 26),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1280 121),Z5848,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2293 u100 100),(R Z7744 u28 28),(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3471⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z5322 u26 26),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u65 Z1692 65),(R Z6840 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2550 121),Z3775⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5421 u29 29),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1924,Z7028,Z1924,Z1924⟩,Z2854,(R Z4304 u26 26)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4874,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1075,Z5781,Z1075,Z1075⟩,⟨Z2212,Z7388,Z2212,Z2212⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R u7 Z337 7),(R Z5258 u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1373,Z5868,Z1373,Z1373⟩,⟨(R Z2347 u125 125),Z7788,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3545⟩,⟨⟨Z579,(R Z5370 u26 26),Z579,Z579⟩,⟨Z1755,Z6882,Z1755,Z1755⟩,Z2652,Z3835⟩,⟨⟨Z864,Z5492,Z864,Z864⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7078 u74 74),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u52 Z2884 52),(R Z4416 u29 29)⟩⟩,⟨⟨⟨Z194,(R (R Z4937 u14 14) u26 26),Z194,Z194⟩,⟨(R u7 Z1145 7),Z5800,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2243,Z7474,Z2243,Z2243⟩,Z3352⟩,⟨⟨(R u71 Z369 71),(R Z5279 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1429 84),(R Z6743 u74 74),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2450 u79 79),Z3665⟩,⟨⟨Z631,(R Z5386 u26 26),Z631,Z631⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),Z6904,(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,(R u52 (R u36 Z2683 36) 52),Z3883⟩,⟨⟨Z910,(R Z5566 u29 29),Z910,Z910⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z7158 u74 74),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u121 Z2957 121),Z4639⟩⟩,⟨⟨⟨Z287,(R Z5027 u14 14),Z287,Z287⟩,⟨Z1212,Z5827,Z1212,Z1212⟩,⟨(R u36 Z2260 36),(R Z7649 u28 28),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3413⟩,⟨⟨(R Z462 u14 14),(R Z5301 u22 22),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1553,Z6767,Z1553,Z1553⟩,(R u128 Z2490 128),Z3719⟩,⟨⟨(R u7 Z713 7),(R Z5402 u26 26),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1893,Z6976,Z1893,Z1893⟩,(R (R Z2769 u118 118) u125 125),(R Z4251 u22 22)⟩,⟨⟨(R u84 Z997 84),Z5722,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2079 u100 100),(R Z7217 u28 28),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 Z3047 121),(R Z4749 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25864 ok25864)
