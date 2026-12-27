import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s40170 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162395) (lf 7453277314084833198088) (lf 90117)) (node (lf 2617548835) (lf 1116991672963498036) (lf 2617548835) (lf 2617548835)) (node (lf 4362575925) (lf 7896026211044618059816) (lf 4362575925) (lf 4362575925)) (node (lf 16711885013) (lf 8634031095177303195712) (lf 16711885013) (lf 16711885013))) (node (node (lf 1155211) (lf 3440973) (lf 6051225692985136201750) (lf 1155211)) (node (lf 2751782921) (lf 105559827677195) (lf 2751782921) (lf 2751782921)) (node (lf 954875284410613892) (lf 864785693166534700) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1013431976714764496) (lf 9150539935839179931724) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1543675923) (lf 3539325) (lf 7969885243834116915238) (lf 1543675923)) (node (lf 1433647) (lf 981902372551442443) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 8265096207105371308084) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175161575) (lf 134704134053968) (lf 16175161575) (lf 16175161575))) (node (node (lf 85232590831888008332066826) (lf 819749693805658123) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3557072917) (lf 6862963500321660567580) (lf 3557072917) (lf 3557072917)) (node (lf 14698602707) (lf 963870382527004726) (lf 14698602707) (lf 14698602707)) (node (lf 2040055) (lf 1103486373316771876) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1597579) (lf 3162407) (lf 5682272791614206427148) (lf 1597579)) (node (lf 1351717) (lf 100062269456395) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 1008898681950765096) (lf 12953575611) (lf 12953575611)) (node (lf 122610245001371) (lf 1053947873035321408) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 112711552835717) (lf 3277145) (lf 7969876227838769135638) (lf 112711552835717)) (node (lf 92919873962120) (lf 123151745351691) (lf 92919873962120) (lf 92919873962120)) (node (lf 1035945575865442438) (lf 9150548925446248644652) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1892455) (lf 8634058127770183745620) (lf 1892455) (lf 1892455))) (node (node (lf 10182836931262867980292) (lf 954848892238331932) (lf 7453340386469849055280) (lf 10182836931262867980292)) (node (lf 1564847) (lf 1053962166686400523) (lf 1564847) (lf 1564847)) (node (lf 14027448523) (lf 8634085131775761973300) (lf 14027448523) (lf 14027448523)) (node (lf 1080992568866095278) (lf 1103464381473275916) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 33537051025429) (lf 1008900883859898412) (lf 33537051025429) (lf 33537051025429)) (node (lf 7986405415) (lf 7896026204447548293148) (lf 7986405415) (lf 7986405415)) (node (lf 9003002018649834406084) (lf 9150620988537844842550) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007723) (lf 1103496269055787046) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10000343173) (lf 3244337) (lf 7969759128750899150860) (lf 10000343173)) (node (lf 810742502202319010) (lf 102263910105146) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12953567408) (lf 1116985074618499112) (lf 12953567408) (lf 12953567408)) (node (lf 8265136760400524181660) (lf 1035944469373550664) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1187975) (lf 3375461) (lf 7969759136447480545306) (lf 1187975)) (node (lf 8633859947400709554314) (lf 136348770959432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166948361) (lf 819754094939258932) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912811049) (lf 1035945568885309526) (lf 6912811049) (lf 6912811049))) (node (node (lf 117110136348821) (lf 774711497837576203) (lf 7969930297422576746566) (lf 117110136348821)) (node (lf 132503030833321) (lf 1117015861950873696) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192781) (lf 9150422830154240180278) (lf 62128917192781) (lf 62128917192781)) (node (lf 1007699) (lf 1103500665357533196) (lf 1007699) (lf 1007699))) (node (node (lf 6375596059) (lf 864790088797028363) (lf 6375596059) (lf 6375596059)) (node (lf 4362510377) (lf 1008892084880998428) (lf 4362510377) (lf 4362510377)) (node (lf 122610110881991) (lf 9150503897146556252218) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293443) (lf 1103500668712976446) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1368199) (lf 3522875) (lf 7969687075554907602964) (lf 1368199)) (node (lf 127005875314855) (lf 1116994970222805003) (lf 127005875314855) (lf 127005875314855)) (node (lf 46734143692867) (lf 819749695013699628) (lf 46734143692867) (lf 46734143692867)) (node (lf 14967038159) (lf 123152013983816) (lf 14967038159) (lf 14967038159))) (node (node (lf 3288473613) (lf 3482023) (lf 7453367401470543560740) (lf 3288473613)) (node (lf 11068316684945203691532) (lf 963886874261880843) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8634004080183119200394) (lf 8633941016587685855284) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630370142498668586) (lf 1035951066443448416) (lf 1630370142498668586) (lf 1630370142498668586))) (node (node (lf 10134659209) (lf 981877086803935272) (lf 10134659209) (lf 10134659209)) (node (lf 3557187619) (lf 1080990363735162982) (lf 3557187619) (lf 3557187619)) (node (lf 1080978823360118928) (lf 1008906378532159542) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1108019663920054450) (lf 1103489670912180246) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 15100797085) (lf 1008905281637974068) (lf 15100797085) (lf 15100797085)) (node (lf 94905178124558541550600218) (lf 9150620974244193681436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287348809) (lf 918839882200711232) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162383) (lf 6272523563778688778248) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3293467) (lf 7453367386077380771848) (lf 286739)) (node (lf 6644097059) (lf 864791193341919286) (lf 6644097059) (lf 6644097059)) (node (lf 4094074909) (lf 9150404808059149271080) (lf 4094074909) (lf 4094074909)) (node (lf 52232909840411) (lf 8634040102376557953088) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1155085) (lf 3178833) (lf 8191048005539336503318) (lf 1155085)) (node (lf 2751766537) (lf 1053947873035026443) (lf 2751766537) (lf 2751766537)) (node (lf 56630687899719) (lf 954857684640268332) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181492323) (lf 9150593979034708475980) (lf 7181492323) (lf 7181492323))) (node (node (lf 10403094675) (lf 756690508365234204) (lf 8191264187117543702566) (lf 10403094675)) (node (lf 3154468903) (lf 117654455762955) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323533) (lf 8855392017465150701620) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974503) (lf 1103464381204840456) (lf 1974503) (lf 1974503))) (node (node (lf 102814874558611) (lf 864785690750451723) (lf 102814874558611) (lf 102814874558611)) (node (lf 134152566751396) (lf 6715425576528734748700) (lf 134152566751396) (lf 134152566751396)) (node (lf 14698569875) (lf 8634058111277509328950) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 1103492970386636836) (lf 2023655) (lf 2023655)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 6272586616372495335436) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 1035927979182309430) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575583) (lf 1116985074618269736) (lf 12953575583) (lf 12953575583)) (node (lf 990912328639266970) (lf 9150639008433912496192) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 7527046280383705464964) (lf 3440987) (lf 7969903249436533407766) (lf 7527046280383705464964)) (node (lf 32438747504683) (lf 6711476235) (lf 32438747504683) (lf 32438747504683)) (node (lf 4899528773) (lf 1080958476085919788) (lf 4899528773) (lf 4899528773)) (node (lf 127008828350631) (lf 8855446078252865290324) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12147925139) (lf 1008892087766876188) (lf 7674755358550294872112) (lf 12147925139)) (node (lf 62126769446957) (lf 1117012562409111563) (lf 62126769446957) (lf 62126769446957)) (node (lf 13893198023) (lf 1053941275965554740) (lf 13893198023) (lf 13893198023)) (node (lf 16175177937) (lf 1103473177566429196) (lf 16175177937) (lf 16175177937))) (node (node (lf 1279055281468375052) (lf 1053936877918584843) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 855784546461073558) (lf 7084387479601361141788) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9003002018649834291348) (lf 8265006138411358617658) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007277) (lf 909820591069544490) (lf 2007277) (lf 2007277)))) (node (node (node (lf 11074117765) (lf 3506485) (lf 7969849200743446724620) (lf 11074117765)) (node (lf 810742502202318980) (lf 981886982677020730) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 97322144410151951708749891) (lf 9150666016837537234984) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 52232909938767) (lf 1008923970718318664) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1302667) (lf 3539301) (lf 7969849208440028119066) (lf 1302667)) (node (lf 1417261) (lf 1008918476045942860) (lf 1417261) (lf 1417261)) (node (lf 5436416009) (lf 9150404814656219037748) (lf 5436416009) (lf 5436416009)) (node (lf 8121000009) (lf 9150621006130030886998) (lf 8121000009) (lf 8121000009))) (node (node (lf 10256632915856606773254) (lf 819747500218302504) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106114751733905) (lf 126453166162020) (lf 106114751733905) (lf 106114751733905)) (node (lf 101553901283135817486237712) (lf 7896071254737473241142) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 1103475377126588436) (lf 679987) (lf 679987))) (node (node (lf 1302683) (lf 98965375221812) (lf 1302683) (lf 1302683)) (node (lf 1405158271735988264) (lf 1080949679992668188) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 135804250415255) (lf 981886980059775034) (lf 135804250415255) (lf 135804250415255)) (node (lf 3383707) (lf 1103500669115629636) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205138888510980100) (lf 3277119) (lf 7674584206371291693076) (lf 9740205138888510980100)) (node (lf 8486322021408760414342) (lf 105562444988480) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412161093) (lf 819749696892747820) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018385) (lf 1117015860944044104) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5436219409) (lf 3506547) (lf 7969903257133114802212) (lf 5436219409)) (node (lf 130304007577771) (lf 1008922873824018516) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 954862082686779444) (lf 1679437) (lf 1679437)) (node (lf 130307900137643) (lf 9150621011627589025888) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14563860617) (lf 92365687947275) (lf 14563860617) (lf 14563860617)) (node (lf 12550840499) (lf 1080992560946429963) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 1116992771199664182) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 1103500666028621846) (lf 958549) (lf 958549))) (node (node (lf 1286289) (lf 98965375451188) (lf 1286289) (lf 1286289)) (node (lf 105015911276699) (lf 6715425583125804515368) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769429) (lf 1008911876090298432) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293455) (lf 7453160220494521352200) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 7674737322161552801800) (lf 1204357)) (node (lf 12013838499) (lf 954863185621057590) (lf 12013838499) (lf 12013838499)) (node (lf 35738356244527) (lf 9150422822457658785832) (lf 35738356244527) (lf 35738356244527)) (node (lf 12765696389844702937114) (lf 8634058116775067467840) (lf 12765696389844702937114) (lf 12765696389844702937114))) (node (node (lf 81000833945388945089052676) (lf 3391829) (lf 7674611229068567592982) (lf 81000833945388945089052676)) (node (lf 335881) (lf 1116998269764829248) (lf 335881) (lf 335881)) (node (lf 98531217785703672605851654) (lf 1035922479140896812) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 9150621000632472748108) (lf 15504007363) (lf 15504007363))) (node (node (lf 12013723795) (lf 810733703893778460) (lf 7453367404769078444074) (lf 12013723795)) (node (lf 11879702695) (lf 1117010364392734806) (lf 11879702695) (lf 11879702695)) (node (lf 8707800064226900869260) (lf 8486466143189543338036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974447) (lf 1103478674856214536) (lf 1974447) (lf 1974447))) (node (node (lf 120409073868947) (lf 918828891312324652) (lf 120409073868947) (lf 120409073868947)) (node (lf 1499191) (lf 810733701544968220) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 8634085132875273601078) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 1103500666968145956) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483101701) (lf 3260715) (lf 7969687071156861091852) (lf 2483101701)) (node (lf 95119098552483) (lf 1116992772206690358) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819325087) (lf 954855486690852904) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 112156897542216) (lf 14832853197) (lf 14832853197))) (node (node (lf 253969) (lf 3162463) (lf 7453232287984164061210) (lf 253969)) (node (lf 90068884532267570048622602) (lf 128649974579211) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535120453641) (lf 9150666019036560490540) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121016421) (lf 1080980466318475348) (lf 8121016421) (lf 8121016421))) (node (node (lf 10537312389) (lf 1035913685531148316) (lf 7674755366246876266558) (lf 10537312389)) (node (lf 97318524526761) (lf 123154631262304) (lf 97318524526761) (lf 97318524526761)) (node (lf 1695943) (lf 8855473082258443518004) (lf 1695943) (lf 1695943)) (node (lf 132506990543024) (lf 1103486371706159116) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10537312397) (lf 1116987273641295883) (lf 10537312397) (lf 10537312397)) (node (lf 1107989974220062870) (lf 864776895194464284) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232775721031) (lf 963872580610621498) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023647) (lf 1103500667370799146) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221798021) (lf 3178809) (lf 8191237151226128269324) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 102261292744715) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15235326147) (lf 7527082324569524437036) (lf 15235326147) (lf 15235326147)) (node (lf 15101321435) (lf 1080981565829988424) (lf 15101321435) (lf 15101321435))) (node (node (lf 1433735) (lf 3391851) (lf 7674755346455666966554) (lf 1433735)) (node (lf 33538124898341) (lf 1053954470104891403) (lf 33538124898341) (lf 33538124898341)) (node (lf 113813212455107) (lf 864790089333997620) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121098281) (lf 9150593986731289870426) (lf 8121098281) (lf 8121098281))) (node (node (lf 12282159251) (lf 864783496492089384) (lf 12282159251) (lf 12282159251)) (node (lf 7084346957107568115856) (lf 131948912345099) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 132505178595533) (lf 8486367065097252634678) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007251) (lf 1103492969312894996) (lf 2007251) (lf 2007251))) (node (node (lf 10671579287) (lf 954862082686615563) (lf 10671579287) (lf 10671579287)) (node (lf 1531963) (lf 963856088875843612) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 9150593969139103825978) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260681) (lf 936857582399258694) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11342520453) (lf 3522881) (lf 7969759133148945661972) (lf 11342520453)) (node (lf 26940786663461) (lf 963875882433953856) (lf 26940786663461) (lf 26940786663461)) (node (lf 55531042021381) (lf 837764093523214380) (lf 55531042021381) (lf 55531042021381)) (node (lf 1585320401457315920) (lf 136347495727176) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 14026940557) (lf 3187075) (lf 7453277330577507614758) (lf 14026940557)) (node (lf 130304007577765) (lf 116557561495636) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 98962757976116) (lf 44535388872717) (lf 44535388872717)) (node (lf 1062978719843958954) (lf 1080990361923141732) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1777801) (lf 1035920282600914984) (lf 1777801) (lf 1777801)) (node (lf 12282388643) (lf 1117021359777448042) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 9150503894947532996662) (lf 6107619411) (lf 6107619411)) (node (lf 2007221) (lf 855768599447978010) (lf 2007221) (lf 2007221))) (node (node (lf 15100780689) (lf 1053941277911760948) (lf 15100780689) (lf 15100780689)) (node (lf 104466155454618) (lf 7896017203845363302440) (lf 104466155454618) (lf 104466155454618)) (node (lf 12691900403601495457864) (lf 1080969471201968192) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3277077) (lf 7453178234893030866952) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 8191264170624869285896) (lf 1335431)) (node (lf 15235080355) (lf 981884783653765174) (lf 15235080355) (lf 15235080355)) (node (lf 11732417495893667069982) (lf 864783494143279144) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610379350171) (lf 8634085138372831739968) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 112710479126669) (lf 3539285) (lf 7453340372176197894166) (lf 112710479126669)) (node (lf 97318121808009) (lf 116553870278667) (lf 97318121808009) (lf 97318121808009)) (node (lf 127008023109831) (lf 8486421102795223040044) (lf 127008023109831) (lf 127008023109831)) (node (lf 1053968771877191842) (lf 963886875201421396) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 1220629) (lf 864776899422322716) (lf 7674737340853250474026) (lf 1220629)) (node (lf 12819226795) (lf 1008926172627337306) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 981883681524891700) (lf 1695823) (lf 1695823)) (node (lf 1925327) (lf 1103492968507588616) (lf 1925327) (lf 1925327))) (node (node (lf 8043618171440365453450) (lf 963864887586111532) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228309031) (lf 9150395794262824747036) (lf 4228309031) (lf 4228309031)) (node (lf 12544308436063486509076) (lf 1053942375477182518) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 991351) (lf 1103489671985922086) (lf 991351) (lf 991351)))) (node (node (node (lf 4630618117) (lf 3506477) (lf 7231889365801174908940) (lf 4630618117)) (node (lf 95119098552453) (lf 864793387331960843) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 9150566937645734903848) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 1117004865827602504) (lf 15101304989) (lf 15101304989))) (node (node (lf 385055) (lf 3440993) (lf 7231889373497756303386) (lf 385055)) (node (lf 102815948431523) (lf 131950724382792) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852101) (lf 7822239241346715402292) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584145481) (lf 9150639019429028773972) (lf 7584145481) (lf 7584145481))) (node (node (lf 14295408773) (lf 1080949681804935196) (lf 7674755369545411149892) (lf 14295408773)) (node (lf 132503030849705) (lf 1053965465221333003) (lf 132503030849705) (lf 132503030849705)) (node (lf 62127843434573) (lf 9150666023434607001652) (lf 62127843434573) (lf 62127843434573)) (node (lf 958515) (lf 1103492968776024076) (lf 958515) (lf 958515))) (node (node (lf 990878240020267148) (lf 819754097556504628) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8120623157) (lf 8633941003393546321948) (lf 8120623157) (lf 8120623157)) (node (lf 103367511432038939215151174) (lf 1035930175722291258) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16510599358) (lf 1103503966308384816) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 319495) (lf 3359035) (lf 6272568606372032331796) (lf 319495)) (node (lf 100616656707747) (lf 1053944574500093963) (lf 100616656707747) (lf 100616656707747)) (node (lf 14161633475) (lf 8633886968994110799916) (lf 14161633475) (lf 14161633475)) (node (lf 15101321375) (lf 1035947767908483144) (lf 15101321375) (lf 15101321375))) (node (node (lf 1695919) (lf 3539307) (lf 7453250307880231714852) (lf 1695919)) (node (lf 33538393350157) (lf 1117004866834595916) (lf 33538393350157) (lf 33538393350157)) (node (lf 129207314784459) (lf 8043645206227906461748) (lf 129207314784459) (lf 129207314784459)) (node (lf 13282196226605524254760) (lf 1117012562409193562) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 14429905047) (lf 92368305455144) (lf 14429905047) (lf 14429905047)) (node (lf 8855301943827363070096) (lf 136348770959460) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 132505178579089) (lf 918834384642572342) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 1103472078725873686) (lf 2023603) (lf 2023603))) (node (node (lf 14966579351) (lf 963869285632622644) (lf 14966579351) (lf 14966579351)) (node (lf 34638576050203) (lf 1035913683048103964) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777753) (lf 1116994970223149114) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 1103496271471706186) (lf 3195149) (lf 3195149)))) (node (node (node (lf 106507) (lf 3162439) (lf 7453367392674450538516) (lf 106507)) (node (lf 3288670247) (lf 1008911878707740736) (lf 3288670247) (lf 3288670247)) (node (lf 116561924366530) (lf 7527136367765052981292) (lf 116561924366530) (lf 116561924366530)) (node (lf 15101321425) (lf 1080992560946430024) (lf 15101321425) (lf 15101321425))) (node (node (lf 1450129) (lf 3416479) (lf 7453367402570055188518) (lf 1450129)) (node (lf 1062946280693907620) (lf 1053958870366240852) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1495239061920055308) (lf 1116991671688036404) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175177933) (lf 1117024657037197412) (lf 16175177933) (lf 16175177933))) (node (node (lf 50031738724379) (lf 1116985074618007563) (lf 50031738724379) (lf 50031738724379)) (node (lf 6863008549520194945170) (lf 756690504137375772) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430150867) (lf 8634031089679745056822) (lf 14430150867) (lf 14430150867)) (node (lf 8121147447) (lf 909811795379175450) (lf 8121147447) (lf 8121147447))) (node (node (lf 1843393) (lf 1080962874132037643) (lf 1843393) (lf 1843393)) (node (lf 4362575931) (lf 9150395800859894513704) (lf 4362575931) (lf 4362575931)) (node (lf 15101272279) (lf 9150503900445091135552) (lf 15101272279) (lf 15101272279)) (node (lf 3227927) (lf 6494001586253917896712) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 155653) (lf 3195163) (lf 7453340364479616499720) (lf 155653)) (node (lf 2885984291) (lf 837769595577647158) (lf 2885984291) (lf 2885984291)) (node (lf 4362575917) (lf 819747497869492264) (lf 4362575917) (lf 4362575917)) (node (lf 16711950553) (lf 8855392024062220468288) (lf 16711950553) (lf 16711950553))) (node (node (lf 1269899) (lf 3457357) (lf 6125012669280108625942) (lf 1269899)) (node (lf 26940786647049) (lf 105562445217856) (lf 26940786647049) (lf 26940786647049)) (node (lf 116561924366468) (lf 8633941012189639344172) (lf 116561924366468) (lf 116561924366468)) (node (lf 1859683) (lf 9150548943038434689100) (lf 1859683) (lf 1859683))) (node (node (lf 1812111379) (lf 3383707) (lf 8191246172719034187814) (lf 1812111379)) (node (lf 3288719403) (lf 1008923973335646294) (lf 3288719403) (lf 3288719403)) (node (lf 121510062301381) (lf 954862083760619572) (lf 121510062301381) (lf 121510062301381)) (node (lf 1974507) (lf 134704670924888) (lf 1974507) (lf 1974507))) (node (node (lf 85232590957988797898440714) (lf 819749699509993516) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33538661720085) (lf 7084324429206577840156) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 9150548930943806783542) (lf 14430134467) (lf 14430134467)) (node (lf 16712130791) (lf 1103489671851704356) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1335443) (lf 3211559) (lf 6272568601973985820684) (lf 1335443)) (node (lf 29140078370853) (lf 100064887078966) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691372719) (lf 92365688209448) (lf 106115691372719) (lf 106115691372719)) (node (lf 999920078253867210) (lf 1080969471202197568) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 112711552966797) (lf 3342681) (lf 7453376400973216923670) (lf 112711552966797)) (node (lf 96768366002312) (lf 123154631229512) (lf 96768366002312) (lf 96768366002312)) (node (lf 8486466157489704943750) (lf 9150566939844758159404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986798631) (lf 9150566961834990714964) (lf 7986798631) (lf 7986798631))) (node (node (lf 10182981046450943836164) (lf 981870486713761803) (lf 7453367408067613327408) (lf 10182981046450943836164)) (node (lf 1450033) (lf 1053962168901124186) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 8855446060660679245876) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 693631316280950796) (lf 1974385) (lf 1974385))) (node (node (lf 1279055281468424212) (lf 94564711235595) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 7986405399) (lf 819740900799725596) (lf 7986405399) (lf 7986405399)) (node (lf 9003002018649834406036) (lf 9150639002936354357302) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007707) (lf 1103500667102363686) (lf 1007707) (lf 1007707)))) (node (node (node (lf 11074084997) (lf 3309873) (lf 8191120057635816423436) (lf 11074084997)) (node (lf 774711505958748292) (lf 918836587893719098) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1597507) (lf 8855473075661373751336) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 1053958868151468104) (lf 1826911) (lf 1826911))) (node (node (lf 1302673) (lf 3424613) (lf 7453277323980437848090) (lf 1302673)) (node (lf 8633913991695816810634) (lf 954875280517398604) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 4899512329) (lf 8486322028001467220020) (lf 4899512329) (lf 4899512329)) (node (lf 8121098341) (lf 1053959967663226966) (lf 8121098341) (lf 8121098341))) (node (node (lf 117110136283269) (lf 774711504212951080) (lf 7969930299621600002122) (lf 117110136283269)) (node (lf 106114751766673) (lf 1117015860944044043) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192777) (lf 864791188845625398) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007667) (lf 972854493581082636) (lf 1007667) (lf 1007667))) (node (node (lf 4228112407) (lf 864790093830291508) (lf 4228112407) (lf 4228112407)) (node (lf 8120705077) (lf 85768618442780) (lf 8120705077) (lf 8120705077)) (node (lf 122610110881943) (lf 9150539925943575281722) (lf 122610110881943) (lf 122610110881943)) (node (lf 3318163) (lf 1103490773510832196) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1630343) (lf 3162431) (lf 7231862348601457147924) (lf 1630343)) (node (lf 127005875298467) (lf 1116994971498381370) (lf 127005875298467) (lf 127005875298467)) (node (lf 55530236715075) (lf 7822239236948668891180) (lf 55530236715075) (lf 55530236715075)) (node (lf 14967038111) (lf 1035951066443415624) (lf 14967038111) (lf 14967038111))) (node (node (lf 5435957261) (lf 3359091) (lf 7674728330355460833316) (lf 5435957261)) (node (lf 11068316686594672459788) (lf 963886877818667092) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8634058124478226456714) (lf 8855301945472603127860) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13355992207350703931434) (lf 1053965465221365856) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 14563860629) (lf 981877087072370728) (lf 14563860629) (lf 14563860629)) (node (lf 3557187603) (lf 1117019160485757030) (lf 3557187603) (lf 3557187603)) (node (lf 8855446076609906966672) (lf 100062269603894) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007157) (lf 1103490770423824406) (lf 2007157) (lf 2007157))) (node (node (lf 1581215) (lf 1008905281906409524) (lf 1581215) (lf 1581215)) (node (lf 94905178115550791936065562) (lf 9150638988642703196188) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769431) (lf 954868679756546112) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211535) (lf 7453115184498247565320) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 7674728314962298044424) (lf 77978150488493595035746308)) (node (lf 6644129827) (lf 100064618414134) (lf 6644129827) (lf 6644129827)) (node (lf 4094009373) (lf 837761894499958824) (lf 4094009373) (lf 4094009373)) (node (lf 50033349713947) (lf 8855401031261475225664) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 24740957921293) (lf 3244369) (lf 7453223278585886048278) (lf 24740957921293)) (node (lf 3288670217) (lf 1053947875249963072) (lf 3288670217) (lf 3288670217)) (node (lf 56630151012419) (lf 963864884029227052) (lf 56630151012419) (lf 56630151012419)) (node (lf 6913024067) (lf 1035940071327170636) (lf 6913024067) (lf 6913024067))) (node (node (lf 12013707411) (lf 756690508633669660) (lf 7453277332776530870314) (lf 12013707411)) (node (lf 4228243499) (lf 1035945568885194763) (lf 4228243499) (lf 4228243499)) (node (lf 130305886822541) (lf 9150539922645040398388) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175128783) (lf 1103472077786349576) (lf 16175128783) (lf 16175128783))) (node (node (lf 120407060603027) (lf 94562832187403) (lf 120407060603027) (lf 120407060603027)) (node (lf 134152566751380) (lf 7084360458003596869660) (lf 134152566751380) (lf 134152566751380)) (node (lf 1744981) (lf 8855419040162426601526) (lf 1744981) (lf 1744981)) (node (lf 2023639) (lf 909817292937314340) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1089541) (lf 3162411) (lf 7010456379322219577356) (lf 1089541)) (node (lf 55528894275589) (lf 1053942377691824182) (lf 55528894275589) (lf 55528894275589)) (node (lf 105015911309471) (lf 9150503887250951602216) (lf 105015911309471) (lf 105015911309471)) (node (lf 999919527894007962) (lf 9150666030031676768320) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 7527046286980976582794) (lf 3473755) (lf 6272631660065350516762) (lf 7527046286980976582794)) (node (lf 58827831877675) (lf 9328951368) (lf 58827831877675) (lf 58827831877675)) (node (lf 40136939708425) (lf 1116987273641754668) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 9150593983432754987092) (lf 15503777959) (lf 15503777959))) (node (node (lf 14295408787) (lf 85768618082315) (lf 8191264192615101841456) (lf 14295408787)) (node (lf 91880723694654925561987088) (lf 1117012563684425818) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966972619) (lf 1080962874132430900) (lf 14966972619) (lf 14966972619)) (node (lf 16175177905) (lf 1103475376589717516) (lf 16175177905) (lf 16175177905))) (node (node (lf 10537361557) (lf 1080958476085461003) (lf 10537361557) (lf 10537361557)) (node (lf 1107989974220161190) (lf 837755297430192156) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1761367) (lf 9150449853951027707962) (lf 1761367) (lf 1761367)) (node (lf 2007261) (lf 1103492970789290026) (lf 2007261) (lf 2007261)))) (node (node (node (lf 13221601413) (lf 3522869) (lf 7453367388276404027404) (lf 13221601413)) (node (lf 1368103) (lf 1008908577555300363) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 6715425585324827770924) (lf 13356277955) (lf 13356277955)) (node (lf 105784551419033653416149022) (lf 117654455763016) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1433739) (lf 3408231) (lf 7453367395972985421850) (lf 1433739)) (node (lf 26941055131685) (lf 112156897542155) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973286921) (lf 837768491569725492) (lf 5973286921) (lf 5973286921)) (node (lf 8120999977) (lf 9150639020528540401750) (lf 8120999977) (lf 8120999977))) (node (node (lf 10256777031044682629126) (lf 819747494782369803) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132504104607913) (lf 128649974808587) (lf 132504104607913) (lf 132504104607913)) (node (lf 101553901350691461298454544) (lf 8043645207327418089526) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 111830139851395718072385586) (lf 1103478675661520916) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302679) (lf 918833285130780683) (lf 1302679) (lf 1302679)) (node (lf 1405189058061565992) (lf 1116978477548503068) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 122609976533143) (lf 8634058113476532584506) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 972885279906660420) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605864921497911300) (lf 3350935) (lf 8191093040436098662420) (lf 79791760605864921497911300)) (node (lf 8486322024707362447494) (lf 918839886428602432) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 55530505183301) (lf 8633895976193365557292) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457315920) (lf 126450683117640) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9731940489) (lf 3539315) (lf 8191264186018032074788) (lf 9731940489)) (node (lf 95119232770189) (lf 1008922871206674443) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 963869282075738164) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772442827) (lf 9150639026026098540640) (lf 15772442827) (lf 15772442827))) (node (node (lf 1220745) (lf 92368305684520) (lf 1220745) (lf 1220745)) (node (lf 12148170915) (lf 1080992562758418538) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 8265060179407863906358) (lf 5839167571) (lf 5839167571)) (node (lf 958517) (lf 1103472078994309146) (lf 958517) (lf 958517))) (node (node (lf 1581213) (lf 1035926879402246196) (lf 1581213) (lf 1581213)) (node (lf 105015911211163) (lf 7084360464600666636328) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865737) (lf 105559827742784) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178773) (lf 6272586614173472079880) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 7969885227341442498568) (lf 1335429)) (node (lf 15235063971) (lf 954863185889493046) (lf 15235063971) (lf 15235063971)) (node (lf 34638576148527) (lf 864783492264230952) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765696388194831515674) (lf 9150566950839874437184) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 81000834017446539126980612) (lf 3424597) (lf 7969759134248457289750) (lf 81000834017446539126980612)) (node (lf 97318121824421) (lf 1116998268757737483) (lf 97318121824421) (lf 97318121824421)) (node (lf 118211393151171) (lf 1080958476085690412) (lf 118211393151171) (lf 118211393151171)) (node (lf 15504007331) (lf 9150639015030982262860) (lf 15504007331) (lf 15504007331))) (node (node (lf 12013756563) (lf 810733704162213916) (lf 7674728333653995716650) (lf 12013756563)) (node (lf 12819243183) (lf 1117010363385823243) (lf 12819243183) (lf 12819243183)) (node (lf 8707854109071898132620) (lf 8634040095779488186420) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1925351) (lf 1103486371437723656) (lf 1925351) (lf 1925351))) (node (node (lf 6862900449933387776138) (lf 954857684640038923) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228309043) (lf 8486313007608072929308) (lf 4228309043) (lf 4228309043)) (node (lf 12544308436063486623812) (lf 8855446061760190873654) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577650871) (lf 1103503965503078436) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630585349) (lf 3309867) (lf 6272631652368769122316) (lf 4630585349)) (node (lf 99517145063587) (lf 1116992771199516683) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819292335) (lf 8634031081983163662376) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 1035940071326974024) (lf 14832853149) (lf 14832853149))) (node (node (lf 385041) (lf 3318163) (lf 7969741122048971030554) (lf 385041)) (node (lf 90068884532267569981440010) (lf 128652189450312) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5973286983) (lf 7084369478396991160372) (lf 5973286983) (lf 5973286983)) (node (lf 6913040457) (lf 1117009263874310228) (lf 6913040457) (lf 6913040457))) (node (node (lf 12147990677) (lf 1053928081825431563) (lf 7969903271426765963326) (lf 12147990677)) (node (lf 106114751783085) (lf 1035951068658057312) (lf 106114751783085) (lf 106114751783085)) (node (lf 1827023) (lf 9150620987438333214772) (lf 1827023) (lf 1827023)) (node (lf 974965) (lf 1103489670241091596) (lf 974965) (lf 974965))) (node (node (lf 14832345237) (lf 1116987274916986924) (lf 14832345237) (lf 14832345237)) (node (lf 9076653868811560468630) (lf 7527136358968959959068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775720983) (lf 981886979388538938) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023615) (lf 1103489672657010736) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7231862348606289805445) (lf 3211577) (lf 7453376395475658784780) (lf 7231862348606289805445)) (node (lf 88859811120682653817520134) (lf 102263910334522) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624729795) (lf 7822230229749414133804) (lf 13624729795) (lf 13624729795)) (node (lf 15101321431) (lf 1117010363385823304) (lf 15101321431) (lf 15101321431))) (node (node (lf 1695879) (lf 3441003) (lf 7969903251635556663322) (lf 1695879)) (node (lf 24741897609229) (lf 1053954472319729740) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416455883) (lf 7527136372163099492404) (lf 120410416455883) (lf 120410416455883)) (node (lf 7583899689) (lf 1035947767908565082) (lf 7583899689) (lf 7583899689))) (node (node (lf 14429642899) (lf 864783491727163403) (lf 14429642899) (lf 14429642899)) (node (lf 8855234388183685070992) (lf 131950724382820) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132506252353743) (lf 8633941017687197483062) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007219) (lf 909808496844292116) (lf 2007219) (lf 2007219))) (node (node (lf 12819095707) (lf 954862086377865268) (lf 12819095707) (lf 12819095707)) (node (lf 34638710399003) (lf 8486466129995403804700) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076770979996205891734) (lf 1035930175722520634) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293449) (lf 1103500669249847366) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11342585993) (lf 3547567) (lf 7453277320681902964756) (lf 11342585993)) (node (lf 2751782949) (lf 963875882702389312) (lf 2751782949) (lf 2751782949)) (node (lf 97926681079912863791333380) (lf 837764095402262572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556769360) (lf 1053968763756265544) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 1187977) (lf 3219847) (lf 7305766428382346068006) (lf 1187977)) (node (lf 130304007577741) (lf 1035944469373550603) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495239061920104516) (lf 1035926877187407924) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175177963) (lf 1117019159478976612) (lf 16175177963) (lf 16175177963))) (node (node (lf 118757323341960) (lf 1053934681110429736) (lf 118757323341960) (lf 118757323341960)) (node (lf 12282388627) (lf 1117024658043895920) (lf 12282388627) (lf 12282388627)) (node (lf 5839151171) (lf 7896161326730020814902) (lf 5839151171) (lf 5839151171)) (node (lf 2023543) (lf 1103489671180615706) (lf 2023543) (lf 2023543))) (node (node (lf 15101075613) (lf 1053941275965161483) (lf 15101075613) (lf 15101075613)) (node (lf 104466155389082) (lf 810740298614734888) (lf 104466155389082) (lf 104466155389082)) (node (lf 123709622509781) (lf 1116998268757803072) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293461) (lf 7969687068957837836296) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 7969930263337716285448) (lf 1597575)) (node (lf 12013887651) (lf 1008906381149601846) (lf 12013887651) (lf 12013887651)) (node (lf 106115691405495) (lf 8855301938875533361192) (lf 106115691405495) (lf 106115691405495)) (node (lf 121510733439179) (lf 8855446067257749012544) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 112711552868493) (lf 3359063) (lf 7969849206241004863510) (lf 112711552868493)) (node (lf 792726454291169416) (lf 116557561364552) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 963883583311200390) (lf 9150503889449974857772) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 6778806341) (lf 8486466160781729382484) (lf 6778806341) (lf 6778806341))) (node (node (lf 46731190509587) (lf 864776899690758172) (lf 7674755355251759988778) (lf 46731190509587)) (node (lf 1433771) (lf 119853479051275) (lf 1433771) (lf 1433771)) (node (lf 5436465223) (lf 8855419039062914973748) (lf 5436465223) (lf 5436465223)) (node (lf 1925295) (lf 1103496267042521096) (lf 1925295) (lf 1925295))) (node (node (lf 8043618172539877081226) (lf 981879282806915083) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228309015) (lf 7084369465202851627036) (lf 4228309015) (lf 4228309015)) (node (lf 117112149942421) (lf 1080963973644058678) (lf 117112149942421) (lf 117112149942421)) (node (lf 991321) (lf 909818392046288934) (lf 991321) (lf 991321)))) (node (node (node (lf 2483200005) (lf 3522861) (lf 7305676342096147333132) (lf 2483200005)) (node (lf 99517145063557) (lf 864793392365174842) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592305) (lf 9150593959243499175976) (lf 4362592305) (lf 4362592305)) (node (lf 14832804045) (lf 963886874261880904) (lf 14832804045) (lf 14832804045))) (node (node (lf 647199) (lf 3473761) (lf 7305676349792728727578) (lf 647199)) (node (lf 129204227498147) (lf 136347495497735) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436416069) (lf 7896026217641687826484) (lf 5436416069) (lf 5436416069)) (node (lf 7584145449) (lf 9150666041026793046100) (lf 7584145449) (lf 7584145449))) (node (node (lf 14295670933) (lf 1116978478555529244) (lf 7969903274725300846660) (lf 14295670933)) (node (lf 132504104607919) (lf 1053965467436007520) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750412361) (lf 837769591081353270) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007735) (lf 909804098797781004) (lf 1007735) (lf 1007735))) (node (node (lf 1302559) (lf 837768495797583924) (lf 1302559) (lf 1302559)) (node (lf 4362526761) (lf 9150449837458353291292) (lf 4362526761) (lf 4362526761)) (node (lf 103367511432038939215151126) (lf 1080966172667084858) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 909831586185822270) (lf 3162371) (lf 3162371)))) (node (node (node (lf 581639) (lf 3440955) (lf 7453160227091591118868) (lf 581639)) (node (lf 127004935774371) (lf 1053944576715079738) (lf 127004935774371) (lf 127004935774371)) (node (lf 15235375299) (lf 8855247897879028072492) (lf 15235375299) (lf 15235375299)) (node (lf 14967070935) (lf 1053962166686400584) (lf 14967070935) (lf 14967070935))) (node (node (lf 7600842271574581133446) (lf 3285391) (lf 7453277329477995986980) (lf 7600842271574581133446)) (node (lf 33538124849165) (lf 1117004865827602443) (lf 33538124849165) (lf 33538124849165)) (node (lf 129207314800843) (lf 8265006135112823734324) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 9150621008329054142554) (lf 1925227) (lf 1925227))) (node (node (lf 118209782145171) (lf 918826692289069096) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466419) (lf 1053968763756265483) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 954863182198407222) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859795) (lf 1103473178237517846) (lf 1859795) (lf 1859795))) (node (node (lf 14966841503) (lf 981883683873701940) (lf 14966841503) (lf 14966841503)) (node (lf 32439015923739) (lf 1053928081826021404) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287348821) (lf 9150620990736868098106) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 1103503968053215306) (lf 3244301) (lf 3244301)))) (node (node (node (lf 221195) (lf 3211591) (lf 7453376399873705295892) (lf 221195)) (node (lf 26940786663433) (lf 1008911876090232843) (lf 26940786663433) (lf 26940786663433)) (node (lf 954875284410613892) (lf 7822284272944942678060) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15101305049) (lf 1117021358502264904) (lf 15101305049) (lf 15101305049))) (node (node (lf 1712273) (lf 3441021) (lf 7674728331454972461094) (lf 1712273)) (node (lf 1062946280693907596) (lf 1117009264881107028) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724082885) (lf 918833286741590068) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177901) (lf 9150639029324633423974) (lf 16175177901) (lf 16175177901))) (node (node (lf 32437673615379) (lf 1116985075893731368) (lf 32437673615379) (lf 32437673615379)) (node (lf 1482805) (lf 7895963154052764991516) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 8855392018564662329398) (lf 14698586323) (lf 14698586323)) (node (lf 7986798679) (lf 999883787524096026) (lf 7986798679) (lf 7986798679))) (node (node (lf 15101075601) (lf 1080962875944468532) (lf 15101075601) (lf 15101075601)) (node (lf 4094124085) (lf 6863008542915004121128) (lf 4094124085) (lf 4094124085)) (node (lf 16711885015) (lf 8265096213702441074752) (lf 16711885015) (lf 16711885015)) (node (lf 3277079) (lf 7010510420318724866056) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 286725) (lf 3244315) (lf 7969849198544423469064) (lf 286725)) (node (lf 2886000675) (lf 864791193073483830) (lf 2886000675) (lf 2886000675)) (node (lf 4362575901) (lf 8633895973994342301736) (lf 4362575901) (lf 4362575901)) (node (lf 1117015867454570708) (lf 9150539929242110165056) (lf 1117015867454570708) (lf 1117015867454570708))) (node (node (lf 1400971) (lf 3490125) (lf 7453178242589612261398) (lf 1400971)) (node (lf 2751766537) (lf 1035933474257109003) (lf 2751766537) (lf 2751766537)) (node (lf 1630279) (lf 9150449846254446313516) (lf 1630279) (lf 1630279)) (node (lf 6913040483) (lf 9150566957436944203852) (lf 6913040483) (lf 6913040483))) (node (node (lf 1812127763) (lf 123154362793995) (lf 7674755353052736733222) (lf 1812127763)) (node (lf 3288719399) (lf 1008923970718318603) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 8486457135990288580660) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175161551) (lf 1103458883646619656) (lf 16175161551) (lf 16175161551))) (node (node (lf 102815008792731) (lf 837764092583575563) (lf 102815008792731) (lf 102815008792731)) (node (lf 93091568025196665124454420) (lf 774704902646890524) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 8265123229802647207990) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 1103490771363348516) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597587) (lf 3227943) (lf 7453160222693544607756) (lf 1597587)) (node (lf 55528357437477) (lf 1035927978913873974) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575607) (lf 1035920280117641256) (lf 12953575607) (lf 12953575607)) (node (lf 999920078253867162) (lf 1116998268758032448) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 6346382602072256233604) (lf 3359067) (lf 8191246163922941165590) (lf 6346382602072256233604)) (node (lf 96768365985928) (lf 6711476231) (lf 96768365985928) (lf 96768365985928)) (node (lf 44535120453701) (lf 9150593961442522431532) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 1008922871475208276) (lf 6912794663) (lf 6912794663))) (node (node (lf 10182981059645083369476) (lf 981870490002604060) (lf 7674728336952530599984) (lf 10182981059645083369476)) (node (lf 35737416605737) (lf 1080983766665396314) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966989007) (lf 9150593965840568942644) (lf 14966989007) (lf 14966989007)) (node (lf 7583965233) (lf 693631316683603980) (lf 7583965233) (lf 7583965233))) (node (node (lf 1279055281468424204) (lf 94567328940076) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 34638307581975) (lf 8633895967397272535068) (lf 34638307581975) (lf 34638307581975)) (node (lf 9002984002601856041108) (lf 9150666024534118629430) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007675) (lf 1103478677137915946) (lf 1007675) (lf 1007675)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 7453277316283856453644) (lf 13221568645)) (node (lf 810740302977712260) (lf 954865381221548043) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 4765294659) (lf 9150620980841263448104) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 1080980466318344264) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1433745) (lf 3457381) (lf 7305766421785276301338) (lf 1433745)) (node (lf 8633913990596238000266) (lf 963882479772155980) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5973352521) (lf 8633895980591412068404) (lf 5973352521) (lf 5973352521)) (node (lf 7584129097) (lf 1080981565830103126) (lf 7584129097) (lf 7584129097))) (node (node (lf 7822230220957683957892) (lf 810740300963545128) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607917) (lf 1117015862219309152) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750363153) (lf 7527136373262611120182) (lf 53331750363153) (lf 53331750363153)) (node (lf 811091) (lf 1103503963892465676) (lf 811091) (lf 811091))) (node (node (lf 6375596055) (lf 98965106786356) (lf 6375596055) (lf 6375596055)) (node (lf 8120606761) (lf 1035913683047874588) (lf 8120606761) (lf 8120606761)) (node (lf 135804250415303) (lf 963872581550260282) (lf 135804250415303) (lf 135804250415303)) (node (lf 3416479) (lf 1103496271069052996) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 3211583) (lf 7305649324896429572116) (lf 1122313)) (node (lf 6715398561535624495238) (lf 105562176553024) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734412128323) (lf 8043600165833586163756) (lf 46734412128323) (lf 46734412128323)) (node (lf 8265145767599913156766) (lf 1053965465221333064) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 3288473609) (lf 3424627) (lf 7453376408669798318116) (lf 3288473609)) (node (lf 97318390292645) (lf 981901273039798283) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058123378647646346) (lf 9150449850652492824628) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726091) (lf 1080987063388242016) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237129) (lf 1008898684568207400) (lf 1237129) (lf 1237129)) (node (lf 3959873587) (lf 1117019159478976523) (lf 3959873587) (lf 3959873587)) (node (lf 1080987069898670224) (lf 1035927976699035702) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 991349) (lf 1103492969447112726) (lf 991349) (lf 991349))) (node (node (lf 1843359) (lf 98965107015732) (lf 1843359) (lf 1843359)) (node (lf 94905178124557991190806554) (lf 9150666010240467468316) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526426882121) (lf 963875879145504832) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244303) (lf 7453151213295266594824) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 7969876220142187741192) (lf 1106053)) (node (lf 11208532131) (lf 100064886849590) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 8264979106917989695528) (lf 1564735) (lf 1564735)) (node (lf 12765696389844703002698) (lf 9150548936441364922432) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 42334217805837) (lf 3342673) (lf 7453232285785140805654) (lf 42334217805837)) (node (lf 401449) (lf 1080969472745799744) (lf 401449) (lf 401449)) (node (lf 56630687948871) (lf 1008900880974020652) (lf 56630687948871) (lf 56630687948871)) (node (lf 6913024035) (lf 1080976068271964236) (lf 6913024035) (lf 6913024035))) (node (node (lf 14161191059) (lf 774704900767711243) (lf 7453340383171314171946) (lf 14161191059)) (node (lf 4228243495) (lf 1053959967663112203) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898132676) (lf 8265105214304626065460) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175128751) (lf 1103473177297993736) (lf 16175128751) (lf 16175128751))) (node (node (lf 120409073885339) (lf 94567328710700) (lf 120409073885339) (lf 120409073885339)) (node (lf 1098977826827436180) (lf 810733699665920028) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48933972369429) (lf 9150566945342316298294) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023607) (lf 1103496268921569316) (lf 2023607) (lf 2023607)))) (node (node (node (lf 872488965) (lf 3195179) (lf 7453178237092054122508) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 1080963975187660854) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325111) (lf 7896161319033439420456) (lf 12819325111) (lf 12819325111)) (node (lf 15101305051) (lf 963882476215304264) (lf 15101305051) (lf 15101305051))) (node (node (lf 7527046286980775231620) (lf 3490139) (lf 7453223280784909303834) (lf 7527046286980775231620)) (node (lf 58827831894059) (lf 126450682888203) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933703852103) (lf 9150620983040286703660) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108012517094375590) (lf 1035944469373681748) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 99516339626131) (lf 85771235917852) (lf 7453367415764194721854) (lf 99516339626131)) (node (lf 91882494582086001678942224) (lf 123154362826848) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1695947) (lf 1116991671688265780) (lf 1695947) (lf 1695947)) (node (lf 16174948529) (lf 792710508083281932) (lf 16174948529) (lf 16174948529))) (node (node (lf 10537361549) (lf 1080958477897957420) (lf 10537361549) (lf 10537361549)) (node (lf 1107989974220161174) (lf 837755299309240348) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 48934106587207) (lf 918836583665827898) (lf 48934106587207) (lf 48934106587207)) (node (lf 1941725) (lf 909820591472197674) (lf 1941725) (lf 1941725)))) (node (node (node (lf 11074183301) (lf 3408183) (lf 7674728317161321299980) (lf 11074183301)) (node (lf 56628540153895) (lf 1008908580441292858) (lf 56628540153895) (lf 56628540153895)) (node (lf 13624713411) (lf 7084360466799689891884) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195735) (lf 1035945568885194824) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1695883) (lf 3309929) (lf 7453376403172240179226) (lf 1695883)) (node (lf 33538393350187) (lf 112159514984524) (lf 33538393350187) (lf 33538393350187)) (node (lf 1663051) (lf 8264979113515059462196) (lf 1663051) (lf 1663051)) (node (lf 6778593321) (lf 9150666042126304673878) (lf 6778593321) (lf 6778593321))) (node (node (lf 10256777044238822162438) (lf 819747500486737960) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 132503030800529) (lf 128652189450340) (lf 132503030800529) (lf 132503030800529)) (node (lf 101553901350691461164236816) (lf 8265006136212335362102) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023669) (lf 855765300913094676) (lf 2023669) (lf 2023669))) (node (node (lf 1564831) (lf 918833289358835764) (lf 1564831) (lf 1564831)) (node (lf 1405189058732671016) (lf 9150503880653881835548) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 9076798002144061571270) (lf 9150566947541339553850) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211529) (lf 1103503967650562116) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205152082650513412) (lf 3375425) (lf 7453232284685629177876) (lf 9740205152082650513412)) (node (lf 8486322024707295297670) (lf 954868683179196480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55531042054213) (lf 9150404810258172526636) (lf 55531042054213) (lf 55531042054213)) (node (lf 193520556818520) (lf 128649974808648) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 1187981) (lf 3252619) (lf 7453250308979743342630) (lf 1187981)) (node (lf 130303739125901) (lf 1008922874092453972) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921869) (lf 981883680853655604) (lf 44535388921869) (lf 44535388921869)) (node (lf 15772442795) (lf 9150666047623862812768) (lf 15772442795) (lf 15772442795))) (node (node (lf 1777813) (lf 1035920282332479528) (lf 1777813) (lf 1777813)) (node (lf 12148170899) (lf 1117021359509012586) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 918834386253217846) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 765696606900404250) (lf 2040053) (lf 2040053))) (node (node (lf 1843357) (lf 1035926877187244043) (lf 1843357) (lf 1843357)) (node (lf 102816351084699) (lf 810740296735686696) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769417) (lf 1035933474257174592) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195157) (lf 6493947543058389352456) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 7674755336560062316552) (lf 1597573)) (node (lf 11476983971) (lf 963870385144250422) (lf 11476983971) (lf 11476983971)) (node (lf 34638576148511) (lf 7822284270745919422504) (lf 34638576148511) (lf 34638576148511)) (node (lf 104576584825607806998102042) (lf 1008911876358930496) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 81000834017453136196747268) (lf 3473749) (lf 7453277321781414592534) (lf 81000834017453136196747268)) (node (lf 92919941079177) (lf 1116998270033264704) (lf 92919941079177) (lf 92919941079177)) (node (lf 127007486173379) (lf 1116987273641525292) (lf 127007486173379) (lf 127007486173379)) (node (lf 15772442819) (lf 9150666036628746534988) (lf 15772442819) (lf 15772442819))) (node (node (lf 14161240211) (lf 819740903416971292) (lf 7969876238833885413418) (lf 14161240211)) (node (lf 1450159) (lf 1117010364661170262) (lf 1450159) (lf 1450159)) (node (lf 8707854107422429315212) (lf 8855401024664405458996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15772475599) (lf 1103489669972656136) (lf 15772475599) (lf 15772475599))) (node (node (lf 8043492070650799079562) (lf 954857688331354156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3691405351) (lf 8633886960198017777692) (lf 3691405351) (lf 3691405351)) (node (lf 12544308436063486623764) (lf 9150593966940080570422) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2039929) (lf 1103478676869480486) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1409392645) (lf 3375405) (lf 7453223273088327909388) (lf 1409392645)) (node (lf 99517413499043) (lf 1116992772475125814) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819292319) (lf 9150539916047970631720) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 1053954470104891464) (lf 15101305045) (lf 15101305045))) (node (node (lf 647185) (lf 3375457) (lf 6494019610548032061466) (lf 647185)) (node (lf 102816082665643) (lf 131950455947336) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166964745) (lf 819754093060210740) (lf 48933166964745) (lf 48933166964745)) (node (lf 6913040425) (lf 8855473099850629562452) (lf 6913040425) (lf 6913040425))) (node (node (lf 14295474325) (lf 1053928084040663068) (lf 7674737355146901635140) (lf 14295474325)) (node (lf 132503030849709) (lf 1035951066443415563) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 8855491096656953032756) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 1103490769752735756) (lf 958563) (lf 958563))) (node (node (lf 14832345229) (lf 819754097288069172) (lf 14832345229) (lf 14832345229)) (node (lf 4362526773) (lf 7822284264148849655836) (lf 4362526773) (lf 4362526773)) (node (lf 48934106488855) (lf 1008908577555415098) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577716415) (lf 1103490772168654896) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 73735) (lf 3277113) (lf 7674755338759085572108) (lf 73735)) (node (lf 88859811120685952419553286) (lf 1035930175722176523) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14161600707) (lf 8264952087519248678956) (lf 14161600707) (lf 14161600707)) (node (lf 123710025162911) (lf 1008926169741606984) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1433759) (lf 3457387) (lf 8191264180520473935898) (lf 1433759)) (node (lf 33538124898317) (lf 1080976068271767563) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410282221763) (lf 7822284277342989189172) (lf 120410282221763) (lf 120410282221763)) (node (lf 8120770601) (lf 1053962166686482522) (lf 8120770601) (lf 8120770601))) (node (node (lf 12282224791) (lf 864783496760524840) (lf 12282224791) (lf 12282224791)) (node (lf 8855301943827497320592) (lf 136348502524004) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353741) (lf 8855301946572114755638) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023651) (lf 1103496267847827476) (lf 2023651) (lf 2023651))) (node (node (lf 14966579355) (lf 963869285364187188) (lf 14966579355) (lf 14966579355)) (node (lf 33539064422427) (lf 9150548916650155622428) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076798002144061472918) (lf 1053944574500438074) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326217) (lf 972886379418288198) (lf 3326217) (lf 3326217)))) (node (node (node (lf 756683911430455428) (lf 3457347) (lf 7453340371076686266388) (lf 756683911430455428)) (node (lf 22542605918217) (lf 981890277923356683) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289283) (lf 9150422824656682041388) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179345) (lf 1080990361923141704) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11879456905) (lf 3375485) (lf 7453340380972290916390) (lf 11879456905)) (node (lf 130303739076749) (lf 1035944471856726100) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495239061920104460) (lf 1053941275965325364) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726093) (lf 1080992560946430052) (lf 15906726093) (lf 15906726093))) (node (node (lf 1269787) (lf 1080956278874701864) (lf 1269787) (lf 1269787)) (node (lf 12550824099) (lf 1117024657037197323) (lf 12550824099) (lf 12550824099)) (node (lf 5839151123) (lf 8265096208204882935862) (lf 5839151123) (lf 5839151123)) (node (lf 8121147495) (lf 909811794976522266) (lf 8121147495) (lf 8121147495))) (node (node (lf 1581201) (lf 1053941278180196404) (lf 1581201) (lf 1581201)) (node (lf 102816283967642) (lf 8633886966795087544360) (lf 102816283967642) (lf 102816283967642)) (node (lf 136903762043093) (lf 918839883811356736) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162391) (lf 6125057697579801018376) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 6272559594774731063308) (lf 1204363)) (node (lf 15235113123) (lf 1008906381418037302) (lf 15235113123) (lf 15235113123)) (node (lf 106115691405487) (lf 9150449844055423057960) (lf 106115691405487) (lf 106115691405487)) (node (lf 121510733373595) (lf 9150593972437638709312) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 95118293049477) (lf 3424599) (lf 7453367393773962166294) (lf 95118293049477)) (node (lf 96768366002340) (lf 119852807815179) (lf 96768366002340) (lf 96768366002340)) (node (lf 1035941177349128326) (lf 954857685714108460) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6778560549) (lf 9150548947436481200212) (lf 6778560549) (lf 6778560549))) (node (node (lf 46731190509573) (lf 85771235688476) (lf 7969903260431649685546) (lf 46731190509573)) (node (lf 12819226791) (lf 119856096378970) (lf 12819226791) (lf 12819226791)) (node (lf 6376005711) (lf 9150566944242804670516) (lf 6376005711) (lf 6376005711)) (node (lf 1892559) (lf 1103500665089097736) (lf 1892559) (lf 1892559))) (node (node (lf 1286173) (lf 981879286095626284) (lf 1286173) (lf 1286173)) (node (lf 7986470967) (lf 819740898920677404) (lf 7986470967) (lf 7986470967)) (node (lf 121510599237829) (lf 1116992771199893558) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712122612) (lf 1103492970520854566) (lf 16712122612) (lf 16712122612)))) (node (node (node (lf 4630683653) (lf 3178801) (lf 7453250294686092181516) (lf 4630683653)) (node (lf 99517413499013) (lf 102263641669690) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702576) (lf 1035920280117870632) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832803997) (lf 1008922871206674504) (lf 14832803997) (lf 14832803997))) (node (node (lf 81605370723245044590002182) (lf 3490145) (lf 7453250302382673575962) (lf 81605370723245044590002182)) (node (lf 129205167038635) (lf 136348502523976) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120437257) (lf 8043600170231632674868) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121016393) (lf 9150566962934502342742) (lf 8121016393) (lf 8121016393))) (node (node (lf 99516339626117) (lf 1116978477548142603) (lf 7969930296323065118788) (lf 99516339626117)) (node (lf 106114751766697) (lf 1080987064931844192) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750395977) (lf 8264979114614571089974) (lf 53331750395977) (lf 53331750395977)) (node (lf 974947) (lf 1103496267310956556) (lf 974947) (lf 974947))) (node (node (lf 2080595991) (lf 837768496066019380) (lf 2080595991) (lf 2080595991)) (node (lf 8120705079) (lf 954848888547246108) (lf 8120705079) (lf 8120705079)) (node (lf 103367511405016791359471638) (lf 1116994970222919738) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195139) (lf 1103492972131467326) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122439) (lf 3473723) (lf 7010456383720266088468) (lf 1122439)) (node (lf 100617059377319) (lf 1080966174479351866) (lf 100617059377319) (lf 100617059377319)) (node (lf 8338874188302428700867) (lf 9150395803058917769260) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070927) (lf 1080983764853276744) (lf 14967070927) (lf 14967070927))) (node (node (lf 1187857) (lf 3408241) (lf 7453340379872779288612) (lf 1187857)) (node (lf 11068316686594672508964) (lf 1117004867103031372) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 129207314768067) (lf 864790091213045812) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630370142498865226) (lf 9150639022727563657306) (lf 1630370142498865226) (lf 1630370142498865226))) (node (node (lf 7896026205551422750854) (lf 954855489039663144) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691421747) (lf 1053968765970890854) (lf 3691421747) (lf 3691421747)) (node (lf 1080987069898670284) (lf 963870381587365942) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1859763) (lf 1103478675795738646) (lf 1859763) (lf 1859763))) (node (node (lf 1302685) (lf 981883680853491723) (lf 1302685) (lf 1302685)) (node (lf 94905178124558541550665770) (lf 1080949679992897564) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 48934106603593) (lf 9150639005135377612858) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260685) (lf 1103500669920936016) (lf 3260685) (lf 3260685)))) (node (node (node (lf 352267) (lf 3342663) (lf 7674755343157132083220) (lf 352267)) (node (lf 2751782921) (lf 1008911878976176192) (lf 2751782921) (lf 2751782921)) (node (lf 112163408068740) (lf 7896071249239915102252) (lf 112163408068740) (lf 112163408068740)) (node (lf 15101305041) (lf 1117024657037197384) (lf 15101305041) (lf 15101305041))) (node (node (lf 14027202705) (lf 3473789) (lf 7969876236634862157862) (lf 14027202705)) (node (lf 1062944631225090188) (lf 1117009263874179083) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510062301387) (lf 9150503893848021368884) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906480301) (lf 9150666050922397696102) (lf 15906480301) (lf 15906480301))) (node (node (lf 50031738740763) (lf 810742499986800684) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187605) (lf 9150341751067296202780) (lf 3557187605) (lf 3557187605)) (node (lf 14295916739) (lf 9150539923744552026166) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 1103473179177041956) (lf 7986798647) (lf 7986798647))) (node (node (lf 1008911880251736208) (lf 1116991672695062580) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 4094124077) (lf 7084369471799921393704) (lf 4094124077) (lf 4094124077)) (node (lf 136904298930389) (lf 954868680830386240) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293463) (lf 7453232278088559411208) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 548875) (lf 3277083) (lf 7305793433487435923464) (lf 548875)) (node (lf 3422871587) (lf 864791188308672523) (lf 3422871587) (lf 3422871587)) (node (lf 4094074925) (lf 8855256902879259574312) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 963875880085143616) (lf 1794139) (lf 1794139))) (node (node (lf 1663115) (lf 3539277) (lf 7969687076654419230742) (lf 1663115)) (node (lf 335909) (lf 1053947874981527616) (lf 335909) (lf 335909)) (node (lf 56630151028807) (lf 918828887084433452) (lf 56630151028807) (lf 56630151028807)) (node (lf 7181475939) (lf 1008918473428697164) (lf 7181475939) (lf 7181475939))) (node (node (lf 10134659219) (lf 126452897726475) (lf 7969903258232626429990) (lf 10134659219)) (node (lf 4228259887) (lf 1008923973604081750) (lf 4228259887) (lf 4228259887)) (node (lf 121510062301325) (lf 8634031088580233429044) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175161519) (lf 1103463281693196296) (lf 16175161519) (lf 16175161519))) (node (node (lf 120407194837147) (lf 837764098019508268) (lf 120407194837147) (lf 120407194837147)) (node (lf 99517816152213) (lf 9150359765465805717532) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569923) (lf 981884781036519478) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 909817292534661156) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1597603) (lf 3260711) (lf 6125012663782550487052) (lf 1597603)) (node (lf 55528894308389) (lf 1035927976698888203) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575599) (lf 1080956277062434856) (lf 12953575599) (lf 12953575599)) (node (lf 999920078253801626) (lf 9150620994035402981440) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 7526974222789667537028) (lf 3391835) (lf 7674755344256643710998) (lf 7526974222789667537028)) (node (lf 1400875) (lf 9060515912) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 1035922479141126188) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400238163494748198) (lf 8486511196778003169364) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 10537312403) (lf 1008892084880637963) (lf 7969876242132420296752) (lf 10537312403)) (node (lf 35737416605713) (lf 1117012563415990362) (lf 35737416605713) (lf 35737416605713)) (node (lf 1712335) (lf 1035926877187637300) (lf 1712335) (lf 1712335)) (node (lf 202317723467824) (lf 1103472078054785036) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10478020865789331144716) (lf 1035922479140667403) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 93696104730988573316399126) (lf 9150404801462079504412) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002017000365523092) (lf 864793387868880954) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 208915397509180) (lf 1103489672254357546) (lf 208915397509180) (lf 208915397509180)))) (node (node (node (lf 10000375941) (lf 3473717) (lf 7453340366678639755276) (lf 10000375941)) (node (lf 810742502000967812) (lf 981886979388424203) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6644342851) (lf 9150638995239772962856) (lf 6644342851) (lf 6644342851)) (node (lf 53332690034767) (lf 1117009263874179144) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1695889) (lf 3506533) (lf 7453340374375221149722) (lf 1695889)) (node (lf 8633913991695749628042) (lf 981896878281670732) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933703852041) (lf 8855256909476329340980) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584129065) (lf 1117010363385938006) (lf 7584129065) (lf 7584129065))) (node (node (lf 1237015) (lf 810740301231980584) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 126450683117579) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553310987325458780586000) (lf 7822284278442500816950) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 1103472078591655956) (lf 811059) (lf 811059))) (node (node (lf 10551960982613777399830) (lf 98960878764043) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8120705065) (lf 1053928081825792028) (lf 8120705065) (lf 8120705065)) (node (lf 119311441649815) (lf 9150548933142830039098) (lf 119311441649815) (lf 119311441649815)) (node (lf 3482023) (lf 936856482887630916) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740061023700435124228) (lf 3244351) (lf 7453223277486374420500) (lf 9740061023700435124228)) (node (lf 8486285992611741450374) (lf 105557948629003) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042021443) (lf 8264961094718503436332) (lf 55531042021443) (lf 55531042021443)) (node (lf 1843297) (lf 1080987063388209224) (lf 1843297) (lf 1843297))) (node (node (lf 5435957257) (lf 3473779) (lf 7674755351953225105444) (lf 5435957257)) (node (lf 97318390292621) (lf 981901276328181844) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058124478159274122) (lf 918833285130944564) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 1117015860944076896) (lf 15906726059) (lf 15906726059))) (node (node (lf 1777815) (lf 92368037249064) (lf 1777815) (lf 1777815)) (node (lf 12282405043) (lf 1117019160754192486) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069898653840) (lf 1080963973643829302) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 958565) (lf 1103496267982045206) (lf 958565) (lf 958565))) (node (node (lf 15101075615) (lf 98962757812235) (lf 15101075615) (lf 15101075615)) (node (lf 105015911276715) (lf 9150359772062875484200) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287332425) (lf 981890277923422272) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260687) (lf 7010438362724686807048) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 7453376393276635529224) (lf 1138821)) (node (lf 11476967587) (lf 918834388870463542) (lf 11476967587) (lf 11476967587)) (node (lf 35738356244535) (lf 837761896379007016) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765696389844703002650) (lf 981890278594658368) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 80999653353768227677749252) (lf 3375445) (lf 7453250300183650320406) (lf 80999653353768227677749252)) (node (lf 3288670217) (lf 1080969473014235200) (lf 3288670217) (lf 3288670217)) (node (lf 98530627489893313900199942) (lf 94564711465004) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772475619) (lf 1117004865827799116) (lf 15772475619) (lf 15772475619))) (node (node (lf 10403111059) (lf 774704907143184412) (lf 7305793452179133595690) (lf 10403111059)) (node (lf 11879702699) (lf 1053959969877868630) (lf 11879702699) (lf 11879702699)) (node (lf 8117504253868195217548) (lf 963869283015376948) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974479) (lf 1103475376321282056) (lf 1974479) (lf 1974479))) (node (node (lf 120409073901723) (lf 918828887084204043) (lf 120409073901723) (lf 120409073901723)) (node (lf 134152566636692) (lf 7822230220953321111580) (lf 134152566636692) (lf 134152566636692)) (node (lf 46734814781461) (lf 1008906378800791606) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 936838890701586468) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1409359877) (lf 3244331) (lf 7674539165976971395084) (lf 1409359877)) (node (lf 88255274414891845003001860) (lf 1080963975456096310) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325103) (lf 8265096200508301541416) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 1008918473160097864) (lf 14832853205) (lf 14832853205))) (node (node (lf 139275) (lf 3539291) (lf 6272640667264605274138) (lf 139275)) (node (lf 90068884478223274941366282) (lf 126453166161992) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436416071) (lf 9150638997438796218412) (lf 5436416071) (lf 5436416071)) (node (lf 7584145509) (lf 1053958868151599188) (lf 7584145509) (lf 7584145509))) (node (node (lf 117110136283283) (lf 1035913683047514123) (lf 7969885257028256448574) (lf 117110136283283)) (node (lf 91882494649641645491159056) (lf 123152013983755) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14966972615) (lf 8634112153373526245428) (lf 14966972615) (lf 14966972615)) (node (lf 132507057660081) (lf 855760902866583564) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 86322065875085) (lf 1116987274648551468) (lf 86322065875085) (lf 86322065875085)) (node (lf 1107986125593821334) (lf 9150422815860589019164) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 48934106587159) (lf 954865381221662778) (lf 48934106587159) (lf 48934106587159)) (node (lf 16376496348) (lf 1103496269324222506) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 7969876222341210996748) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 102263641899066) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161584323) (lf 810742495758942252) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195727) (lf 1053959967663112264) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1302663) (lf 3359083) (lf 7969885237237047148570) (lf 1302663)) (node (lf 26941055131661) (lf 1035940071326973963) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979623499) (lf 9150422829054728552500) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121098313) (lf 8634085152666482901082) (lf 8121098313) (lf 8121098313))) (node (node (lf 10671546515) (lf 837761898996252712) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607889) (lf 131950455947364) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085573325) (lf 864791190724673590) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007267) (lf 1103489670777962516) (lf 2007267) (lf 2007267))) (node (node (lf 1826975) (lf 954862086109429812) (lf 1826975) (lf 1826975)) (node (lf 1405189058732654632) (lf 9150539909450900865052) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 8191327264458147414166) (lf 1008908577824047162) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227913) (lf 1103496271203270726) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205152083120300038) (lf 3408193) (lf 7453250299084138692628) (lf 9740205152083120300038)) (node (lf 1384489) (lf 954868683447631936) (lf 1384489) (lf 1384489)) (node (lf 55531042086981) (lf 7084387488397454164012) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556818512) (lf 131948912345160) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 11879456909) (lf 3449251) (lf 7969759143044550311974) (lf 11879456909)) (node (lf 97318390243469) (lf 116554944118795) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1008905279020531764) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 1053968763756265572) (lf 15772246187) (lf 15772246187))) (node (node (lf 14563844233) (lf 1035920280117379083) (lf 14563844233) (lf 14563844233)) (node (lf 12550856883) (lf 1117021358502264843) (lf 12550856883) (lf 12550856883)) (node (lf 5704933443) (lf 8633995060882726027318) (lf 5704933443) (lf 5704933443)) (node (lf 2007253) (lf 765696607303057434) (lf 2007253) (lf 2007253))) (node (node (lf 12953297041) (lf 1035926879670681652) (lf 12953297041) (lf 12953297041)) (node (lf 104466155454634) (lf 7822230227550390878248) (lf 104466155454634) (lf 104466155454634)) (node (lf 12691792317210438565960) (lf 1053947873035092032) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3227925) (lf 7010456377123196321800) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 7969903241739952013320) (lf 1204359)) (node (lf 12013854883) (lf 981884783385329718) (lf 12013854883) (lf 12013854883)) (node (lf 96111964126363120197550110) (lf 7896071247040891846696) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610379350219) (lf 8486511185782886891584) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 95118293082253) (lf 3490133) (lf 7305766419586253045782) (lf 95118293082253)) (node (lf 97318121824393) (lf 112155286896651) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023044291) (lf 918828888695078956) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772442787) (lf 8265105231896812109908) (lf 15772442787) (lf 15772442787))) (node (node (lf 7748434236364146507923) (lf 837755301926486044) (lf 7453376411968333201450) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 1008926169741606923) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898083468) (lf 9150548929844295155764) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15772475567) (lf 1103490769484300296) (lf 15772475567) (lf 15772475567))) (node (node (lf 8043618172539944263818) (lf 963864884028997643) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3691405335) (lf 8855247889082935050268) (lf 3691405335) (lf 3691405335)) (node (lf 12544308434414017740820) (lf 1035927976699265078) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147481) (lf 1103486373450989606) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 7453232280287582666764) (lf 2483134469)) (node (lf 99517413531813) (lf 864793392096739386) (lf 99517413531813) (lf 99517413531813)) (node (lf 7084410014100092207262) (lf 9150548923247225389096) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101305037) (lf 1080976068271767624) (lf 15101305037) (lf 15101305037))) (node (node (lf 647179) (lf 3408225) (lf 7010528444612839030810) (lf 647179)) (node (lf 129204361732267) (lf 131948912115723) (lf 129204361732267) (lf 129204361732267)) (node (lf 4899528713) (lf 7527091336166825705524) (lf 4899528713) (lf 4899528713)) (node (lf 8121098343) (lf 9150621005030519259220) (lf 8121098343) (lf 8121098343))) (node (node (lf 12147925125) (lf 1080949679992307723) (lf 7969885260326791331908) (lf 12147925125)) (node (lf 106114751783081) (lf 1035951068926492768) (lf 106114751783081) (lf 106114751783081)) (node (lf 44535523156041) (lf 9150639001836842729524) (lf 44535523156041) (lf 44535523156041)) (node (lf 958547) (lf 909804098395127820) (lf 958547) (lf 958547))) (node (node (lf 121506572181645) (lf 819754091852234763) (lf 121506572181645) (lf 121506572181645)) (node (lf 3691421737) (lf 864776897073512476) (lf 3691421737) (lf 3691421737)) (node (lf 52232641372183) (lf 102261292859450) (lf 52232641372183) (lf 52232641372183)) (node (lf 1827007) (lf 1103500667773452336) (lf 1827007) (lf 1827007)))) (node (node (node (lf 188423) (lf 3309881) (lf 7969903243938975268876) (lf 188423)) (node (lf 88859811120685952352403462) (lf 1035930178205564986) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15235342531) (lf 810742497637990444) (lf 15235342531) (lf 15235342531)) (node (lf 15101321423) (lf 119853479051336) (lf 15101321423) (lf 15101321423))) (node (node (lf 1695903) (lf 3506539) (lf 7453232293481722200100) (lf 1695903)) (node (lf 26941055082509) (lf 1080976070084001868) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206375243971) (lf 7896071253637961613364) (lf 129206375243971) (lf 129206375243971)) (node (lf 13282196226605658472488) (lf 1080983764853358682) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 14429708439) (lf 92368037019688) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827497287824) (lf 136347495727115) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 123709085556881) (lf 9150449851752004452406) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 1103500665894404116) (lf 2023635) (lf 2023635))) (node (node (lf 12819095703) (lf 963869282075574283) (lf 12819095703) (lf 12819095703)) (node (lf 34638576115755) (lf 9150593952646429409308) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798001593970114710) (lf 1080966172667314234) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 1103503967784779846) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1138699) (lf 3178821) (lf 7969849205141493235732) (lf 1138699)) (node (lf 2751782949) (lf 981890281211904064) (lf 2751782949) (lf 2751782949)) (node (lf 117111747289221) (lf 864785691287486508) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321433) (lf 1117019159478976584) (lf 15101321433) (lf 15101321433))) (node (node (lf 14026940553) (lf 3391869) (lf 7969849215037097885734) (lf 14026940553)) (node (lf 792728653582860428) (lf 1053958868151468043) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1495237412451287052) (lf 1080962874132201524) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726061) (lf 1117021358502264932) (lf 15906726061) (lf 15906726061))) (node (node (lf 32437673631771) (lf 1116985075625295912) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550824083) (lf 1117024658312331376) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 954863183272247350) (lf 6107586627) (lf 6107586627)) (node (lf 8121147479) (lf 1103492969715548186) (lf 8121147479) (lf 8121147479))) (node (node (lf 1843345) (lf 1080962875676033076) (lf 1843345) (lf 1843345)) (node (lf 855786745484361882) (lf 8855247895680004816936) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564384981) (lf 8633995066380284166208) (lf 14564384981) (lf 14564384981)) (node (lf 3211543) (lf 7453223270889304653832) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335435) (lf 3309861) (lf 7453151215494289850380) (lf 1335435)) (node (lf 8338730055520019054755) (lf 100064618643510) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691405471) (lf 954855485617012776) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245066907) (lf 1035933474257403968) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 112710479093893) (lf 3490135) (lf 7674728322658879438870) (lf 112710479093893)) (node (lf 792726454291169416) (lf 119856096297032) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1035945575395639430) (lf 9150539918246993887276) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13134604253569890156580) (lf 981901273710936148) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 46732801187861) (lf 918820095219302428) (lf 8191264189316566958122) (lf 46732801187861)) (node (lf 1433767) (lf 1035947767908483083) (lf 1433767) (lf 1433767)) (node (lf 5302214727) (lf 1008905279289163828) (lf 5302214727) (lf 5302214727)) (node (lf 1892527) (lf 1103503963624030216) (lf 1892527) (lf 1892527))) (node (node (lf 15944730714125) (lf 1008900880973791243) (lf 15944730714125) (lf 15944730714125)) (node (lf 3691307031) (lf 7822239228152575868956) (lf 3691307031) (lf 3691307031)) (node (lf 119311307415701) (lf 8855473083357955145782) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905708437720) (lf 909818392448942118) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 9463472261) (lf 3211569) (lf 7674611223571009454092) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 102259413696523) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575601) (lf 1080956277062664232) (lf 12953575601) (lf 12953575601)) (node (lf 14832738461) (lf 116554944118856) (lf 14832738461) (lf 14832738461))) (node (node (lf 1187979) (lf 3514795) (lf 7674611231267590848538) (lf 1187979)) (node (lf 6862972516324592599178) (lf 136347495497739) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973286981) (lf 8264961099116549947444) (lf 5973286981) (lf 5973286981)) (node (lf 8121016361) (lf 9150593984532266614870) (lf 8121016361) (lf 8121016361))) (node (node (lf 117108525670533) (lf 1116978478823964700) (lf 7674755370644922777670) (lf 117108525670533)) (node (lf 97318390276241) (lf 1080987065200279648) (lf 97318390276241) (lf 97318390276241)) (node (lf 62127843418185) (lf 837769592960401462) (lf 62127843418185) (lf 62127843418185)) (node (lf 974931) (lf 936825696562053132) (lf 974931) (lf 974931))) (node (node (lf 4228112411) (lf 864790093561856052) (lf 4228112411) (lf 4228112411)) (node (lf 8120623145) (lf 963856087936204828) (lf 8120623145) (lf 8120623145)) (node (lf 119311441748167) (lf 918836585276473402) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227907) (lf 909831586588475454) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1237127) (lf 3506491) (lf 7453178241490100633620) (lf 1237127)) (node (lf 127005338443943) (lf 1116994971229945914) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 7084369473998944649260) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 1117012562409111624) (lf 14967070879) (lf 14967070879))) (node (node (lf 1140957193) (lf 3457393) (lf 7969849213937586257956) (lf 1140957193)) (node (lf 11068316686594672508940) (lf 963886877550231636) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8043708269824413548682) (lf 8486367063997741006900) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630370142498865194) (lf 9150666044325327929434) (lf 1630370142498865194) (lf 1630370142498865194))) (node (node (lf 1237141) (lf 954855489308098600) (lf 1237141) (lf 1237141)) (node (lf 3959857203) (lf 1080990361923141643) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322190992) (lf 981884780365283382) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1728691) (lf 1103486372377247766) (lf 1728691) (lf 1728691))) (node (node (lf 12953313437) (lf 981883684142137396) (lf 12953313437) (lf 12953313437)) (node (lf 94905178124558541550665754) (lf 1116978477548732444) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882133) (lf 9150666026733141884986) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 1103503968992739416) (lf 3293453) (lf 3293453)))) (node (node (node (lf 614411) (lf 3375437) (lf 7969903248337021779988) (lf 614411)) (node (lf 335911) (lf 105562176782400) (lf 335911) (lf 335911)) (node (lf 116561454579844) (lf 8265006130714777223212) (lf 116561454579844) (lf 116561454579844)) (node (lf 15101272273) (lf 8855392030659290234956) (lf 15101272273) (lf 15101272273))) (node (node (lf 1204243) (lf 3506557) (lf 7453376409769309945894) (lf 1204243)) (node (lf 1062946280693858444) (lf 1117009265149542484) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886871749) (lf 7896161325630509187124) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218401956012) (lf 9150666053121420951658) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 85231410240267290920763402) (lf 810742500255236140) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094074901) (lf 6641602571436743295004) (lf 4094074901) (lf 4094074901)) (node (lf 14295916691) (lf 8265105215404137693238) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 1103475378200330276) (lf 7986667575) (lf 7986667575))) (node (node (lf 1335331) (lf 1116991671687872523) (lf 1335331) (lf 1335331)) (node (lf 4094124061) (lf 819747495990444072) (lf 4094124061) (lf 4094124061)) (node (lf 15101272277) (lf 8486457142587358347328) (lf 15101272277) (lf 15101272277)) (node (lf 3326231) (lf 7453250292487068925960) (lf 3326231) (lf 3326231)))))))
set_option maxRecDepth 524288 in
private def p40170 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43b47fe90b1211a4abc19247fb80fa020415982b104060b2491b90d6864b06fc072805507b201f418392650fea1fec3fc88f111b623b43e592891062219c158832524e54a2602a807d244e22cc419928905654ab6957830d25663fc4861908501ca09ec95652b3861a016403d81bf257a0f6410282b3105e20b447688f3104a21948ff92b324e54af695e910a8947018c25152bd861a06fc8478fff24ef09ec93b525f8566201e92f8806a57703ec2b052b184f24ac295cd0f52242400c84c830501ca09ec95bc1bd24170e7c90552b58876442a959c43b256309f480052af87320e6c84652ad8386482a955c8f11001494e005925310514aa6012801108fd01d602e8074a54f0424014517d808645f2952c35f07f6459a951c1cb01b54a861068242a53f05942e847e78fce02f2937c05924dd4a7607e852301b54a6e07e92998a4a036a94bc26f00e91fc646d87f0a52b21e43e5406f80aa01ba949c30923fd4a46042830f01b5138e04384e2a51f0d1c06d521f817a487c0a544e7810e139a946c0610622036a945c6670a954a260028066a50f0e9490552858592090a941c02d01254a0691e882ea4ff156406d525580aa00c41019255056549f60aa83aca4f70f6c8b352798fc202f293bc0e5241549d602a82750062019a939c3d9082d49c691e8840a417015491388b31052093c00480052415489e02a87d30ffa489a421c84323fd21a646d8868a4df04140de807d07b20e940bf926524422012936c8b3106549ae10782fa90fb21ac43e47e38fc602f2908c3d9017a48440bf4889817a151c44487e0a4d3015406f808f00d2499e91e87daa4cb04140a452638ae2191430748df80c2237a930ced3099e3a2a92fc8db10614976157808f24b720cc45987dea4b303bc1778350a4af020407782ef246d4956419800b24a722cc3e052518bae059c2e648df8622237a453c8f9114d493e910882e8fd31fa405e489191f222428d2c82b234a0caa436c25d075521664368858a49b03b48fc524b87be1f263e48858a493059415152478a4e036a922c3810459490e075922ea41f0abc05e920f10594906478882aa47f23b4412523d91da1f3a90ac05904f6485291dc90310b148e647987d8a2cf1d2c3d3916711c523ee47d87a6a46f0124052523580fa01641029229055e208c919c8f3105948c602c9228a45f020401f80a4a45b00fc02081b8a4571f9405e5229840a0942421c843104d486e02b802d01be486a913c06700060522912c08f06561f64479883ea447021c29080daa44323b43fc521f8ff223b43f24843a34205223e1c7c3108547e604081b123f1487647887f4a437019c8fdc0bd23f61f2a90cc8db100d481e9038820a42f06f40a45215805e019a909c8f11041200e479880290f323c443c52119006483e47987e2832f020c0cb520d8ff6236c413520b8292019c904c7f5240f23c43e5520591e61fb2124c0850491465e0439196a407015c0a452019032080c1c0803b045923463e18828858723e4468424986320b0a120c241002609220cdc083033547fe102824e8337043c0cd51fd865602f441e91fb91e21f828fcc0470149237e10682648f8f1f1c46f5175808a45d28fbc5350a191e7e041819a8beb1dbc2fa879ea3eb085c10c8760a3e71e048f8c601238d47be3b787aea3db05641d751eb8132145a8f4c1790345479e09991d18ee247428f2c0fb03f91f263e488f591ea1e9a8f1d1db0cd547863bd84890b7147461b3838a91ef1e9c33791d111ed477e3c391c6a3bb19b48edc8b70f8b1f1447b87a6a3b30844014486d8f9221b28ebc66d0ed215ac45c88930b29475633591d39122474647c88b6a39f1dbc2bc85f70c7a04d42d151cd8ede0da409d838aa39718c43d751c98f0a17ec8e3c76d0f3d2396472874aa38b203c449c8ef1125229645289031015470e3b687830f39470645688bf10bd46fe44791bd920622928ddc0f906a146e6307874b115223bc472489b9206226a8dbc3f107e60dd416051b5a36a1d82422c8ef10890cee1a7833b01b546d601180250d3146ce10e831b0581159e18b82c08abb15740638566a3631da42ee856b0b2546be008802508f546b61f883f5010a083c18c82c0a35710841f845d588a617528d4c0870a52114c27343898ee20e228d3d1a7203612bc80951a7898a12cc80851a591e220f28d1c8f110c5468646d87faa33f0da41c4519d819a034c014519b8f4e230c47788fa842308441098760a333018c294849aa32f14ac27351958e620c548c9c53301b5464631b8512a31f1d543ad85d0a31b14948c5c1cf0cc922c647888b0a31318dc28b51878182033c0fe51858dfa1eba8c1c76d0f021e7a8c0c6790a4a15928bfc0d503f945f602e80f5053201d2444c8f1111145ee094823500511756043852909bd173e2ea87570b9d19f633e87aea2f3148c8bbc063089612728bac05d01ee01d28b9c523093545c637e875122df18fc3d7516d8f46133c8b5c60d22d31e9c4529167920623d28b2c215057d458e3d184cf0dc1458616e915f8f4e20dc47088fca2bb1d448adc6fd22b318dc3d751578ebe1d5c13083aea2ab1e8c2678612a2a704540ca51518afa15fc014514f8f4a0d9420783f907b9453610a831704d9452e3d186450ae218328a4c3bd078e301a8a3c32905b9451629f85431d11) (ReplayFast.packedGroup 6 0x1e8436f46dd8f421b7230ac7a30c2918463d186108c1b1e8c306469f8ece1a7a0bfc07b02fd093e02c824e812701e4049409580f20252157c07d055d060603d81808923016c248408f80f2023a247c05b091d094e02c825284af016412b425180b2094212ac05904a9052e02b814a829b015c0a6409180f2024246ac54109e50e163b583848b331da42cc45978ed2165a2cac7690b290ace03e82b287bb1e941ee46138f46184a307c7a30c1d0f963d283e487c71e941f143e18f4a0f821efc7a507bd164e3b48592856301f4158418380f6060a467c403228d230e47788e4913b23bc44e484f91de213a45fc8ef1185203647c880c8f7f23b43df481d91da20723f7c8ed0fdd21ce47892788f7723c43dd487190e621c2430c87310c1212e439884a907721cc41d481590e620520e3c8bf038d22f645f88bc915b22fc456489f917e227a44bc8bf112d221645f8884902722fc409444991c21122466c8e111a9220e4708882918b238446247c192061f02451c903119d21ae43588a2911b21ac44648b39166233242bc8b310ad207e459881e9143236c450485591b621523dec8f30f79206e479881a8f4f24043d348e791fe1e9a471c8fd0f4d1d2e475874a90eb23a43a5481791ce1d2a3e0c8e30e95112643a8448838f205c0e3400b8f82002a3dfc7bf00151ef63de800a8f771eec005441787b206fc1858416a33f01649495199820a015c90b51818f46498a2fac7850be945ce04291b28acf02142b3516580c645ca8a9c0fb2301137e04384de815b020405640a9810202a21c6c77107190996030826489c3021c27044e5810e1392136c06104d909a6030826884cf0184133426b80c209aa163c085058d0afe04282be85830214160514d810a4592162c0850589168e3b785a2893b018c24e415d80be0572053c081014d029604080a48157020405545a98ede16a22d2c76f0b4916863b785a08b4f1dbc2d3438b8ee20e2a1c7c771071d1e763b6879c905b020c8a94195810606520c9c083032506660418198893f018c24f44a180c6128224dc063093520963c191c68ff31dc48cf47f588a646623f2c061229902f601f80eb00ba4a5c19290b102e2441c0e680eb00ba02040de805721e243b4181807d0fda0b24917819d036a07b43fa87f911da1f943ec80bc900314243d747f980ba04140de80570ff220040a5803d0b5616cc2da90f9221243fc225852f09351fd60b89107039a01748588105037a015c8768303105a052c3fa88f1107a2094197482d8b5616cc2da910921fe14bc8c586290b0e126a3f6c1cd01d60204878830300fa1fb421c882d056244861e88843864210da416c05d105a23cc41f882b904a0cb23f6c0eb00ba0204878830300fa1fb2412c725220a20861909246900304140de80570fde1fe409083b524c91fb60e681bd00ae47f43ecc51908330c8406d4325864a10643ec90f48fc3469415747d9a21a0814863807b22420c140af90750fb2411c07082cf006a067c92e47d9a18e057c83a8103221a081403d9121060a01647df8fbb010203b40b2900301ca09ec01792150f961f3447888f30f76208441587ed001648a48ff82af0d161df41ca82c905960b3486e8049014a1f3e0ce8539824615bc8b34419864a210c20c8801104a42f481e815f20de067c8768fff04f6039402c81bf00f600bc18392150f961f343e788f111e623b43f087d9108202f40488539256a0cba29cc4e90a321c8c29c92bb223520960af830700fa209482f90b11fe240b410282cf055e4ab641788ed0f9e47e2412c07d02be0c1c0df83d9104a0814159882f11da4ab2431cfe5033e3f8a412c07d206e41b41678103033e0ac4403817e8833210c20c8801a18643c4885807b07b20c3410288248833210c1928801217a3ffc87680e5037e0c1c0af92b520de0e6490a87cb11e2218c20c525f8dea1eba41bc8e1106d2096159882f11da2092400c07d060e210c1928801040a057c95688ed105e0acc1ec8ff120be47e4903925ea55b0c1c412c82524bf01641cc92b123fd47e6072921490a3142433e480181da01f41838843064a3ff4858805501ca06fc1ec815f20da0a2c017810300ce1f2c4788801105605fc0ce87fa9087059419248338dfa0be2404c07d037e0f6492f817e864b0c9440490f52242443484c90c7020a06f41828059073e09e4421482985924932404c809218643c4885909500f60f641868205056620bc47687f924e520268fc880910a20c1c03e820510524ab48424829840a01f402c8307074a20cc1d2820500fa016418383d910520aca419d02d059e0abc414c829105d202618390ed2162423481b807d037e0f6408282cf056220cc459880902fe067c91bc16b20d947e691b91f910a342f4428908ea5131bf42864851874a49cc3fa88f110a24ad413c83cd02e21e6c88e51f9860e4acc84281c3074a0522414c8ed104a4a220a4c20500fa0164075827923fe20a441288b311da1ff44178149055e040416491f920bd4ace102807d060e4ab61ec82b3105e23b44128059060e4abc944c27923fd49ce0df8059074a499291bd2372161463633c918ca46f423402b81bf21da0f64075830724e606743fd9237105d49ce846810500ae06fc1ec807d02fe201491bc8ed0ff24abc9324325864a4ae48634867804e091a192d2ad21e2)) (q (ReplayFast.packedGroup 6 0xabc8fc806f12060b2405490a30a0a416c83e816710613e1e1968049039a03941028303049e48c41c886a121461f3c3e587d324821f0c159921522411f3e8fc87cf02ce416a3e7c0e523f201bc481907f098e12d483e917920f50cb616581cd040a0164181807d2146422c0b3815f21d20cb483382c9059a040c8fc802f0f961f343e887bb24264814450824f24620e443be83950d161f3c008804b02ba43842d58591098204941dc85f08f9f3e2c7c380ed0f9e0292481c0e523f2019c01990789063131c83f432d81ca081418185af055e4ab4833403991e620ba005c0bd0016038401c8fe305eb059492d40e982be407a01cc00b01d2037405e80391e324054196804905ea0b2405280a9036a200217ac325017a00e4196820506060abc4178831247e4864127839121463fa40af8fe5020603a480a81cd0162037417a819d03d6469217ac0491e32029405382f512050cb6807832d1fc9403e8bd8ff6807305ac01f80e901ba02f401c8165007a403c0da921b05ea142628480a8a437428c90d500f82ca00f401f80a7091b141c851922e807b428c853403982ca428c845917b20b5002e05e803d040a0164181807d246a3f8c16788db055e1a84417926d24421f7c932815f1fd206f4082814b0fd216ac2468519201e128c221844b001600e480452659fc6218c4448fe4a4c721c43d3523582d648d292ec82710aa0f2291ac16524b60b3c91a525ba146409291ac20506060abc93687df2146416c8129225806a067c0475217864214c406d4889806a023a01ec0bd007a1f860b5832d82be428c7f4403d817a0c941968fe522f63fdc02480ed0206428c7f4803d059202a4274805f039a020402c8167202e1f8441090148fc30c0c03e832101b6146429985312032403c0e08669095a222201ed17b1fee3c640768205060601f415787e1105e10e43f7923f049e0ed490b819d036a048401e92252011485e0248f1901da07340fe80a5014e18dc90b432d81da0c940e68081017a00fc19682c9248602a40da816502e2428c91a90a90f36486c37a86f923063bfa92ad19b0d3d48d602e87251042429a917cf651002429a913d05b21470e7c41fd19f241a4662196c325017a0814181807d11b60abc3f0882f24661fbc91f883f049e0cb4913839f076a48a40818121007a1a8439286a502ca42748539179214548a60b2905aa44f081418182af105e48fc127807d0fc210e401f80ed039a067492181fd014e059431b86fd073e486e7b287ae913f227c43a484181d601d23f6c30300fa0cac3f08841000a1fb28ffc0f10a0a02a2478c4c70962441c87f859f11db112c23f45af840600c48d943a38dee0bea145c0370406023c92d82ae84170b240ce9242817b02f481b82cf01c2082c145816b20da067c0818035011e1f6c3f7922102ca42348cc83b70241082e81b80e1059e0c0c105906d033e00d4478808f0fb648f41d180671ff90e8e81b906d006a03840cf808f0fb648843f7810302ca048484683b52331082e81b80e1059e3e7c7cd830302d63ff4016815f02da019c84691070f9606f40828649243a49041cb83a302960ac415785af07aa082c8b3482b837a23b41e6c51d064f1edc88440bd851a02f2145c28b1ff902f605e8391064a07347ce8303105641b4081917b21ae01248ff80e901ca44147fe817102ca441c84691990fee1ff4902923310ae0f3421c8327055e001490d819d0246162c2c890f90a0a120a90dc04901da2146053885103f947fe0248103072203b404081cd060601f48ff8ffd005e019c3e587cd0fa6487490287c3233242340b39107242a486c0da80a70c6e07f290dc0ed1f3a486c0ce81230b2243e4912c50b0f5d1146228844f0ec1142e02482f50a1602a290dc04901da3e74052921785ea1eba90ac0ed087207ac19582c9014947fe1c881cd00ba05948468057037a46648d087e70a3210cc06d482b860649340b582c91ffa057c072908d037a489c8cc926d23420abc3e8800500cd19260339209233102f605e8ffd051602f47fe80e501da0c9416590d70092192483681b1014e47fc0b6806700de441c01984c721f214148824649a1ae012407280ed010207347ce8103005e019c3e687d3240a1f0c8ff819d036a048c324908d00be059c883859121f220ac16480a90a161eba415c303105547fe3e987c3009203b40e68f9d0606029405382c905ea0cac21c915903f9192601780e500ce1f34902810302420dfc09187cb2556487402a8f9f1f360c0c03e81bd029621cc0c0856b0c9245aa165c0e5060600c4165820323670abc41787eda47a019a05ec28d064a07340b5906d02061fb40ce81b502ca42340de80bd01d244140b8910703d646cc0a585ab0b6616d488490ff231a45942c38628a3671fdc40191a5a24205fa8bdc3030596451e01d89008fdb3e7401f80ed2486029c16481650dfa42343f680e9220a240e28387ae9203080c1c082af045a207441748ff833e0ec247ec0fb0abd23e644288e691e748fc8cf43b1820620221d4c3a90eb20ec21e6c79b07991f8618187e090cf005443348f180f24892477c07d24a923b603c921a91d704dc8bd480986162022474c07924d12396031929c91c301e494148db861248d2035c05500d5019e02a806680db0154036406980aa01a2370c7a10dc11b8e3d086e28dbf) (q (ReplayFast.packedGroup 6 0x39c8828505098643e23fdc04905de08fa165c3d9037e05fa05ac00b01de02041058ffd21da42c40ce925721ae00c440e90f5062610fc0e681fd0cce2fec05980b1016a039c88288e50cf219fc87f9109220e12d42d8806d0f96490445882cb0ff52fee018820300aa019c233906d02da057c8838c472119119e3e6881b240a1f2c03d810307021eec116822f024a0b242338bfa988f04140de8067064f1f2c90e814b0b660c9a40ecffd24ae435c01880ef1f3a0c2c1ec87fb105e48f4033806d01ce441440e906d249a011c83d88ef85e61eba40ec7fb105e2074018820302060e0448088ef045e0b242318bfb814a012c87c46698f3624fa105c00b04160a1c334487d8df60bf220fc41f01b521ae17886f10eba084c1c58244902f0c4c0ed929a8fb300fc18980f50532495c17783530152192e37c916e864b076c79b42cb82f2192a105c00b21da42c4105843f039a0c9481b817102ca05ac846906d059602cc3348705806a205a165c19f020a441c18980f500ba0b2c86b829906ae460c3cd8c4712f61c1406d42cb806a0b4c1654669a2fa435a192c43f062603d47ce816b20da0c94059866921ae0a6492c4669807e10fc18980f50076240416492430bdf02a41aa81b50a8f1be43d74325a16205948468105037a05c4883805d039a020406d8519007e3cdc29385312212441487f85b30cd212b40a587ff10fa2234435848f0a8e17bc221844509d2162c23d90f8841743b4858800b21ea0f641059037064a435c14c816507524abc1f98bfa864b080c47f9236841742c487a81bf21da0f64005816502d64234957906d020a480c10587f721ae200c92b819d02fd082e101830b020600ec404820b1201002e00590c321e20c9488f90012562442c85190950fb2037407380df2252411404088208fb3081403d830900b21f64822802d00ce1f2c3e692412472481415782d302be436c8398103033e1eec09180910886162c2748465224644ae028847a8fb3075c02f82050612016404080ed0fb23cdc89547d981da020403d81c10fb21f8c43992330f960abc03382c9005e493483951b3805e019a410c1d700be208288fc00b21e203cc88f826f04e6436c8c9c04300e9447e005910b21e2430c85181652129205e1698900860700ec13cc3810241071e228847e817b1f241ee400b817a002c13c90bd060a0c940e681c701ba0384072903d1ffe02040a4805d05b21a9490b9116838f0c9405e800b217a071c181903d102e07043db911ea1ab112c24d481784f23ffc01680670f9a481491c87cb25560c1495b908f00f60164206887302ce057c88e906f0206067c0c0817f0242048c048856d07f60df42c883dd10ba217c44188ad09e614743064303801602f418290bd04f2071c7ff92b7211e017c19281cd010203b418181c11e6e447a224c449102d3cde190919291e714bc8d9439580f6016401580470092012c033906f21b244443e6810304020e04902881b0f7a0494233822e860703b4040830504f24adc847805f039a01ec02c815f20de47e43e587d910e5071e00590bd0606071a165c381011e04843f787da838f002c0e3903d017a42f4192840d02ca05ac84782cb20dd0b661cf9199241a0952165c035033e040c13c8fa91f5a0c141cf91990fee1ff491c9205100623440478121024606040bf824f04aa0b641be856d07ba08243518f36838f0c9405e800b217a0c140e382cb060706f40a442cb839a05ac8378103010203cc03d8059060648ac91082ca860701743ec42cba40605220e3c39f02930594847400b817a08141828149059e0abc417923f247a02240058279233e0e7c842815f060605947f84149817a002c13c902d040a0c140a4924d0592057c1579085105e0e7c4794149801640b405e8279064a43547f882cb215a01240a480bb016203b41028305081a417c8fc87cb0faa484c920888d233e0abc159839f072a0b24166908507be0294054885f09d2071c90590d102ce434c26386690a8d482e0da8f77100143560a491a5083307143db90d4829309e4182814902d63fc40af80e5241642120a4c41901ca05247f84419a0be03b40e68279010201f4182805902923fc48fc87cb242621cc8cf8519073e421402f8418a367172c2504149829246960b2908482930c141cf8148a2f749748cf5121873e4662145c2d3051542a61af83dca0ff18ec2d140bda16202f4876507b81e206dc28380a6a0f3112c2e0849aa0cf112c23d500f804e11f27c5c21104853e1e3b687ae9e6f21843a5490389d2152246dc7b72031002e05e8279001521460af925a8f9f081490992410743093c159832d87220f4421b430381ca47e4033802d203d002e196800b01ca02f410283030742057c92d82cf005a46ca29cc4cb0992415c33f905487430cb400580e5017a081402c830300fa428c3e782cd059e3cdc79d901f020600bc8fc87cb0f9a48f490992410f764814127923105661a2c1d083950a721a842218519091612748294539a45605dc29c47cf840a0c0c46d82af0d4220bc91e87ce900f05fc40382b2865b002c05e832d064920c610882468fdb14c48bb432d81da0734072820506060cb40248831249a06c40af816d05921fb41578439105e48f403790a31eca42a442884c7007920c6196804901da039410283031f0e208c46892330fa6) (ReplayFast.packedGroup 6 0xc4c21f80bb0cd23fa40eb87cf0dae017c36c83a10a32036c0af800f003e1fac3eb8fe305163fdc7f29265020600d4164812106f6091a36cc43f1e320c4c04085ef01b63fdc28c82730742070479b90188daf10fc0eb8313061206740af81671fca218c80b810324ae3fdc139803b07021f3c48087eb05920494052859100964022334c27f214502ee33480ba8cfb428c845466982ca10fc1898309040a19a4137816b06a20b24157882f24da48843ef92250cf7448482d4669839a10fc18983090f9e1f5c2a6828b05e2422c14c816b06a2416c16488888a9b067c0b592268a6f09cc84540bb82ca02ea1d0c309040a01f402c922b0fd248fc93683a08177073421f8313061202ec0ce82f1204a3d940d885ef20b6422c081827306061f3c3f542f1839a10fc1898309040a06f4082880707a210dc1c8883f05e2466205dc1cd087e0c4c184816b0176409482d92572486422c1648273228d02ee184820500b206f405d925b22420bc613787f706a248cc16482ae8177017403e80812486036c1648519241d02d600580f90012002c05a90c71fe202ec17891a5073206c482f81c30202480c3fe88d10a1709fc8cf40bb81760bc681691a5074a070c12bc25705ab05ac82f42578612081403e8059006a040490187f70ffa46843de88d10fce110c12b851909161a8424e90cc81770c241029257248642b41648273055e0e6401c40b5801202d4102846705aa400c47f926f01750b56184828b05aa437402182f085ab081447f926f05a9119e0448309040a067c20b900310c60f64159882f244249cc0af8fe8882f105c0b59074882f0c2410283d9056620bc910927305ab05940b5905a85530c5406d420b862a496205ac2a90012081405a9003101249bc08180bb9fd2057c7f240b58552002405a904724de082a05ac2a900120c24102800b016a02ec0d882cb05aa20bc15782c9064e020402e830900fa01640de90a3245609bc28c835103c6036a178c2f1064f059484c42f1a14609bc03a42d5a442059405c42cb840a2024937810324510ac61cc919e855302d40ce80090612081403e80590176400c7f183d9037e0204159882f246648843f192730a323fa413cc05f254502ee0048309040a002c05d904707b20acc417922124e6082e0b2902481770c24102925724860b24157882f244248fc0b280b924e64abc8458273233d02e68909098816b0c540054009801642c4876820b1ffa02d481b800905620c4c06f802d01f210fc05d82cb017209e43e587cd255648e404782a902fe041417842cb801643b410580b5206e002405d843f01f242c47fe82b10626037c0168f9d05160b2c86b81b305aa1f3491c808f05920d441aa826f064e44141e6c72f0f5d0c9e858882b05e3057c84642d59f3a019c137835105e21eba05dc43f01f242c47fe82b10626037c016906d020602ec05c832704f3019c034826f06ae1cb42649104817742c47fe906d020610fc07c82b10626037c016828b04f21f2c3e687d30faa48e490288b3111a023c048812305920b541a8835504de1c8c20b80df00aa3e7c7cd882b099213c484683cd0176152c0b391070bd223ec36c86d7117e1a1434f43cd80f60f34439427981be00b413c43278f961f34955923902fe0aa404742cb81f2073421f81fd05620c4c06f802d0516435c16587cd0faa48e4446808f05920d441aa826f0e460c9c882867f220e460c265879b17950c9e0e681fd0cce037c41584c9211a152c02f81670a32036c88391830cd10b2e07c8f9d00ce01a4137835105e219f43d791050cf6131c88342b181be00b40cf906d02da057c883908d037a041419382798522019a004c20b1ffa43b487a830b016a40dc06f82b10516435c01690b100121f2c034800304de1f5c048808f05920b2c8368467220a13a40df805500f63e7400580f90a16036428c83510fce21a413c450b81f2157c2b0872f0cf9119e02684bd11e243e2165c0090fd6040c47f8121024607fc1bd8469047e014487c42b1a16243d40df90ed07b20c2c1058ffd016a40dc06f802d00aa01ec7ce800b01f20b2c033806904de0a1486b831508ce0d4416482f1056248cc93687e30fbe146447084e90a6e441433e855e88cf42c481b819f20da013413790ed21ea0f64185827910ca48cc15982b103fe4a12165c0f9033e41b40ce90f5037e0f6418580df00aa01ec3e587d52482468c439888d05620b24046831504f20d5439182cb082f1cb488242cb899214742a691090cce073c0fe42798872105c0af92ae816b09e405a826f001603bc1058ffd21da42c47ce82cb036206d4836802f08ce43d4189843f11de0d42233c103001220243f581ff0406048486b837b0ff509e605a800b04163ff40ce82788597082c7fe80b5001609e692b828521ad06de28581b70f5d001631d87ae800700243e5806700060014404400987b20c2c95592410596002415940b5801603bc040820b1ffa43b48588f9d016a201487a8313087e07342f790d7006209e405980e7220a239487f8467036241b448082c905420d42233c031040601540fe867f220e12d403687cb08ce49048368829055d17be21f831301de495c02482ef0bdd09e603387cd240a2fec0d8906d020609e2402c0ef1ffa20740d8906d020600bc40482cb0406201486b923d00920bbc033806d0152)))) (q (q (ReplayFast.packedGroup 6 0x428c3f58fe90dae02d205cc8c311521832047c0dd01660c4c21f808f033a0bc405c826f02ca496429b40b9811e0674178843f039a0c4c3e787eb02ca112405a905a811f01740408313039a036c21f803f02ca07f492180a702e218dc179854f243609bc1ab91950d0100ae0158009000602cc0b5815f01d100ae00482050016000c059802b0172023a082c205007102e6165827f21460c9a047d00307623f92015c02b033a119c04780b902ca3f8a05cd25702ca09cc7fb408f840a03a4047820524ae490c16482af105e488405c92730a6d023e823808f204903a610290031fd2023e1ec9273249e0aca015c19d01d2119c015925705e900ae074819d08ce00ac0b2808e81d30814801803987b20e6401c82b2811f19f4047925b0076490c048c2c91201023e8018fe9074a20fa015c4171fc9000e001800b001200ac048808f20de42f413e8105011e41bc0d880e8820b40f401680670f9648740af810481d3023c837827d217a3eac077839524ae029405390d905920bcc100803124ea1f2c3e6921d10364484116908f06f6041c0028144811f09f420690bd0646040c01780670f961f349559239240a03a405a812102460dfc1be81bd207a023c16e8835247646f41ee817f030607042b6860c837b42f413e802f00ce1f3490280e9016a43647d585ee81d309f401780670f9a206c0ce819f207a03bc1ca9257014a43641648201248902460158003217a0024005910d061a09f495b908f0122057c8374091861a09f41cc8091256e423c0df807b1f523eb402c8323020600bc03387cb0f9a4aac90988732472481412782550a32082410386a3062a03a481e819f02fe0604047812307a615b416e883b0e9503a602f808101de4a8a048c20124ea481c127402b800600240058fff01d206f41898fff01ea42f41ea903d005610fc1a8816b217a40f404882c920de00d404787db02ca4884082d121211d02460cf816b20dd00ae14c90d9020a423c0158037040201ec02c81030702067c05a87eb0fe61fc43dd881f0fba110c11780910d3a13a4888804508f9041614c90d9006e080403d8059020a0e7c89087f70ffa1ef4468844304a61a843529117090f14c424e43d5a17a3ffc0b283d488330d9c1c443d59ffe3eac3ec90d90402020418980f500ba423c1cf91210ffa234412986a5222e14c41d0c1cd01b503a600580031ffe002407481bd84e605ea074c003001603a400441b780860a640b2816b075221ac60240e9a21a42f47ff80e902f745f486c40e99ffe0e641868201049e209c8d09273029102d6081830280df10e4037841921b101be1cc830d0402093c41391a110aa49cc1e4908f070200ae0b0906e8007002400580b5000603a4015902d04fa00b47bc8f75081a0c2410280670f96484c920919f05660abc1fe8365249500ae13e80ef01d23ddc015806f0f9649d403390ad006600bc92b90cb036e417a037c1bb06260c241d0402b81de0204189817b0f9649d4033806f215a00ac01982ef0152432c28284c921a105ee184807d00b2484c439919f0a320e7c12b908481d309f4074817b037a07040dd8313061202041ea843f0f9e1f2c037844900be121c40b84c907b5121e8758fdb0bdd112633e8f650bdd0f6e8738fd90bdd0f560dd8313061249d43e583a1887e1f3a0bdc27d02f50ac625b84cb0992414c82b90550896171c8b2417b82f603a61898309087e07343e787cb00ce00b401780e924b5095e02f81d701b505ee1898309087e07340bd87cb05021f3a0bdc1cd087e03bc040831324ea0a0403383a1005e146406d805f0cfa17bc92b81b11ea1000e05a8003001205ec863827d205a00b403387cb24260ac20bdd0c70612081413e8399233e208c46892330fa60abc03382c9005e493482f41778f16194c3dc4003801603e400140bba4ce0242001c0b5001209f405a80090612081403e80590016095c00181bf0176411c01680670f961f349209239240a0acc157817702f60b4c0af80910f76437483a84e90886048c2c58465225644b205dc1bf1f7e3eec184820500fa016419180890176493483a8103005e019c3e587cd242649043dd9205233e48c415982af0d161df41ed83d502ee048c2b787c1106a0c0c17142a9836a1eba001c00b001202d412b8309040a01f402c800305520acc3d283d907b63eec823802d00ce1f2c3e6921310e648e4902919f24621df4224815f20e91126955844885530c2403e8059105e48cc91e923f0fc6019c03792310a3200cc01684870d42412c8bb90528007002c00480b504ae0c2400180bb0551122e37a86f08553020402f830900fa01640e5924d20ea00bc03387cb10e6146415440038612081403e805907b2000c159819d105e48cc92b923d247e1f8c93a806700de48c428c8033090e1a84870917721c91126081819f0f76060404881230d16122c2bb8465089110660f5925684af0c24102841921320f6400182b3033a20bc91e927500ce422c016825688330c2495b4257a4ae409205dc2c905de16bc86e40b58012002c05a80bb1fe2469412b827322fa42b212bc419087e03d402e8313039a0e8428c80db010240b41cf825685170e7c8cf40bb81f202ec10283090cd23fa40eb805f062610fc36c828b04de0d4416482af24da1f7c3eb428b81760a2c0e088da8faf057c932428b8612) (q (ReplayFast.packedGroup 6 0x221403c807d0ece0d645ad86f7134e0dfc47382e10f4a08841148a550ff227b21bfc6f7134e0ff4201840714aa2a144f6836908421b9c1f7435980fe01f412943518e46049403f807911ae23344428351065b1bf437a89a716b62d1c3d0876711c60ff4201840714aa2a144f6836908421ee41f7831b0a661c82193c141071d04963c08b650f1a289c3ac812514aa0c9c03d8079077e0ee44b789ed07120e2c11b81190266269c497840b034d0c9e1b287a50eca01ec03e880b102a48ec3d383bf077a0f941fe896f150a10344d382a9867a1102092c2a90f162c2c3c08b650f1a289c3ac807b064e2a1421091ab07de1f941968b1f031e06440ae812486a32b3c174c54109e9049603f83bf077225bc220812513da0ba418786e90ff208cc160432d8bc60bc2193c78116ca1e341de8a2686071ed41f842f580f601e415842a98f022d943c68a2705520ef454242b1880a0692154c78b16161e045b285e30f1a1d343ac807b05520ac458f82f18c8a460416ac8a7059722dc33642b1944e01fc1588a5523560fbc3d7861d031e06443f2815d024b0494957839f21e90ace2378b4685630d943d7807b00f201f4319892f07fe0f8c42f881303490aa63c58b0b0f022d943c68a270e9a1d6403d807f00f201f420684270852108452a836507ca217c45683bf22960ee44b78b1f13da0e241c587af009a08dc1198129026618c405682bf032640a211fc07f00fa1c0c11f427380fe01f4379823e84a71a1c371423f8dc22d6a117c56d0c25082e44188108413020407680da840f18c431441ff8096029a0dec4e309ce11348c441b7839e03ec94c41b58ee209120bdc0330956124494a8068829300fc0534125a55e4262091c5810c4504860e8810f0325045637e8514820b187c41640e982260da40c940e38b0218b43268622816b04240e481ab03250256120824306d60e2a048c193032e0454311406f8c7647ba036c63d0f5d00ee18983548073194c340402b88ae11543b0400b80fa0c2c90840098c6e1432001c00b0012000c06e80b300563eac01c8fff01ce037c88d903d012a42f47d5803b0122436201dd06f005e0204100827500760c4c0e688e5222e00f625b86a500da481c128403b84ea0804837802f0206443401d908f07020e641278823104e234490288550fa604941e5806d0bd6059c88e403b874a49cc906824e807305ac0048003005600e481e827f217a02c4059800b20de067c01d8313087e07340bd8103040202d43f592ab242605fc196824e807700ac85e8039207a41bc0cf8035000602cc004800b0292443408183a524e61fdc3fe920511a20484127837b03fe080486c8299008606dc11f403982d6002c0048003005609fc85e8fab016641bc01e87d921b200ec1c08039033a02d43f5921d2242052201cc20102ca490c84782c90072448201ed10d073241bc037803d033a038c86c8201016a093c90987ea81c70a64105403d82ca495c921908f21b20b24939820100760e0401cc22d103e1ff2015c003016202cc06e8009001600ac07380df00723ddc868902d007a417c04ac04701d100f613e8081005e00f4189843f039a23943e790cd0f9612dc036403da18e00bc7bb8205007a42141cc919f1046234491987d3055e01b4164809501c606d418a83cd06a9038e05281670096434c26090ca812b3ddc21c917b070242b4048d257009206d4071403d874a04048cf920d240500e6001802b01be02bc05880b301ba00240058039007a09f4428408f84fa467a01ec281203e040c01e9047039a10fc189802f040a01643e787cb0fd601b492d808f033a201c09183d1086e0e448cf88230f7a1184158904a811f073421f853903f900f613e81048073000c01580e701ba002401c827d008e06c40af80a7091a00f201cc00300560024005803904fa0c4c04080e7040a02cc06e843f039a1f3c3e587eb1032023c017806d012a239404881bd033a0bc44108448837b495c872867d02ce12d4874409186260734059843f0f9e00bc08187eb00ca02440ce83028123073421f8313010202cc06e81fd0cfe05cc12b854f012202aa04ac10307b602d41c08901033a049411782c908da02940259138811f020483e90a31042416a01cc02b001209f4001802b01ce02bc05980dd0012002c0478039020600bc0828fbd037a025402490dd12020b2410482a90e5e07ac1ac40959f7a02cc06e80950552495c052809121b906f6017820500b206f4024804b21ba44b41c08901059208240ce8207060508267de80ab0a0e2002103c7eb0fe648143dd881f0f9a08bc231806c837b02547de806505420aa492b4039840a00e483a408f840a00e4898402b800602c4004802b1fe209fc16a808f073e4692047d19f104e46840b290850202480a015c0030012002c015827f0fc2023a074d07b01c71ebc04ac2f30a11023e1898205016202cc04780951fca218c7f1810301c6201c80a83d1087e073421b8391037a48fc285409582ca10fc1898205015e02cc06e805901d209bc1a882c9055e20bc93687ef24421f7c33d8103040e038c0cf803505e2048c3df8095214e11948ba909c840f448481240e98166037492d854d05e2416c382917d2115023e05980dd011e03a47f241bd8166037441782af0592060e396835481d33c64189843f039a17bc7fb82730f9e) (ReplayFast.packedGroup 6 0x2a2480c41b06de0fba478c8f111fe2fe43638d2c91ff1b443618bf291e334e446dcbf70d9634aa459c603230522c62ed91d6911315ac2ed859490d304cc1c548658c7a17ba431c13b0715214631a87ae907f18d42d0482f8b021892415c109032520a68e28594901b203445b48278f4e21841f048218af6168240fc6f30f5d207607885629033114c24e4809917e234a241c04f08f911e623c80150905201e07880a8900b1404226847a9003225c47347858f0a471a3fdc88309e91fce317857b0b451fc6110838e8fdf0da41fa47eb8e8a164a3f3c57b0b4d16be03c807d0b5d1f8e1b4838c8fc30da41c547df8c62028c0c681b88fbb05643c985d68fb70d9c36c47d98f260eb23ebc5790b491f3e8af82e08f7f238c46686e28e7315e42d1472f86ce0e32382c8a310691b663c9815907591b5e3b887ae8d470da4345c2bd07e919f63a987ae8cf718c426c86228cd318cc1ea450989aa188a232c8b70cd511863c981590bee17421eac18d0c490dfe4498594856720543d34273846e106209fc13f0b4d08fe45188f483e315ec3114125824a2cd40f888ad047e2c7c31682b304e60dfc5ad87a10cf50dfe3818273024a2cd411f8b1f0c5a1ebc0928b35047e2c7c31686510ea211943114273856607c445788611156233441b807900fa09cc5af837f16b61bdc4d382df06460ca4542850908810dfe0f888ab119a1932159c1f1115623341bf8125166a08fc58f862d03e222ac46683d4847f07c445588cd056608fc33483d588c20f52334c23f03e222ac466837f968e0d641bf8b5a847f0acc0f888ab119a08fc1ea42b383e222ac4418125166a01fc03c86370c6a2b3c57982b309ed08fe0f8823f16be1e8c456867b0cd21bdc4d3467b8f5e1d8c473466983e222bc40a88ab106e049459a807b00f201f416f8329150a07cc0d2892e8c9b01fc03e86e08a0f0cd4947423f83e222ac466823e865b1d443d741f1865a049459a850703e21d5c38787110f72241c03b81cd0c3307dc06d41f1865a049459a890700ee07c449783d38e221c3c0f043a58e22036a0f8c32d074a0f4c30c81f0874b0cb403d80790ee227b45a384090e0606945ad8811119a0d620f8c125166a0e943d741e183e2078406d43d3865a049459a8507074a1ebc1e986fb163e269c31283fd081629540c6892e8c3301ec03c827311b2185e40a81a48c2b05041c645ef826a168a2d7c32905bd15de37a91ee8adf20dc42e450780f601fc32186510ca62c7c58585710c2911261908720865b2d7c0928b35074a01fc03c807d07a62c7c328832d159e119431386230ea21d5c3dc844903a60c84483807f00f201f438c87af0dce082481e446596be0cb456785070dca11947c38b648a9b047c0d34539910e14de41d82e08a0f2d7c03f807900fa11265ad86e111ae2214224432d824a2cd4328832d0c4613642698b5f0e420c8428387b8865b049459a86510eae1ee4190832d07cb13642698720865b049459a86510eae1ee4190856907ca2bcc03f807d0a6e2d6c39086e10a4e234c4668681112617642c9845f065a143229bc75124bd0f965af83e50a0f1e045b284658d862d1a224c4f50a7e2ab21f2c125166a19442bd86230ede1ee4190852d0e421b943d743d3824a2cd41d2807b00fe08bc308861315e6190c2b4857116161e2c2f985cd0d0245e42d043a580f601fc3168635163e08bc5794351a476202a092c35100f601fc2248b5b07a604943d787710ede1d4c4f68af3168e10241fd840106b224bc52a8a8511ae46ac456818d045e2c7a092c3d3024a01ec03f807d0a0e236446b8861110a22b42328b1f0c22184c11786430e922bcc3dc863d081a24bc1f284050749141e22483d487a711245ad87a100fe01f41e985070a1723d445186e08a0f01ec03f807d0ed21cd439b8af30dc618bc46b8b1f115a184a1e9c3510a0e11245ad87a111ea228c1e9448d91ea0d7c91d83e288930d4422487af0eda1c0c5b28b470d862d7a230c48d0f5e1dc423089ec8a1301ec03e840d07c2108452a45078ec61eba246c7af0ee21d4c4f683fb080e29544d38467857a0fba230c3fb08020e92224c07b00fe01e4224892f0c7a18cc31f8af3163e2b3c11788ab11061182224c449150a01ec03f840505ea20444058815110646f42328b1f0f46184c39b87a688cb01fc03c8631159e118627a853d15591126092807b00fe112452a84210f72190c3818b5f08ca24bc2308467163e18c430c8617159e3de47ba88f90761119e03d807f0f46184445588ad1106239c1d88769159e18ec579446580f601fc31e86330c7e2bcc58f8acf045e0ec4231c883115511862058409134e27b415e845586d20fba224c07b00fe11241ff892f0c7a18cc31f8af3163e2b3c11788ab11060ec43818b5e88931e94092807b00fe01f422483e107c6103439c87b911c623d43218703110646f43088b5f163e0ec43188ace889301ec03f885f10c222b43d387690e6e2bcc309862f163d105e1af83e286a301fc03c835116be09cc37c86f30df6235c4518acf168e2d6c44284f70ece1e842378af311ea269c1fe84030816101c52a8a85125e27b41b4842102820fbc1c683db86360e5610782c086a30d441ca83b1159e1bd41eacb5b07a70d645a343b180fe01e41744395872a2d1a1d2ca5508422a121cac8871076))) (q (ReplayFast.packedGroup 6 0x215c12690ae935b092c064801d02ba1e145bb8b5912c71b14560490b881a1104125833d12c625ec5bb86c716b1215e06580bf13660d4c155870316e1172e8e4893e87b300740648a9f02b90c2e8e48b2a84972a2c7dd87a5003a03240ae876504960c2c206890b07fe172c4d683d902f23fc43c58a9f02ee1ee480c85c302be110442b832311c63ffc41b863b05be02345634ff1953e26724d6c9ad121528262a0808d205d26b6064801d02ba0ffc3c5840d0f72170c32181770eca1e940af816520da287447388bd0f3619b249cc765135a26842f489950c763f642a08990923717b44c6486b919a1b7a2e5c24b0b96258c064801d02ba2a2c185840d017e05dc0fe45cb819200740ae824b0616103406680cb0f161ee42e5886b0e42246c3d6808501020bf417d80cb001e007c0af833d04ca09141c589318eba1ab248dc24b01961eb4042808105fa0bec05f891a90d7092c3d6808501020bf417d80cb017e21ac48dc357046e2822435c7ad010a020417e82fb010e003c0af833d10d5242e3d68081010a2454207891b12161d9449889390d9e2472498c3fd0f4a1c243818931126a3fa634482ab0fa708fc36f430b84962a2c7dd801d0192057418587d3122a1de43d68765010202147f4890b921e0bec19e83bf12153fa648a83650f4a032c0438085003e020c1fe80bd0f4e24d443086f10d1e0f7c341826d22ce000c54f860b1249258e3d68081010a0d1417d40bd8f4a0ff405e47d382be032400e815d1f76092c1858a9f0f5a1f4c7f4896307fe1d943d28087010a1e9c05e8ff110c21d741ef86f11fe705e459149638fa62a7c1ff87650f4a1e9c43083df02f228644ce833d077e258a7f4c01d01921f4c0ae8a9f0f5a021c0428fe90de21d747f8c3ff0eca1e943d3886107be05e450c83b90716277a7f4c0810f5a021417d83ff0eca1e947f48a19130628ac0bc82ab104d3fa61ff87650f4a0d947f4904713393fa61ff87650f4a411c3b287a5017a2c8a54fc087010621324bac6cb0d8625d2537c7a50179250e1df894294d708dc17e430b9f7603241858a8b122a28241ff87650f4a00740ae80bf010e1e9c430815f071607f41ad80e307be05e480c430b9516405c06480cb086e092c5458fbb003a0574043808306164064426c5810cb618aa185c3ff06ca0074064815d010e020404181792056431c1ef885b11260ef420a85f90c6a18dc1858a6f14d604642b684ef0b2d17262e485c30f71092e0b3824a8fa70d6c1b2835f071626e21e4ca9f0d922c72125c0c9003a0574804876515163eec3d2814702be0f2450c892506ca1de41ff90190fa610341df896302ca10fc3e2884d074e092c15147d3819200740ae900914321ce43e981771ffe41cc42bc081010a0f64820819f20e11f4e04087d303f23ffc83b819f20911f4e04190c903f23ffa1e4c0c9003a057454580cb079210dc0bb8415819202fc0fe430b803a03240ae830b077a05dc7f4430ba02e02140418179218243240b2830b082a417a1e4c1f90872032400e815d02be1ce45458fbb0102020c0b2905b02f241d45098ff120c240c47f9811f023a037c83d83c900ce215c3e9507b8196007c041826f04fa09948595075803a03240ae873920b60d940bc83ff0eca1e94925907382ca41b620984150f36417e0658087010201dc00f808320c2434c8188ff3077e0e6401a805501be019c85987cb04da21cc28f86ab219d416e0428083122a24a449085e920b610341dc83bf0732244c485838f08820a4c85983d921dd416e1b287650f4a0ee41df891312161dc41c787af046e24b448783fd017a24d482bc6c30de624e2506c5ed1419412e43083dea08f05e49254b25964a1b0c58e50258aca144a80cd0191431407e00e800f0ee21dbc0a25019877a29da80bc3bd123540260438083200716043144ffd877228327edc02d00d2499c4704a8b9f760074064815d02ce3f6c7fe8a8b0192032c0f584369fff2b9c2f48b18951707ac5454ffd8102020c3d6815f03712a2e04391cf010a020c504877102660e2c3d781ed0eba18fc31986f11ffe0ef47f48a6b14ee3ff45454fff810e02140418a13143a283c50c8a2b0bd23ff6267911d22660f648694ff1942617a450e4fe994de17a453e4a099fd228241e189b89fd30ef41dc89c29fcb28d454a83b514013f6e00e80c902ce05748e78fbb0102020c0f5815f03721eb43c28a3515fe2a543b4840f07f20d943d28087010a0ed41dd8a0112f60e3c1c582370eba26cc37880bd16e13f663e28fbf91ba1c9a1bfc37f11f53ef640085929f77032400e815d2392298c52986c914813eae52e86c314a53e7e18b821504cd3e7626182890d3a308a7cdc29325413dde188820d0526099a7bac04b01511cf639e87450b713d960ac85790b4217442e9852f22ed02f615580bc8437086c10e87609e6f1d8410e83f4988f13842738631105d301609b838e97f703e41d04b6581f2073c06d4b5f8a6212825adc6c90d8639d25a3c6b70d7a1ac47374af380be2bca59ac58107a92c7e343869e96172ab406d808307e92bce03185ce959f1aac1364aad810a0c6406d4a858c6606e202bc057243d29560288028944f1a443c8876093db0d0c37e89a781360bea4b7c0d9018e099c0098074925f0744087815c920f14bc25048198a522062179c2f301de) (q (ReplayFast.packedGroup 6 0x1bd45454ac386ca1de41fe87650f4a1ccc492856d22ce1a1c496485587fa1d943d288f51146215449a82ab0e66458c4924855925a0ee4489877120ae1eba16fc365006a1fac4ca81eb0eca021c0428f710c5a18dc56182ab05be249448f84cf1f76423a16fc3650eca0aac1fe87a5017a1e9c7b6840d10760b7c42a4ac38fd6265401a81eb1ee218dc31687ad06ca1de41fe87650f4a02040418fef00061c0c5614fef810e02144908925126a15b47f7400386ca0ff43b287a50102020c0018ac395a617c404690210f4e0e6c82540038ef21d9406580870102021400f80830de21a0c347826d00062b0c04691671fda182c5924ac39586459c2b68ac69fdb40841cf90269ee31eb41b2877907fa1d943d28087010a24a45768f710c622c642b681791fda2cec7f7c6f10d06459a7f6c36507fa213a7b8c92906ca1d9401a8081010a2b240468f7116760aac8118fbb873602f27b8c70316621b0c59f4b0f88de28ae43a88970b2526560f58995125a1b2448e4a298c7e144a506c1eb122926563f583fd0eca1e940428083132a28a450988f5061646f450c81792302285450685f7161e43041558a2a961f1dbc04080830bee40c40468a0f145f18ec92f4a29806a1fac4ca8a2f1452264636186b1132128be3b283fd0f4a28a447a91bd0f4e21841b28779033a032c00f8083145e0c2c7b88b230be246041ef8b0f0af217dc3c585d3159e0e641cd90829ee30ff43d28b6191ea228c5aec2ab15f31a1c36f4a2f87fa1e943d3883b11ea021c0418af905561a1c05e8f6d0f8210340bc856915ce081c56182df8882023419182de94530d941dc8a2907fa2bc45a6830b05562c740bc8f6c9453021c010800f010a2bc44f4886302761d7c3ae86f10f5a1bd423e85a6932b1fac4ca8a230d861ac451787091451265601a85e90eca0204042899512722d343818b530d6e1c4c5a4493987fa1e943e48938932b17a41fe87650f4a00d404080850f4e218449c86c30d6226445b5870916b92646381871316c124e61b283fd055602f41f1839b2046424c0cf816d20b1246e3d288e68fd7260c48d899503d6243c1dc897f03f226843d283ff0bd21fac4c889390eca269447388970b2611b44c647eb8eca239c47d8897117e3dc408c838f0442269423787eb0d3d3dc62cc846f13493d36321862a928718b43994939810e020c2b4856d040e267248dc983006a250c49c80810106246c4878f2f826a06e248dc30b133a05e449c891b115e3cbc0fc89a09e5f0c2c4ce918113320ee42bc85f712fe04ec2d1491b861626740bc83ff06ca0334064808310c20f7c206891b1e5e17fc2fb89a113321994322839b21113cbe041839b210d246e48d89a102ee26642f2898c92730c2c4ce83650eca1e9431e8635121e26841ff81790f4e23d44738861237a22f41ef9181081a26643c584410af217dc2e883230696190c49c866c8fa31be43e84a8b88fe1452423c8c5108d25ee0408085068a3fc24b8c1190371228631a85f30e71215e42b896b0d6225c242bc6bf0d962d2242ac91f02f22b1a427c2ab1ed91f4604380810aaa144a399c0870106194431345f19fe624d21ecc4cf0db90f3e267860c874f15b42ca430b810e020c126c62f0115092e34382ab099e1b8a0a3c84b1131022e2bd8628806b03247dd8a8b0496093400e815d153e1e948e4893f146a2cac1ff836502f20f7c43080350e661e9a01acfbb049a2a2c12580c9003a05748e4893f07fe28d41b28a9f165605e41ef885f102606947dd824b019200740ae830b239228d41b28147049a2a2c49f83ff07b22a7c595817907be216c42783a710be204c04080850346046401a83b7023e25ec57f85790bee168c3d6863b15ba02344d9833d05f500d601a8119019200740ae91c9087228041c7827f12f60f3c11b885513661f440458067087e021404181651fda0b3c7f545c9805a019a1ecc01d019205748e4893f146a0ffc1b283d907be216c42f884f115a057c2e445cb8c861ee22e4c083146a10e400e80c902ba16ac0a3905d02ce05948648fef0b920e9c39f8773153e1ee459586430c1d172604080832056037c01a8085216e0334010830904fa081403387cb0fa2484c42a88a104a20f3c350811f0be212d424e90c487b3007406485cb02b90c2e126824b15163eec00e80c902ba032c21b830b239224fc1ec893f07fe0d942e4886107be172e0bc8a9f165517261ff87a50f4d0f6604080830ed21dac7978f7115fe28040cf813b1e990c2e00e80c902ba472451a424d84963eec00e80c902ba09348e48a35081e2a52126c40d003a03240ae85c91f76032400e815d04960f641858a8b0b9605e41ff840d0f0a28d41b2817710ae09345bb8fff13663db41558b710e262d9c3578b5894132ddc5a280cd017e02040418add0ac628227b6c7a5010a020c1f18f6d0f913ffe5bb8b45019a02fc04380831ffe2dc480b86fd15ba158c267854121a1405e040800f010a007c3d782fb05fa0cf40da4fff810e021437b86f10e9e1eba126ca3506ca032c0408085003e1c24381826d16ce2dc4344824d135a26cc7f8c6fb05f526b615583e30dbe242e466885c849b0214041834b068a093242bc0c9003a057412587851f7628d420683d906162a2c2e581790196021400f80830882242c4d68709069609b45b3824d92f6) (ReplayFast.packedGroup 6 0x431c6fd85df1c39431e2ed85e31c094316106826c96070af417c4ae98096029256fcb0315d2178c56f4b038bd2177c58150c3880243061ae9166a16f18ec2d350b38ea21d342eb50af8ada164a853c891104722dc33942519046094227fc01b001a13fc23e50a5a3b619ca851c6070cc9427e3108194a06f01e403f903692132574484811f1289427626184c9226942662618fc2a12b18c4289509380c6003400c81b51f09424603e82050f79423e03180610f1e1ab283ec4af20f9024e16b8092a11b0aac8a7508b896612fc80350898986132c89b4f658f263d92843cb7306522a42842c6fb0f5d420e00d800d0ede11fa7d5c18d1f55409e3c69026a10313242659140a0fb12a4805507b8eb61d542e950778ee245ba83ac30d250d41ce31d8738a0e31bf40518516a0db034c00d9060a0931e2c82450618df21bcc270505f89d2120282ec6310dad416e00d800d08fd41662b58592a0af05cc0999186a0971e1c7f9417b888a05ea824c06300be15e42e9504781a603042b286f90abd40c6031806100be42941cf9102a05f1e1c3ce502b8c661eba813c06100be10b41b783b2a04347542c94fff868a090a7f9c06100be0d9c1d7489f8ef6227c8f04fef8ad64784335889b11693fb6030805f084a0ea27ddc1b505f93eae1b783f09f531114253848e9ef7467424e4f718a02113426f4265a3ea09927b6c43b051a0cba797c0a522de02a25b5c0ed035a029259fc58308b61d8259dc8550ec122863b8918490ab14b4375845b09c117ce2f988a102be215258ec175099a189a58cc8e3119a1b72573c85f115a183a56bc8cd11552b4e3d1836502f246e2561c6870d123a2a52ec8a50349295e3c98760949b05643c98a1c94871e3421287b8943b160431188190bad28360e68aac8b1f1d142c7869e9407102c5014a09910a231a501c08d11c6220c27c49b991f22352490c6890db9213e37e80a305f51cce02580ac859f000c5018081010a0b3c4de873305ee0cf4427473394060b3c3998002909f0edc4a74733937a1dac4bd8a5d0102003c042801f048a0cf417d86fd0dee290c52d81eb03f21e8448b8a4d081215043e288b70ce617641dc918314c50b3e001897b14ba15dc167894e8aef0204042833d046e0bda167c6c714a5000e001898314c60b3c7d5447b8f421c0c52d42cf8006260c53182cf0e12295a167c6b114a5000e16788b3059e07cc4908003136624fc23d86370aee1ccc595457793660ff40f9893f06ca05e42bb884f16e115de31b86f523de247a23dc0350196020400f808315ba023423d82ab16e2250c59581791fda1c4c136447b81020214041902902f2250c59542cf92420d940018035010e02144c189b3059e0c2c595847b15ba15dc5b882ab099e423c7d48fba8aef000c4c1892106ca0b3c23d830b165626cc04080830aee24fc31e8f2e8aef05e43818a0888f718ec23d857716e111ee31d830b165626cc1fe808101060aac7b6847b02f21dac49f8a01028206e223dc2ab0c760c2c59583fd0f4a020404188e3017a3db441b840d02f224fc0dc844102820c8c5008b5904520b72167c003130626cc1fe892106ca1e9401a8aff0ed20b3c50689b9143a2dc45bb8b45019a02fc2b2808508f6150c5604a8b8efa1a248b34a1d810e021437a86f10d061a3c8b3877d16cd26e60018983059e2d1457f89b31582179c50e8895119a26e45b8870116b21acc5b349b9855626e436f4a1d941a164c2368b58942b280408f893e941b021c04185690ada081c59542cf8006260c4d98921006a0b3a4dcc6890e122d9a23dc365055602f41cd9090859f2b7457f8b45019a032c05f80810042003c042801f158211ec2af853d08d226e4889904d04ca0b3c16991250526438a4dcc53d08d243ec1cf909e932b1a143b391669323021c04186330c4d260e3c0879c927315048f1493588d22722490c0030f4a021c0418a3513060ff44908a1d126a28641858a130ed2239c44b91c9142a24e444486430232189c31586330ebe24541c5811f137124e63d283fd0ed2176c8ee4935941a05e48e48a1d0c0e260c1fe87a5019a03240418665142a460432288ad1ef6239a490c003116628d23f5c603238d000e4ca800303f228723e8c08d03491d1e3a386de8be318dc3e842df85a6069a001c7eb132a00d40f580030be20b7a42ac5790ca61e2c2e845f186161d942f881f9163117c61b283fd0f4a0204007808302f21e9c7b68861126a0f7c169840d07320e6c22090831f36420216fc1f91251000e3f58995006a07ac16f8855000617c457682ab06ca0ff44908f6c8be307e41fe836505563db40bc87650102021458c8a9f160e177c49c40038fd6265401a81eb05be21542f88b3b0772278c3b8800324be2b22001c7a515da0ff43b28b3b1662239c44284e9011a11bc00184f90de62cfc29f8aa2924305e43998ae68be31fac4ca803503d60b7c42a83fd0eca1e94040808312422644569808d0f4e218449a87330be126463e88b6b0d862d32490c7eb132a00d40f582df10aa247c00186f312422b5c3618acc92431d941fe87a50f4e218401a80810106023449a81790e66248249ac36520420e6c1ef492193222c72001c087010a020c378875b0c521c0c001491f810e0204010800f1515215604380810042003c494892110aa247c56189351517))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc4c042ed8dc21934373890505da082c37b82f5133e1eb403f80790f46262430b84f708be07540828651131e065423781090b4e2b9230bc887107616bc49542f58762221c40a883b05ea16bc486420b85da241437086e70c9a24cc30b87a31642194410546178ed601ec03c86170f4d0bb637086e70c8619343b5807b00fe01e451c86f714960bb447188f5110646f41d884f70c22267c22f846f16422b448888af685db1bdc03d807900fa1e8c3d28b2114b206347b782ed1e4928e648286e10dce193451c89a90b5e20e441b8885161a299e1d8881c9473241437086e70c8619343b5807b00fe01e451c85af152e299c47188f5110646f41d884f70c22267c22f846f1336264c2ff911094cf1e8c3d289891336063488e4a398dc2190c326807b00fe01e441a8839237a221430883b109ee267c3288b1b08de2b9436185ff23062ca24c4c07b00fe01f47bc86e91edd241637086e70c86193403d807f15121bdc4c48835107246f44428611076229d440ec651133d1b9e2008a670dee2a222b7c9cb120a1b9c889856f08020fec51c456f8dce444c370807b00fa20745448a390dee0d7c4c4856f07c52076370864d0f5a01fc03c88d9076213d44cf85350d022b4437b881c91b3221c441883b22412076370864d0f5a01fc03c83b109ee13d44cf85350d0217fc54c8a451326449441b85ae8dcf19343d6807f00f2207437384f709ea14d429f86810bfe2362373d12d0dc22cbc3b5807f00fa220c47186e50dce3eb24c4c07900fa262456a8a80903b44b437087230c9a13a44cf8541103944b63708b2f0c9a24cc544912d0417267c1d8820b05e944b632687ad00f601fc03c8ad10d0214d427a820b03492b46370864d0bfe2b4457b51138c9a13a43d69113031a1894313875f0b0e0fd4374911b8a5a1382889d11b2225299e20084071311236646c8a99225a299a54cc46f153144b61e18afca2271b84889899f0c9a1dac3d6807b00fe01e45908a890f46100447188e7110622b427a822f0a6a2bdc2ff8680a23701ec03f807900fa1b94373903d222f06b485e51138dc21c8c32684e90cce15041d88883161a2076373881c961b1dac5908a890f461004471481d80fe01e403e86e50e32446c40e903c920b272c37087230c9a1dac03f807903f2267c1d8888110fe221c4418893237a205441d91132242445c58684210f721d643c4890523560fbc20381ad22063cec4714b0d8f5a01ec03f86f714962bdc237822f1642063459a8625161a15a42ed8592a22f1b8432683b11106221c41d9121102a444c45d8541222d448689291210dee2962892c76b0f4a0fec4715121a242448e1fd8407130944863b588e30f4a447288bc7ad08421ee43ab87590ce646ac2ec81ab0b45444e370876b165e238c3d29113222e447421087b90dce447e3ac83eea23b01e403e8a5115aa261288bc07b00f22ce2889c6e1165e01ec03c86f7167306944994b2f8812101c49986f712192c26204840712192bae2038ad584520b82568cab100fe01e429f846909ea220444991b10bf22c3254cc07f00f22aa429f846909ea220444991b10bf22c2254bca4b134529ee2ec864d0ed601fc03c846f09ee220444188bf112616642c987410b1e0e0c4714a4b8dee2d2a4cfc64d00fe01e403e8b390dee267c597840704520b8441c888509ee11ac550498189ea14fc4c5492b8ca2266a482c7810f1a26c41dc89808dc32a5c1fd840108121b6c391864d09d201ec03f807900fa1bfc37086e311ae221445683b109ee13d429f890512562a645688a7b1496184c21085710f721e2c582492b92562a040f98b2e95a31eb42378a99124e292c58b8aeb159706348694a9983f2299a482c3fb0802102403d807f0c86184448249238eb246aa482c0770a661edc491890514f6249c5258b170cbe06341f981ef056a036a491c651124607cc53a46e180f601fc03e87450d121a1c0928a5115021e2421087b90dc2235c44288ad0762184c4c7c98f165d2a5e03f807d0dc21e843b5823e91b317f4554846f15311fee3fd88e28c9b23643b58acb0dfa1bd44d18b4b080e1e8411f864c931f194458d48d980f201f454b9113131e1be437a8b6913560d6411484070a6e23624c7d11300f201f456a898f0de608a42038ad105c21c141ac51138df61bf456a4a978d8a445c88986fd152d445e03e80790452101c170883511460d6435786c3024a470c5b786f515b5444e362898a93f30dbc1d549cb80fe01e488b89f90de61be44f989cb13ce0d6446b8885222613da88bc9e70d5e1b0c09291c313fd444e23589c6a22315ec41f510d80460044122510b841a09a2884c79112620eba883c75f075d237e14988dea20b03c405551038a5a0c6c3778720a1ff1e2c2c0865b0b9943ee32d882ea1f301340a250f588de2c7a878c40908163172877ca0116b224fc56e811f08de3d3a876c6350b45438e36290e2a1d71e4c3c8849ea1d31b1435c86cf1de51aee35d86b70da2309235dcc290d7639da840d081234d439e6788e3f023e2f0a840c4b7210143968718e710da2308a871c6d30d9e3102870ceb708de3a4286ec6af0d8a1b0c73b50d79ce22d1c735424f84020c34127414981d60522869c57b0c4943463b08451219f1a4c01445678896459210ac2150acd43360d5882ca19700bc0728066a18f) (q (ReplayFast.packedGroup 6 0x38a4482c3b91aa523a61e18e2091c317a42ed8d1691b326fc4fe83bd1369142e3d0850a9177179c2f48cf890f332d41de8cf8837f1ebc3a687b8807b0a0401e400b837e002a420c7a91f751fee1838f6c8f0b0ff44d647298bee3d92376c30524ed19be1ff91e88c9b1bdc5814093806e024a30bc059212116be25b907c8adf12dc84444918d622d6a247c31317f511ee01688e8847f18cc11f43db8c5e2b2a1eac1d5213d0c5e31f907085eb18dc48f42ed863e2b3a13dc633166909de06f88e084e30fec337420b8f4a11ea0d7c03f108104160ea8104824b1bb48b940b7862e4532000c0010de6082c5a889cb0c9a01e403f807d0dee26ac203822905c20bd441c40018416272c13b800100f201fc2b7864c800306bc03c807f000201f481e86fb042a40dc05b807f00f21c2c29881250d4a414a05bc1af0002272c1388729016d09c603c807d00fe40f437d8215018a0b04009820f206a09ec1a68270816f01e403f9055016e414c03182ec816f01e403e807f207a1bec4e580b707b640d205bc6fb00fe01e405b8fe300ba0bb603d807900fe40b403e903d00ee0c6c13ac1c901b502de258848e815f138c270857b089a169a000c52d035e01f403c87ad13961934274827504160bb4000804100fe138c270881d004e005422684532246091c81c903b206602bc29a84f510fe1a7491d866f14a102be03c807d0b5e40fa020c52d000f138c270802708b20f5416240019396082c1768b091396082c13b87a10c9a1dac03f80790922000429a87fa8003272c0d7820b04ea0bb405b807900fa410c32684e9207e001c00a84e10a5240ec0008fe10086010481983812039001e0d789cb04160bb432684e90a5a185a000c0af000212c4003806a8c2f01e403e903f13961384013844d08a6091c81c903b206616be252848f955208a44c540b780f201f41378785048240ca003c007016e01e403e87cb10f2123c2db85b12046059c82044919396082c176831b0c9a13a41608027223509ee3c2827a835f272c10581af01da124229bc7450c25124613b86170c9a13a4055807b00fe01f488b84e90152012401f801301560854160830f0a6e1e14248453780f601fc0d690ac847f063431341af9396082c13a82770c9a13a43d68537018e138c2708027002a113422c8625047e0bcc05681af0b4e272c32684e9015a207489182470b5d08fe3b586fb012e24dc204823e8a6f193427487ad05da3dd405580a900260054024853709ca138406c82c1103a448c2d7481d8f5a1b860c686250ebe0fd22d7c64d00f601f437085af035a42aa2d7c5af155211a457745af845216ba3c2c2270446268a370c07b00fe01e403e84f7217221fc443818d247620ec337911c85db185c13bc64d00fe01e403e82ed080e09da337c07b00fa105a29bc015008e1f9c27242f3818a031c160802709c109d610589cb0c9a01fc03c807d0dc209d41768277969608a41708839110a13dc2358ab084eb272c10586e10ed601e403e87a105e609d413b82210f4e14dc337427780fa01fc86c8079207a1dac326823f09d21e14056804704ed1e1603f807d00f642f403c903d035e09de1c0906e84eb0bcc4e5820b0f0a1dac370823f00fe01e410a881d018a0b04009820f04e20d340779037206a09dc13d427180fe01e413a9037206a4114138827b053f03cc14f42758c9a13a403d807f01d609d4056481d93961dac10586e1047e08541798785103a1cac1ed807900fe40d403d902d03aa40dc03b904504e209ec14f805d107f14cc18d80da903b085432684e900f601fc05580a9002600fc02482c1061e09d60d690b1215a09d4248c29f04f725a4114894084eb09d47fb827b21b509d6138827520010bce4e5820b0ed61934370823f0f4213a40578007000202dc03d807f00f201f429584e109c6009c00a844d08a61884123881d205242ac85c90bb0152201c17980eb217e42d47f584a5050601ac3e5887909221a243df481d86360b023c2c76b0c9a1b8411f84e90dfd1ba62979078847f1e8437d8b51047e0d62370c40705da19be326807f00f2185c4d1835911ae221427b846b1315185e326807f00f21bec2b7cb5106b2235c17ac88509ee11ac55b42ed96d21bec4d4420b939615bc176861711061b8403d807f0c86082c17a86111642207445d86430c9a150433746e78a8219aa30bc6e100f601fc321820b05ea18445908a670c990bd6370864d00f601e445588af110620541d8899f03e62cbc59c42ed8ade272c326807f00f201f437b861705ea1e8c373899b16360bb4114846f05c21ba427b46e7939615bc30b82f513121bdc32684e900fe01e431086e71e7614e607680aa85db185c37b807900fa266c58d8ae5045214e417646e99076221a373c6e10c9a063432888d90762267a30bc6f70416190c37087ad00f601fc1fd8407165e261430b887f110646f445d86111336063437389930af618a4374842107e51b9e3708a970c9a29ec0f9899f0a8219ac2ed85e9132e1e144d846178dc22a5c37b864d00fe01e427b82ed0b5f11bc4c942f593961dac47c89cb0c9a15bc10586e1076207e44cf42ed80fe01e432684f708be1b841d8899f0dee1eb403d807d0bfe16a441f81cf249a15ec866902d0dd240a2105c6e10c9a1dac03f80790dce241410586f705da1e9c471883b1106) (ReplayFast.packedGroup 6 0xa9c8e291d5099a1c24908861b14722e6c3848a39240a272c9058b68a42b212442588970f4e1d042cb520b93962412902c709147248143b5920a947328e48eb8b3b14b22e4e3588b9296771da490789cb1fc1186e3b68781131e3e1c1f3861b16754846216878d0f71483e694903f1a4d482e81f8ef30786387a400c8010b31481e2b5837ea40b38841e18ef68bf717ec2e651f98a7a42928f4c46f20b147863648cf4a3b70dbc513445388a614a427051d79a5a299c4e58d36a3ab18cc8e3c18d06594716318850b0dc224428e0c3b5237f0f0c6be511f876a35f2590c3b5174d2bde1da8d8c923f2fe41dd8cc89223142c488907d010e2a1c218870f123d2a1e88f87b893e719f41fa49a787de074c0ca491f8642269a488c6311f0e134c2858087099a3fac0df842f0f5e10843b189a712222a1c4d4891f13c926a63d086871631269e28389a701b524ce03d8079164227cc4998af7123226a411751b9a38a22228d3c78b0ec1469636a86bd1879468e2908680a3430ffc5c6517b87720f1460351778c8a47728bac6c30d9233da8b9c8bf163d45c636186c91791453627385210a2d451e4d58b9e94eb021c2d085a3089a4a9a48cca75123144e64d58ef6a2671b0c3628e7aa247448c66583f919a104fe31d8477027d44c61dc8d9aa25b1d943b38d2ca24710041fd8da6a24337ac88ec3bd1ac53f864c28ce091b323647f08a9107722812543ca8713e1446e3b2876b13f924de8e083e28e6b047c81a450b926e142c39a48a7861e0b1a232c8a708c9445e20083fb1b55444e1e38beea13f0054122450b8a1624dc84f51118786351e1dc8d4693570f0c4d550db8772352a866c56b118541f600d907ca17f160c01450bd8b32164c1c0858ea1770ef466f50b99a1642c666a90ad877a32e2597cb2f19b9336e65f8cdaa14f0ef465e509f856a021c29684e70036113418b80fb2123077406d507d81a6139a285c9370a161cd239bc6371f0d1cd6296831b20f914de29b87350e6e1b8c56b86128a6f23d43df91bd0a6d42261ad83aaa0fb0b1c01384e697272e4c2028cdea0f317a42f58e64a0e317a42f58e66a0df0eb4087c1d1021e065282ac3b91aa940d68a591bf111140ce1da8da49fc703ec2b24f6f877a330a65fc3bd197d2ce61de8cc695330f0c486499b8842266a285d0351fc624dc2854a97881210045dd4a679732101467247b38bb21732285c2a7099a266c210905514ce1dac2858a4b15323dba285ca6720aa266c2188421054e133429687b309ce41bc22c845b089a026c81987ab0a2e03f417f82210ed6142c2048401152e2eda533d055161a266c21082a7099a142c59c8a670d8a1b3c6965055933610842168b9720a941be273801b1559415669a8d36a0a705d41f85045856606a2821c8010b2d41062a190a4a07f1a243df503b88560eb281ac937206940e615182e5054140d63b6852d20693f8e2968fe29c77178c2f68e3aa05b16143b04a6794ce24ac678500180a211fa7f1c937010e139c00d8fe3205a4004283503589ce116c22c9034a06f0ed46bb50358f0240ca816c9371fc640b2819c76107ce1ee2816c4e700360ad40438ff72002036a811c3b51af1400621887b90eb20fc27fbc5590e613fae21881be9fc724dc2738025039206527b7ce01125637f227ecf8709fa1cc2792c46d1f9128e65258a38935322942a6493789a624dc7b789a91e493db618c81e093533fac051808713523fda792c08709aa134c31880a31ede3c940c58f6d20023f8c17f501d8ed61232800c08709aa134c31880a31ede3c940c38feb01f24a427fbc2ff061e0782792c1b90c4a16247fb82ff041e01347924ff79fd603e40ee92909fc7083c1638f25018a3f8a20bc3fb082d3fae00c80d1058d3f8e0288565062d3f861e18fbb876a28c27d6c4011ef3498c21e4f6d9ef218c47b64f79810e134c7b780a3030e268c00c820f0a0e0bfa7b7c631031a3db68b886249ecb230c46986e29b2311b48d84d0d9176343249bc9371b213cee2ed811f214e2222792c2c701a200a269acd350d8634a26c8c631065b0cb43124b9b881210045dd83b91735354e1e18dfc97f71dac5dac11f06fd2e7e71283b51b392e5e5b48905878624125b4ce2916b70ed46d14b518786381a5a5cbb9077a2e9259ccb97080a338a59ac6c319c52cbe1de8cc096130f0c77c4a87950e0f0c5b6499797ca047c75d4937926e265c5844b0d8eca1da46854b0989a6021c18d82c7003209d2581ceab078637ea577c05105fd2b461e18e14959f1af47704acb8772363a55bceeb15630ee46c847bf8f421efa54cc92b07863aca54bc6870dc6234c45f8b1f08da2f2c544c6c317912a062f385e91ce129ee2f385e91cf529d620484011771299e5c6840519a1296666e84051721292e525840908022ed2525cb8f080a335251ccd031a0e272e3b3892a92332e542028ce0922324644df8405122124662048401123126b671289ab8772353a4d4c20f13470c6c163499f868a1102406c673101a068a4cdc7b90f12440a4cbc0c501860b1c011819293273ae41dc8d78931f1e043dc498b8bce17a42ed8e529313338469b8985877a33124c0cce3198e0ef469c4969839207f24a0cbcf07722e7a49bc63107d606fa246c3fb091924ae3d086870f7d12363d2848c923f29fc1e18b54921b))) (q (ReplayFast.packedGroup 6 0x14b42714c679c2a381c81a8e0e98cb101c4734c518bb23ef25f7c69b22cd2e6e2378fbc96d7179c23685928a4318fc48843638a420d8a5a5d07d010e139c0de801501da3cbc5b580a50ea60fd47b683f0967705d415383f4958715b47de4a598772319a4d6c3b918c9264e130922486fb0df48b349418bd2395243dc40311cd142e488850b109d1ef62368df288e3009c16043638aaa138a1b0c769045223ec834906520c641ac42288930a3a016c23883850e920d8c1b085950f7a16c443d8fa88e6f14b439b84e289fb0d2c27e481d832a06fe01182c080830f0c60c4007899a001c3d487ad0df61be40df92111a0a296402082f30842292c4c9881d12822e3a4c9c9931a0d207685c8d531c423aca0dfc0070df21bec3d687a9099a1c249088d0514b20bcc2108041037e33d440e8b4b17c520764828e931dee48fc65741bf800e1bec37c80410f5a341417984210f5229644d681bf1586101c37c84cd16762f7c40e8bcc9677101c37c84cd16762e6c40ec7a1248101063d6804110392cee90889aa95871c243b486fb099a2b0c5c38cad190a207420082a7207d2b0e90886fb05b70f0c69741bf8f5a341417984210f521be452c92110e121bec2668ac30f420b6c67e8d2d037e339216dc7a116762ecc920840305b62e2c12982a710392cee5c88cdd103a100c1538b3a9587492c62e42f38df241b437d8087150e14b438882f301b529663c0898f0e1e138442a84590c4a0fa43b049ad8f42001c38487690df21bec2668a59081223d44518bef135a2b0c36e4bef881248443b489a918d237d41dc8421131e32aa52cc7a10e121da437c86fb17de102c52c924118a1318e2108a8694b306743b4920f054e2a1c2108a5897df067438487690df62fbc62e898f084248d49374bef8df6484492584210e5611024d6c08d023e101c3d0876920891c1608f91c5163d186e1b7890108361e1c10a83aa85b711bc46988d7117e221487a82db09ed06fe2019240800f001c3188d0517de471c0df89ad14961c44269861b010e13346318dfd1c0231ec536870498c7001c5f789ad2422186c81186311a0a471c0df8a4b0e22484426983b5010e13346318d7714221c1693f87049a0b063c218862510131d5c3dc47058d0e08a436e88090e092fbe4d680070e2206fc269808719aa340c9088cb90e1234144e786b517de0ef4685898f0862036c2ac92729a5f0ee462f4b9587862e9a4d6c0070c62471c0df92110c3626b46978df717292e961da8ba49a5f18c48e381bf242213346978769174649d45c18407135149d63b4840113512e8e5d183b5176d34be5bf8b8b08062e443b48b97899a26a24d6c0070c3634bc26681bf135a48444c18b96935b18c49088f8724ea10243b489a9135949d6204876913520f0c5cf4d2f8c6206fc9089275198a3e1c93b4bf59a5e34a4398834d0d6a2fd293bcce1077a34da93ac1bf246a1da431891c70e1213349375273869a1cc2937c9a914b149b66729269a42e3372932c5352149498e1a58440a4bb17b4674525b862a1cc292cc791075d3ef63b48fbc8e0b1a1c58f845f0a2e1cc404483230dba1c141714c6b876a31aa927c5811b331e4c0ac85d09adf0ee46cc43f78ebe0fda58cc34d0672036a3a1c21513f1001e30d8007037e1d0c52592111ade2c646bc83b51c0148ce4c18e0496331dac2668b191c431dac4d44b198f421c242668b191d5935be30d8007037e1d0c52584cd1a0e340c6b6c76713511d0e30d8007037e48443a18d6d1ade37de5d283b5177135be26681bf000e35bc384840124661e843b48b1917b135be5db8b83080e48ca6b6c769000e06fc2668b7f172a2e445c584031351001e31986e10e1e001a3a1c1bf2422186c9278d6d0e85282627b8a090d3d1d0e08f8409099a35bc6fb8c830e8638826b7c11f0812133492c8d6f076a31ac3a1c08d0e8535be1da8d6ea4b30ed46cc523f88de023491f4d6d8c36493c0df9211099a1e84204876911ce22144d48d6d1bea023427b84691bd60ed46b14df598d20ed46404d6d9ada0ed46fa524f837e1c249278cf59a5234bc3598cf4a49f133491a819d0ed21c249198a598f42349c52c8b198d122c62628ccfb18a2102c4d4524d877a3372925cc4b077a3132922c0490159490e1dc8d769aa71d9420489a91aa54906237876911ce23ec4958885117e13dc16990f48dc318cc37052158ad616523a1c769045211bc90a84f7070a220c3a188e2a47f047c20484f71102221c44988150b2e15342b481750c4931fe1e18c7ea46f0ef462552358816101462652338ed226a2918c8bf21e948be191922b8a6a1cc2912c79113f11f3e04687cea4370234473888509ed2c0e5818d00a3ab012405340f185f603c43985111a222342c88f8e04a22344448584847908e0e128e2c8c71192212c44b921b0709186e8e2861b23aa4894543843124552c861e18b20a457021c38784e10036141c10482faa4531ac466f5227876a3652912c0c501b20cd427082fb002a029a910c81510e210141fa83ef02ea10340d2843d01120c8c17d521f8786348290dc7490b2d486607880a6a42f1b246684fe181120bf254cca991fc1482e1da8d70a40b0ee46a24beb877e2faa5d9ccd3077a32da5cdc3c317652da62c481910c49186e30d81bf884206fc3dc861d124528e620684408c37) (q (ReplayFast.packedGroup 6 0x179c68548bba04a22ec92e502599de17ac6804de38bda378a7b7cd750bd6358260ecf6f076a0edc60e4bfd87860f141dc8bfc982b0f0c1e28c149d2f020404380bf019a409271dc56b1f79262e74b898b1c7643428a6cfeb07dd3a5e74b91eb22993a5e74b8eab0bca38f28f5c5df0bd639228ebc09901b5471e02f805d02e546de041801f17b5453673485dd1d7d44e61dc8a1aa1a33a742f08e46a173017403082a2971718f409a86011716168a856c63d026a3dd60f48f75037141f62f18cea88cb46043228464a0d71a2436f50698ef21ddc65d506599b63492831c36918b305041c5491f923e339247fcc590806338246dc8ff11b541161f883f3010a3faa81bc083010a0fca81ac5332315408e2bc91a69947328c8c08ca09fd70dd41bb80289f53020c04081b8835710840d58c3387e60214619492392463bd27c3c7a30f423b72708c7a30f4238426c4c7a30f4236227b7cc090782355a7b6d14d0a2930ce21091b706360fca1d9c36f085a1e3461983b29e5f14cc332412587de04943b04ef588421ee2771c7a11b0a35ac72ac8f5237a4552710c64508ca452a70cc5e123b9106e20d89f89c2b1e1c8f84e0f82ea0a9c29b4d4d98a60ee41e18d4c9c131ab4700c531093537de0ba861298f70dbc63d4743883624043c987429beb07a406d49718ed623ec4718845106e0e14170808912e135e60ba8d7786de10b41f84c63854e2f8e1b7842d07dd2b0e3d18ac2974b0dbc5c7c42d0f1a31ea27ac541011a13d25c5c75723e1266e22684e49233246436186cf1cd9246677a86c91cf114864cd8c6285e714840038b8f05e5186e37c8f8685e7001c317857b0c4a063c3b782f30c36246469b8ce12422261248cc00707b6186c48c8b8b0c5e1dbc90890850e1218bc2bd862502ea241477b8e9317c632bc77d8da304521f44342835d121a203a30dc0070c362e92683c407126708a4499461b800e186c5c7cb8f0c02120a5c7c0070c5e2e3a67dcd331a5a33d63598cf880db1dbc0364cdf880e2e1a63dc74307dd31ae20084071909319e3c886930ec1314e9138e1c95ef2bdc7094c33842a0fba5facf6f19bd2f6e1fa83f106320b025dcc3bd19692e965a58c7a972f18f409a85a6971f1be48f7461b8c3614862908b8b800e2d2e3b786f900092a6626284bf096644d24c4c75d07dd24ce47d890d908a22fc1c2890d0d3d186e003857b0c5e18940c7861b0ede0bce17987ae890718bc2bd848285e71084179473587020b8a30dc0070af618bc1ed86251312186c39a89331aa613347104a4b876a31b24c4c00707b6186c2bd862f0c4a1cd44998d53099a1dac3d088f511461c244908ef2926705d42668c5d0b762e64696912d0f4223ec47391d7117e204c0d181a502320b4c2d3845f163d24463c787608e6b186c0038735078624441ed8d530eca2e5a488cdeb0d7a1c2470f44838b421fcc22684828e6b001c1ed873517160ef49088b888e6b186c00383db0b7615ec3178625099a1cd44888cdd0eca26a2488c7650f42239c409857b0c5e18940ba8b690ede021c26681a30232169c23b83bd135227946788cc10d7a0dbc2388d268e6b16ec3b281750f4213344738813034a26a439a490d88be04642d3473599f6023462b461b8df6001c285c62f23dd13f62fb8ec688e31e4486843638bb2168a1b0c62f0af6014402685a6800f33d437c836108e2341c00383630eda45bc488850b0c3613f46bc83b71865142e700852d09ce116422d850b204511c6238873519ea1be41b1876d22de0d840038a4b0a5a139c22c845b0a1613343b589a9206e37f239ac36119ea1be41b1876d22de2e3c4888c530816340c2fdc767172d148638784e28a171db41b787870ec10d8e238836106c648442858d471c09142e1b18361242247021cbc5e3072d0d8e1b08d0b19aa0d8490890ac86c30d8c23892110e12001c83e91a9010e1334486876d0f02263c3878521085e10c427384e301b617ec0138025002a110c22686f90a1645bc4998559048e051448c8bf513120d8470c8e111c121cd45dc436195321e8c5d2811f06c231aa54cc3b51b11262676a8ee31d861cd45ed490d86c611c49088989121a001c384921108e20d8c4c4876916962a6477d8da31dba1a143be87a30ada430a54cc47106c6484454c4b4ba42244e2587c35d161d1cde1de8ce08a43001c38784e30df21cda238c00708e2142c63d4363800e14841b18cf50df2142c3878b4a974715b45bfc56b1d7914869088709000e46a42668cf50df2142c23885210eda1e04387916f09ce17ec5bf8d530ed226a43d087691746047c2048c6711ea228c36e83b50d12365a5bfc7090ed213342dd926e8bf711642fd45bba46a2dfc2018b8a8a4314840038cf50a1614b423892110ed241f426684e7004e113438882c10b76451c4d48d53880210242038b828b771be48b7863f150e1d4c7f58b0b0ab22e4a290c00719ea142c290847188422a1c296871108e2139a290c00719ea16ec28586f90e121da483e8087099a14b42738027089a1c444d482c1150e10c406d85590a422e4e31f91ea8a432e4c533450b8df2001c83e80870a42142c7f5870f0a0d16ee3d092110e121da42668d1f1a5a34646938cc10bd215b43448775072e343c3c587b9084249321cbc645229622a444e88c3072e16ea67ac00718f7) (ReplayFast.packedGroup 6 0x1ef24d4c98304f64a4c3c58d1d080e08a44d48c7b18f126a613d8edd0d0e2cac5938f870f161d9c6198ef5030a190c33092df1dbe23dc47d88e3246226a429a8725117e20dc74284cd05c62cd434f4ca393064a4c210842d194632e66428a4b18b9328e216898310f628449498cb919462d6e5ad8d36994710b413d840d0842328c65c876708063e1c47d8cbd117e1a1c65f8229076a1a7c2368d68997f1c2467a8d32997b40cc69c4cb9884209ec7c387bd99ca38a420382290d0e1d9c47d88bf0f7a1a7a651cf870ece2c3c20183291ef1320e9058cfc98f32bdc68e4c5f82ea4892587c6c51be5284643d878b13062c3c9498c5f18663bd404181850cc21d0c63c8a1125be320a63cc3b90d86273c96f8d0898bf31e43c58c7b18bd320e3618d7a98f310b462fcc5f077a46fc65c4c5f9a8e3352587c87b04f63a843c5876713062bfc64f8eb915f63a8c9498d0b080e08a45878c331dea0614321866125be3aec47d88e3135223dc45f8837099a133c29a8725163e3a041718b3588be18fc044850e961f08a420387671c0a23ec47188bf106e0ed458f8d7d08be2f8c70782a7099a133c56a88cf1d02022475d863f0df21452581c2a70dbd26167c38767130a1a1c65792cd1db9261651a8407194626146364a3591f6239c96b88ad2302363243dc1eb10f5261696b88a890f74a4c43d89831606261451a83c3174a260c949887b1606261465f8a3593063bac75f8d25146a2e946ca4a358ad61a1c3d087670efe430a4c2ce1d11c31ac43618e170e12386a43dcb0f11c20f0c9498dff161e23845d28985246e28d43b3840310f60ef445689b5197a32ec36192412302452c59c8bb302ea133462f4a35878606346bb85e9130a06346bb87a1246e06346bb8403077a32ec361856b16723ef4701846f176523865878dff2526260c51a88e1166a176c1da8ba51b052cd64c188e1174a1d9c6358af7076a3e1c8bb8d8291c33e1c3b38c5d1a2e3474470840322ed28d65878dff2526260c0c68d77166a2d6c4c192931bfe2c3c59a8c6b031a35dc3b387a10d0e23ec45f8a35045232848668c6c946b260c0c68d770c662c3c6ff90f5076a35c451a8a311bea1d7c9638628966b06346bb876718ba332468b88e11a6e100c3bf856b0f421a1c7de916708de0d6c6fa8cfc961f2c3c6ff90c725262cd488f8c7918fb0ee43648d4298f338442f48767137e3384659906919ae3364343856b072e13342678cd30c7e1be463c817518bd31e6322846523ee42ba62fc64b0ea61be431f83f507e22f6c2188013004e07a4556855108fe143259acba516692c3e0c68d771bfe431c2f492930ece4b2c7019217240a31f46418c5f18f21ddc2b587a10d0e2c3a902c229080e481448292318ece1e8491852cb831a35dc59acb3520ab1b0c82a50c79bfe4a4c3b389831c1a38a46428ce5218e15ac3d08687080e3ef447388fb08de22b496b8df91aae0dbc6bb8df502ea4604709511f9aee48440c290b18e1e1992701c64b0ea637d26ffc983252637fc7018ba5078642c26fac18d1be9380e3b38e9d193e3ae468584030f42380c0ba818d25963a8a701cd77223d37fe70286b10d8637fc3848e02a573355c6d18c6d1b064ae46c64253899a094a970c77f06ba21d296fc71103de036a96ec46f08da38da717c46f1c5d118e23184f2a58b18f40c6857b1bea18a409f92c4a57b06346194e2f88da38ba920c7a124812cee3d08767257a26a2495cb3b12554b1e319818d09aa4b1a96dc35d0ece4b5c96cc569121925c6114835d12e14b5e1ae877f118543361ae877f21994b562ed91e898af33742018c56a5a711b47de5241899e4902953d2a7163d4b462a090a4a57b133419484030ece1e9c41d82e30112238c4628b1f08be4af47ec52cf88be1a7a966c40725954a5e194843d252e4a9c46752cba2d24602964c1350c02168a640c401080e3202963d2c31fd53cde79b8bdaa58b13547f552c38262027c0dc52c1827e11d47f552bf8f461e8476a52bd8a6a143a95dccd119ba1b14671486b91c61a1c43552b9a30222b443d51b78a66263a6fac63f256e46dc5ed83f507e2006418c84311be94ade32e84d30c4d4ad62958664a56708bc958cad70db942be8579224a533108494c52af82ea4602045c63d031a022a918d23111f54ab62b58de4a54f08843fc4e3b88de38ea951c77f22cd4a8601584a2a27711a489e913b09da413a132c31f04c921ee3d0887aa3ef117c8fb529d81ae157a94cc45506360b0410787f89e5f06147975297881a0a9c22a52958b06469a949c36910d13f6619484031fb14a3e2c18760a50f23ec93fc89324fe1652942d16924494a0e8de860ea4ff04641c550af9152224c8575279809606e293bc4691f7949d62a08726a4e7100c6724c33884230ca937c52b09c1497623491b09a9716047044b399672338a43bc3b51c190ece0ac83b28f770ee41e181eb1a9511ce3dd887708e54936321923f8f163bd291ac56d099e489e2f384690a7a164c2798883112948962b6860ea41f06e407680a89c1f35dc7078be2883715b48aa4215920208543c6841a9d9f1e8c3d08ece84f7196c13d51ef880623ea8f5cc6b19ca100c62e4beba3d60ef45f551eb97d20f1c6594ea18f461e8475050d186ea0fba812cd950bce35a26f1cde31bf522ee45d8cf91a4a)))) (q (q (ReplayFast.packedGroup 6 0xb6e30382db059a1cdc43d850106de1d6448289f1a39e24aa280c63d0a0121ee39b82db130632bc203860706de368c3ac876715623e1c43d89851de921ee1da8e288a031d7c0c685008e6f0b6c3038369130634dc1b78cc513e227d43ac8737077a33846198ef51256061433092df1a691cde69b8cc5031a30cc39b4847869628e21cbc229080e211c58f42db95ee181c3ac82db257a24aa16dc2cd0c7a21ec34387a10c0e0dbc1ad875f072e24cc16d439790f6181c1b7836924960b34558887b0c0e0dbc1b4839705a12ac6303875f031a18cc16685018cd218a432e81350a01296636e8ad70c2126b634387a112671d9c683487b859a473c0f5887a925730cc7978ef490f7260c43d860706de292c4c1887b18d60b3431e86870f42181c1ad875f0ece24ca280c63d0b4e06e428080ae90f70b3431e860706d21d7c4c18a0113fa21ec68e83db031a18a432e92c5026a02ba303c9ad0c0e24ac59c89831dd60854558492b859a473c5fa8607059a2ce44d489ad042a29643b38407077235fc6c285710d86364c5a58d6b1dc6133c4954bf5859a473c4d686071306329420382cd13523b447678ebf0ae2312c6ca877f17e9312e10a8b3897eb1a1c3b390c097733bb43628e6897671e8472a4b3b8eb615f47044b39935a181c4c18ba51a992cd63c7876115f31a448674a3598ce00a24d6c1eb059a181c4c18c59174a41924b8c4750b4d23fe62c82cc8c0f23fc30381eb07720f0c3648ba51a8523fe0f588fe85e346ac0ba82f091ff26b43d1860710d21d9c51a88ff19c2239c45682cd239e0ef466289711a2528d651a8af7a39e0b3251acba5135a181c43482cd24960e5e3b78767072e32cc65d84030c8a15c48b686c31766192c59c43978ede41a434387a30ece0ef466b8571072e133c5d9864b19c61b3c66849ad83d62e94166860710d226a41684607859a473c30349858c864772303c1eb174a181a4b8cd792301181e4d682cd0c7a260c434887b0c0e05d44b8460798d61e8c3038767130a2bdc1148ca10ae228d24c2c7450d0e26147654af78f46181c635876711f64ae496d887692e3260c43489ad10f61e8c166863d07ea0a9c57b8c6b195e25c46d14af790f61e8c4c1868718d61d9c3e94a4b9496321243dc2cd0ede260c3b38d3718ba345c43d86450ae245b467e864b142f34e4508c6c519f1276e210878b024926b60f58ba510d226b4166898313522bda4d6c2cd130634744d4c18d07e21dbc2bd83db0f6a3cda4bec233047600a2470cc831bf122ae3c991ec90f731ac93947bd8df2145a3a1c5830d2224421d9c583144d0b3616683b30e864a4c68f87bd077208546c747bb95a2347a3a1c3b3059a1ef46198175031a1d0c94c87bb042a1ef23e3c70f25bd1eee2f487c70f163bd432185e905aa1eea3e3c7c71b0e0bc46c047c78f760bc41dc8d0e8f771eec68c4743859a1ef4619818d257e05d41d98765193a3a7c3e38d03080e239c45691811d321d0c92147c7a5321ef61d982cd25261ef45d283bd078633023deccdd07722e946a747278786340a1d9c2cd13063b9c6558eb31dee1da43d092931a5a101c1d98c3302ea063476c9169230248949268ec68767260c65592931a5a101c77b87a11dce1da447388ad073a3b645cf83b31aee4abc763460f885a2e7a1cec18d1aee2e7a166c87b0f160b341ce860f18663bd404181850cc24a643a184558d86115496f913913c1183e1ce82cd2526183c63f8c548c1f0b34949839d10f609ec76788e1243e1a1c3b383c30c1e336a22acd930772348a1cec87b04f60b34767839d03d6260c7758687194a1d9c70e84551a4a329470e86870ece314c307c60f17c5115622a860f854e100c3e9439d859a260c210842d25260e4e6298d24859b21ec13d878b14224a4c16685e907260e743078c331dea1d0c0418175030a190c330872705aa26b2393c97d25be1b0c62d460f8f16183c1e1878b18f634ba307cc4d077a31ec625439d884210b416d924a87270b3443d92930726183c1ce83c30f1631ec3588bf50e121b0c59c460f94220b3443d929304f61e2c3b38c331dea1d0c0418175030a190c330860f080e0ee46c49285142e4b7c3618d8a8c1f30cc0c28175010617a430782d585aa4892307c9db25be1b0c68d439d8f160e741dc86b118f641543848d50873b1e2c63d92930d862ce4384922887272844166887b252609ec210842d05a20e4c1e185e908062b0c2368bb887270b34210842d18fa4a4c1668421085a0e4c59c842d08421ac43848bf487271c8c95d42d185a20f0c85342d1a1b63362166c87b2526260c1668c5d03d632141d98a4a859b328c4c1887b04f63e1c50892930f161d9c4d482cd0f7a100c47d88e7117e22b41c9924105a20e7411483b5163e11b41d98d68873b34e467e864b0f721d4c3218c5f07e10e4e69b83b50766368a168c76704f63e1c20188e3106e1e2c92083930452233c1538be3190618fc168439388061a1c19487670ada0e4c63d8cc887271f14437843d07260e748b342d188062cea166ca1110f6328c4d4856d130609ec7c392930f1630cc77a808302ea061432186610c1e22a445588ad117e23343e3876711ce101c69b89fd0d0e4acc57c92df099a133c16882cd1a7233f434f87270d5e18fc22f85351a66143c38f91d68f7b260c13d8f872526) (q (ReplayFast.packedGroup 6 0x16f459e4665873643ca2dec56b0cca2224447889b073e16f259ec7b509fe1e043c58b1115be018c030860522011ed63c0878b16221e245b184891579199608f81eb127513fe3c5876b0e9a259406980cf0f021e243c68b11157a2d8c51885e109120edc4bb84ff206219943da862f03d624ec20487af157a2594031904708820d2c5b985431fa2477227fc7810e9a1d5c06780170c861914593862f0c4618943d7906d09fe14842d38135032528961dc8a249667017c02e8017001a29e2596c11f0b3129e60b981eb0289286e1a582a293c3018c02f875d20f605b41c549659436278486d8b33215e412c4b2806100ba2cb4151898316820ef453c834b0d862cf250dc9831682433c8638a1aa1b7260c5a086b11659433e4c183b916813fce3c68ff2a19b018402f87558eba1d541d750c787863fb453c50c38f4a0d7c3e050c180c6018402f9108a15f286c3c88ff2a1530c8c220504ba096260c5a083bf1fda286a825ca79078e0f041dd8b4113c2412c50d4adf8b562b7c57d85db168131ae3558c6a849f474412242018402494c1274d53880a068a533ca9714cd1bb61cf86ec973f028c5cf4acb8c662b2a545c631256d208631e92c88b77354c2dd409381c2024a0c5c63303151fee31788208fd71dac89647878f0e1faa3f4c76b21851f0e3d08a8a8a231d9c8ee450f8a221eb42874307860e1fa43e187faa14f12f40198068a123010c8ec50698ece1f12832c7a50ed20fe4400433386860ccc06d5055846e0e22829c15d06da0e2a819c0fb248d40b618d82f107e6044c0ca50258df21cc27fcc1fb1d5d3dbe0fb83a49e6f17fc8764f2f88060ca421e4ee38f4a0ffc3e243a58e1e0e9276ec2370ff13b5626986229d9f3abc3dc8ec388823afe18a8b649d5f10a421380da86a70c541a94ea18102021c28a4e9f8106021c3144d238ade348c806415b82b6174c69785d0997b31fc65e4e5582a20eba70dc79104c23822075c0eb0151336e6a68cda9007200c3e64e1782de0a8a68dc7910d59307668d8c1c9c2318f409a8fa89c1f04340dc4e038e021c341634dff83921e7a6fac0c101a6157a6f1c029031241126c9c793251d363e17e82ff066a0b1a6c5c53d1ced362610688aa891b0aac2464d8586ce289a6c0c2ab05b935fe3c7902c91f3020c04283f4826304c402944f38a7a489c279874111f135ae0438d6a9a97076c1f84b2f8eae352a0c5c18b165d35ee15583dc9adf030c94e42c5841e0b126b5c44d0051052e080814a9ac314c42eb4d4787f642a2662ccc518b934d622c84de9a631d7c1c54d1b9ede17b468d4b0d8ed62c32403c555100d1f660ac88ab0fb20c741334d2f8a5e127252bc36714ad348e25490129a4349bc3144b7f88aa2dfc7514187830e189268dcd5b1ac217a46b44c8399061cc2689cc29186a179c61d4d0997fe0ef46144d0798260f0c5f64d0388963dea671c44b196533861af80bc99b330dc1e08e0c99ab0f1460b4c15982a444c66a4cc5999e0aac69b4cbf989e31dc1e18c94997b1e4c816412d825a00a2659c36b06da00a263fc37118fd32be02591fe9947325465285e7193d32762c08b8e9907149c2af4c7f86e600a263ec5250abd31ae18f826698bf14f43394c5b837207743cf4c5582b236642e78583093928a60518a2898a705641d44c4d82660e3a625c7dd0c09309e45d8bfd07860ed460ed0251af92ff65fe8df31c0a179c70e4bfd9bc617ac2f48de8851b0a44146827f1ff1042e085810d0ec12fd60f4909097d705b40dc4b9f8c7e04525c7c6330c452ce629e8b38965f1624312491f965e247a59cc4690bce44f248fcc1d123d2cbe5fe8bea883f107420f4af78b0e138256bc46d1cf913468c881bd09a2465a568c6b10d8634c2565c18d0c512ade0d58ab18c721eba51cccad045234ca4f8c229044e2f9a4edc44b093d26b62a9855b161526a634386dc92571acc77e49058d921b2c3618c2691ff0f0c65a48e992fa0e222abc46f0aad21ee34392a28f8f32c41148d388e6f1324785460fa50623d2303c431030a0fc22abc46d1c71153e0f681aa8a0334cc3578d3888ab15b42b88e9c873b1abc71342f1885e0c6c1f742db8aae153c06d421595ae45520d5c2db0356260c77382f105b606ac4c18ee711fe347c1dc8d8f042a2b42178c36906de2b2c68f41ab85b6260c0d58ef705e217a42f1839d1d5d0bc64c182db03563bdc22a8d2905e20dbc6b742f185b606ac16682f1073b473c76142f193060b6c0d58ef708aa34a4166839d1daa0bc4474439d8a0226a20d5c1eb073a0b6c0d5836f06d217be4d58b2e873b2e941ce81ab05b626aa1cecb8f03560b6c47f8b2e83570b6c4c18cab08aa34b4203876b059a18f43b78b5516b21e841ce8c330f5e05d40c68ed911ea46f48c08ec70af2276c2f781ab0dfe4b042d3439d85b6260c22a8d2d073a0dbc5cf439d85b6260c6558455073a3b6469682cd0c0e473c76346078f42101c3b588f5237a46043079052873b0b6c4c1839d1a5911561b488fe85b7260c303836906de0b6c22a8ab71a4117be61981850f8d115655882cd0c0e1d644f8845505b6181c1b789831a991156303836905b6278c55885ef06de1d6466d8c331dea24ac0c2866108a917be4c182db0c0e0da4692875f059a18f4652835b13590b6e303875f059a18f416d85d90bdd) (ReplayFast.packedGroup 6 0x1ea490b86550d01485e3a6876f0ea2155423c8f1502ca19e42e84e9b942a1db43b787711c8e33e408f8bcb03d217648db874d0ea23a6c90b92418a62173290bc0d70f5214948ca4e9b8bb246dc5fa80d50749055e2ec876d0ede1dc43a88e9b142a48dc2c892171cfa33e473890dd023e2f2c0f681e902ae190c6cc81eb184d055e2ec91b70e9a1dbc3a892410b9a17447e684970932055c23f80db00e2014412f82a0a48317648db871f0a662fd290bce9b246e1db43b885e7242e48dc3b687710d8a34e4776811f03da2f9291bc76d0ede48da74dc76f1d36490436486cf1d613a6e2f585e91d361dc48ba86c3023e2f240f68e66a4831dbc71f86c31c8948de7598ebb24631b147234eb58ede3ad435b86c31d593ad63b78eb10d623ad2914c74d0ea2055c0e785d0942b04643d5876d0ede1dc47d48a1515fd30b63a98c2ca36f1d343a8805f00c6174a688c7ab0ede1ea400780870a261202616c8f900692f463b6876f0ee21e6c68b8e9d023e2f543b6876f03da262a4b4c11f17a10ce63a983390696123c5fa896907e130863b6876f185a3a725becd11236e2df42f585e91842489e6888771244b2fb408f8b78984307b46104b7da36e1db4688877117f2047c5be8c290bce07b461d51b79a2246dc35a86cb0d9a1b1c3b68771157a33e45608e771cfa047c5e581dd243e1c34819521f8f52496c3858bf4a36f34443b68771236e17ac2f392179a5a3b9c08f81ed17bd46de3b68e711a2217a474d46558caa465274dc76f0ee239840f690e69a231db43b78d111d363acc36a8e3e9d371db43b786cb0d9a391a688c76d0ede30c66188c350d92307a616c76f1d321b2c6164bd38ede1dc45e98d11023e3a6a52cc4cf14b13b0e1af82ab07c50fb60e781c91245049621091b71d86263a082c3ed020a0492905c33f05fd48162108440a3ff10b44c94d8187fa36028fbc2b907e9403e009900ea3af011c0564cbd997a00a28dfc4251486468e2208ebf8a663afa11fc4d9047d46463c586630f71352e0ea8d4a88e331fc2384d358b0234d28c3c1e303ea0e928c0c57922d31e4c0ac85d2a27318b431c819481d71eb417d403f807e03aa230c57908c144b602785a0a23f15c41e7511382b205ca1eac6f7057a0fcc1f7875d02260f54378430d8c7a169a004c555001109561cc830d04a901ae06f806aa2131c84880c5330f7143ce29184a0a1db098414e50db9d5e1ee229bc7a10a6d434e07d8680a19f1da43e246bb987a1aea621cc4117f208a45f34223844608946964c3da19e310c61f86b71879310e35886c31885433e35f86cb0da23bc235dc6bb185231043628c488d771aec73e90c78d9a3be235dc6d30d7543060188068a15f1dbc42850a9804211f2836c21b057d412e0e983eb012140c607e85609fa3030c06b85609f77064c6a2c0111a8936261b283de9b0b07540c94251861209426a2c02508f9334e013802506f21142332c39f0cc932de1b3804d07153266226926e84a3185c1284c9789b2081a5a0c62d0ca21892327c64f2346188a59ecb3d1a8a0f0c65b4b3d877a0ee46694adf8c5e43ea546c6450cd928de02882468f0728dc64d8c970f3a1e0c64c86b3190d29e6659802902520e2a538c691092e1ab2536c78d14d91f661b38d890fb129b61b391d1084a057c1d64a37992e1b246434a2d8282474250dc75f0eb21742502c7711b0927de09d838e93d7103485449d589ba188a4dfc7e5053926ee1b283ff034a103c405923b07bd25460288d6a90d7196c64e48038ece21aa2c5cda11c4e0ed469941b7836e148c2e644ff8392064a134d1f504d106060c0880300d1023e1cf808e800b162c4c18951000a3fb451883b709fe25da2dec54111ed13fe030805d001a006427f8247054113fe030805d067a0a8a002c9510b16260c2de876b09fe2594030805f15220ed42008a31204e0ebc52f875f06b61e944df85d9157a26ec5b6800520822dca002ca5f0f4a00143d686fb16aa26bc3438932800b297c54884010ede1dac4ea853d000a2b624eac7a5214926ee4dd870316e526ee55e90cd00c2018c35c8d1b16c525462c583c307720f144dd8a6512a21b3c54649518b160ee41e289bb07862544030805d001a006415082a3139f0d0412349bb80c201747f6894914161b3c50d8a2c90e318bc86945bd9306162c27f896500c2017c02e8017001a18140b98119028a07ac46c902707520ebc206835b136a16f45488a6d146e0f1444483fb14e225422dec06100ba0f0c1e0840115f625dc444889910e2212c21e85bd070926d65028b108b17162c4e791f3138a26ec4da806100ba27f446c83bf128a0a8c1a586cf13ed162e2c589bb00be017400b800d130623643028a78937727544dd89fd138a279635e90c113d526fe432918693773fb44df902713760fe43d291830c0217644f289c5139e15ac96945cb881a172a538c06100ba2264425838504420a82502c3c314e10c0e3ac8757031a0c0c33444ff89fe281456f878113fa1e347dd4adf8f022a42502c4ff140a0f0c1de878d136928164df83b90f1a281244dc17923011ed684281aa89ff1ed427f87890f1a226a512c35f07f60f7a44dca250d7a0ee450547b58f1227ac27f86bd138916f61108323053513fe27f878113f913fe3da878b09fe1e043c68a3116222b7c57d877312ca))) (q (ReplayFast.packedGroup 6 0x3bc0534255846e0be20a6c4911c450406933827680af040402b874d0ea61db43d487710e6205347668d171d8e2dec66c8e0d076a360c35782551d91053602b810102ae1ea4398814d07021d343b68751246e0ce40b881651fba3edc2e98f910e4a010c73e8ef9242e3c9219cc3810f521cc419c8655099210447c646558f521cc41c0833905221db473e8e7124962af461490dd03d60a8c1308df3076a1952208c4c3099212dc7e2924d1f9d0ce691b876d1e363c4478587251cfa3be423684af1e2a493478b414d8eda1dc419c41018ee205344789269136a1c8c1de88f102021dc446d84110d9e32d2208c74d0ea610448f648db8e461dc446d441184c210424dac8f100ae1ea43b8873112d345d469548f191e20f0c0a680570f521cc471186c91be123c61e1814d0d861b3c6f5414d80ae11042128057088205340fa83990f521cc44b48411077223c24b4c1cd0e9e423c19080db09320c9429748f1968e12446cb452f8e9a1d4492843998ea61ea4042808111f20bec001430f92f6000a0a6c0570f521cc43a687530ede04045bd81eb1742053412ac26124920eba0a6cbd31d6a1ac44b441018ee2343c3618d1480af055c4da805704aa0e040808167072235841cc88df1eb20e6c7c04101861e28540ab89b500ae09541c0874d0ea61db40b38171020205341d78a310ca9053607c87530ea2018446f852f0db20c943ee41019e163e347ac829101ce46cc08092090299195650a876d0ede35a46ce8d7d0d661b1408f8da11b4a487c5d3452f80c63ddc46f8499091e1b62187c157136a015c12a817100ae0f141e183b902ae26d412a8381061e14bc1498f0b1f1a039c8d987cb243a4a740b38f588a5f1d4c3b787710a5e22ac6ad8d4303d63d6a297c74d0ea61b2436791ed1b360d2c6a7430f8ea60c3c3648c03183210fc36c430f8ede1dc460f8c1303d6489212ac38102323f748db8f9122fa3c7414880e7099246cc3e5921311e20ee412a852f244d09568be8f1d052248a407c82931f46467c7d88085061e40e432a8355168e10fc12a8fc091e304643b6924b03d6444c6f98763876a35a202bc9b502ae015c478876295a32b4469386b71a551d8e91480f90ee22fa43b1865519e21b3c6954be98f561dbc3d487710102021c6888ea113a6272489d89cc91e326d43d5874f0ede1ea43b8875111e2021404080871d3e344475089d313be1bc42fc89cd13ea272491a89e291e3015c4da88f101f21d3c3a687530f521dc4208908f0ec633c43678d2b24b60d2c3858cdd04f2123c1de83ad19811d8e3a78411211e23c43a9876f0f521dc4364917519d2496c1a5870b19a2123c5fa83bd0db23d6a208c77108221516678853b8d6233ca208c7710d921af469340578eda1dc402b83399a721db43b88a111a59015e50a89b501f2015c914865480af1db43b88157136a23c41a0834b23d61d8c02b85f919f234942648f012149015e3b68771136a23c41a58ce5142a27f475f89ff01f21d343a881670bf205c467c85d71a4a3c7c7848f1b0a7615142988101038a123c19c80571e26104466748f18eda1dc44788bd197f234b43668cf891e303e408c87530eda1dc45e892291a1a23c421f86550db236625e8c0f902321eac3a687530eda1ea43b887510bf22f4448f86d923da073418981fd23760d5c0308fa90a0e465429887dc97a31d4c3b8843f0db22f441df8bf30d922fb25e8c77117d21b2c66049b5936a1dc43b68a739a2e343c3648cea936b0c8c0ab876d0ec60e045bd89b517a233640f68e0d076a360c610840d14e63c0c7d64a738eda1dbc30249b587862dec1c080f902ae1db43b78ba11842073421f8313136a381c53980db0d861c3c7054c218e9a1d4c1d683ab02ce0a4c7c84b7b8eda308466a811f19b20f140f58b7a99b307ac5e84cd599b20f0c66a4ba187720f0c6b98d49023e07ac5d0439987323e5c1cf8f5e9eb732d408f8b9c9ac303e43a6876d0ee21d440e6843f1d360c4c46c80db0cc23582686c74d0eda1dc43a9891f23da0184804852f1a190e661cd83991eb536663a9801f010a003c04088f91082000a686d2290eda1dc448f81fd02b203cc0b9452f8f561d343a9876d0ee21d447d481eb123e056436c91ed1b32174c18e852f17e933fe3b6876f0ee2343467f529d8202053294cceb3044e30d2947c76d0ee2247a941c7710086091410782410f5206bc8be82faa4e71dbc3b88ea5185e089c68052538f5605dc01c8321245240ca926c051242d38f671e811f17812f463b6877117a125a63b889691a1d34460108d10a4971db43b787711c8e33e4920c11f179540263a886531b313db61e18cea9d371d4c06588f9086d2f4668b876d0ede3a7408f8bd4836f48a48db874d0ea206dc06d4b7d9d662a04773455b8bd6156a386ce61150238fa0abcb7d17a21e6c0ab455f8f561d3c3b787a9010a003c0108081010e02fc06690090de211fc7b6855e8cab1ea492d91b70e9a1d448ca924101b5156e2f68ea482af055c74d84b3098a132c25f92430bb2156c32a870ca4871dbc7e28f1b1f9e0114476470d942a176438687710eda1dbc2ec91b70e9a1d4c3a881650ba20c941d69263184d485e3b788ec8e1b46dc9148f151e2e148c8bc870d01b519563b780731e2a3c6c2ac84788ab71954039855b1e35195650a91b70f56) (q (ReplayFast.packedGroup 6 0x24d417e892d0a25253e26184a91222253c3968fce929f24444a3872d1e35210601380151081251e4888341068e01d40228947129b1cb47e24947868224441a3807500261d343a9876d0ee20d1425f872d1fba31ac0b483af123d244625d8341122206bc492893509923c5249ac04b242d249625784c91e2d244637d85350f561d4c3b78771068e0cd449284791222144c17e86ef21061134296929108fe004c49482c6925b1bbc3a9877100c614c4225921701b6121c0098e031253352c17949258992131478a891782e23f22488c7ab0ede11e40288513089a11fa148c40521490a1e14382911fe9215e7208bc5023e33ca414c3f503a60fba089c1130325209e20283f917551e6620184051709182e25d91408aef004c1e4c02708fd0b362bc89108367258c1e486c9104e263441481b3166e258c1e488270d961e8c3b28087001e021400f80830aee0dec1148407048e0b3442b89550e0225cc34389171202253c1af82ab21b242ac305879922cd245e1dc894c859b0f2441489630d9229a4007801f104e15dc1bd82470792258c3648b3706960b348768ffc8aef20a44b183c90d922cdc2bb82cd14d227247ad8e07069609840b582a2921f0d2c15245779052258c1e486cb12aa15dc4a348299052258c1e486c909d920a63f78963104e0f243648b3703661e8c3b282cd131a290438083fd16c22aca413c96307921b2c3648b37104e3ad44ac8a6b1391082e0a0820a904f2cdc4bd8e9f12c50f264b183c913d2209c1e18a82904f209c1e489e9166e258c007801f12f60d2c12382cd21da2bd2413c3c913d2258c1e2896a8793258c1e4896b0aee0f1c5414577801e007c2bb8f251c0d0f263f78a530366258c1e48f5b1c0e046409d813306ce07e4578892d166219bc2b685e924fe203a1e4cb370366258c3b28a8310520f243f78a5314d626941fe87a306ce479c49681790e061e345a683ab05561034413482992c620a413082cc90532a0c1e4c3bd1445082e31e8fa8836720a40d987ef010202141e48b37121e1bec5358f0305fa256c110820b130e0fe452489170c6624560998fa88417215c380896304161d9447d88bf078e25ac4af90f512e5243e48a8963036624a44878924925304cc8f38a852031249648a892912fe264449a8943124926464a1899c92ff250c53b4935966e24a4381894312c61d9459b81b30fde082c473881311c620dc47a923b07922924563808d03520464591914f05c22864110872e9253105448ac1b314da381a489c3f906ca103c537490f8fde261c48b83fd121d0f2659b8207079113b61e189c8859b258c5578aab0d7a2d220d9c4ed12c6007400781b3059a05141858b24859b06cc0f589fb12c60f0c54741b389da04644b180870106244c0f681b303d604d443e8915040e2644801864315c61c0c1668929137a270a494c20b12c62b3453e487d90fa273c61049159ef2277a489c4ed003a003c0a2882986160f22276c3c9166e250c5a98a8510522a7c27648299052102478048299226102c4bf44ed92c60c2c54d8943166e2d4c5428ae31052032405f81fd09da274c4f789f513b227343d0856b126a3ef2276c30b122a13b44948d150772190c5218a1289db1d94042811f09da2b141dc8889141e225c480820b11cd24564948d150772190c521891492532fa410544ed810e047c27688890b2a26643a082b31f2d13b644c88971122205447388b703523d4c27686729053278c5768b07159224a44d0856b023e20a47cb4a7d9a2a0f0c53e4d158eca47725a9c0c9017e25ec0fe8a858102020c5424ae395c6177c2f48b0695c72b8c2f18aec966f2cdc4b186c90d9e2d4a59bc96315721b0c5554af58772288a54dc2070106021c318862706160204010800f22a63582103c083010e18c43138643040e16042b4830b12c61e542f886f913161c2457a86bd153634545514af595ea345459b43c98792258a7d6c5410ce53e5e203808d023e06a27bcc3c314ed3d7e2b585df0b2927be4b1870113d21ac44f74f5ba3a2381a792c24308313c0e4b1897b14d625543658a828f7f0aac3df4a6b8102021437d8a6a94770aac51d4a5b810202145354a3b810e02040428083011a40f481484cf02f2296a4c3c7ef080a102c1ff8a3b0aee261a780c407121d27ee4b189fb0d8627a2566c3fb080e261a4adc963159a1b2c4ad487d8102021443e49cf801e007c4e782449d6b0f0c4b1485790ae258a74fca830d9229a2547c96315061b0c5474e0b87f23de2557c9630d921ac455746d1856619ba2bbc96312f615dc3684e078fde25d64b180031a2225ec368c97512d61b445a9497592ea258a6c2c643148535ce04080850745358623f850e9ab7133c958860c9a2b021c04085131d4214d422f9020937b26f44e989cd13d211bc8324d118fde15dc0014cd984c20a8a660c08d09f132d691d914e984302040428ff097f312dc84e4be9884240da591ca4905562c8a5e9c33d000524c63ac893097430984356875d07552d1e91d8a248fdf021404187ee92c72d1c8e18b590e12258c5bb4b47968e260c5ac86b315812dee2c0862a968f260c5b34a15804e00941bc49b58ad21d14967830c91e308dc62648db8f421dac2b884cf25ae234c36e4725804a161c1038d850c45195637e916e8c9b00a40c8904486730af4326827785fa) (ReplayFast.packedGroup 6 0x4a3c00b8347066a1bec016826318d601a2016cf1d0f561dbc3b8892d1eee020401e8f0b02e6343401682790a661a02034c055000e010478e8f1b1e2e12b43b68341068a1c2c3cd8069016248a472940698eda1dbc3b885ab0b6a262c78481ed02be3c1c92585df1829010602a8007068a0d04947874d0ea605b40b38f07075e0eb403081cd016201ac02b85ab00823c5c2d58f090eda1dbc034406b8e9a1d4c0b383af00c219fc291881680d316dc30286771e3d01563b6877106820d1448f8165068201743a68753068e1bec1d783ad00aa073405881af00ea25bc17e80130e16380c21580b080ab010c02a40418a62010202ac771041a0912020cc6b0d56009c251403d83620702016c76d1222335467f400b80822fca003c411000e0d041a280fe800f104400380e70682002c02a82e510821dc44e783350e4600b401e80691e66429c3ea888d0a92146428e851b1e8a424c5b24069805a002c02a877106820144122820d1e521bec00385350f561dbc17288410902144c00c80e7139e0d1c19a852d04f202c424782811e4206ec83a8f30807b1dbc274912b09d23cac799803309d63ce429684e10e023ddc2438f291e6a0814184803c805b001c1a0800b00aa0b944208771002e1dbc164802d00d213c423d819d21f206047a7406981ce3f6a016c0e70ede014409340078682002c02a82e50df6251c208800b005a0b2406f8fdb0016001c016c72d1e79001e2748341001601541728841002e0b24016800700d213bc4a640698ede1dc423d819d21f206047a840078f561dbc3b88751000e067423d402d805a0b9416486db0e023ddc3968fa11f5e08141848281055e4a04035400789c249bc27280d7000e064c3124055829e002c793841101be0b247ed84f11f0614d4144400b85de07240058055097a24d47c14055801607240bd82ef05ce3dfc03e8347066a089c0ce81ad03623dac7a3802f0206018c04080550a623afc034820904f2123c7c987cb03763d647c0851d243a4aac439817f0826480a113c00b00c607240bd82ef05ce3dfc03e808100aa005c3b7877106820cd40e08f47005e089c00985311d7e31ac1048f931efa01a40dd851d061247ea113c347014e002c03181c902f60bbc04080170e46099c28e8ebf1f25002e0e482ef002e1dbc3b883411f0a12c400581811e8e0706023814483031dbc3b8924b21ce1b2c4a7400b85de3e143918347002e05ec0e481811f06111401984b10a360b9c7bf808100aa06740d681b11ed63d1c081806900161f347c08617039a3df4387928c830312c428d82ef01021dbc02582271f12099c24081ff003606740d681b11d7e3dac7a38f93020600bc30481c10301099e3b7877109d2028c2a4814511163d1c91e802f00d1089e025876f10090726177814e82f70bbc073814f8e5a3e32093d05f1fb5045e027814481631dc41a386fb0a0e4a4404089cf05f9005e00b833500460d043a687530162041c1a287710eda247c1d782670d420e440848959221a0094008876f0e461cb4635811700620a1407f847f024e12f44bf41279ee619247b041178ede3d647b58f8d1f0a466428d84b102f61ffc7c1888d120646ba07fc771050a341c113401786821d343a980b1020e0d143b8876d123e0eb40938959004a004400b801d068e1bec07380df0f561dbc24781cd02da07f42a986811e7a11fc295850d014d02c63a987510162053c0e4811681631dc41a0876d068a256c1a2834101fe1dc4886895912c60cd400b801d0a0e25cc058802500221c8c42b8f8d0a321d343b6876f0ea211fc7c184bd214e1f5444685490a9613ac3338f890c0a14ac29485d690af1d441a2834101fe1dc4886895912c60cd400b801d0a0e25cc05885190e9a1db43b783470df61c8c01889870822215c03485310faa175c446928b0c09089e3b687711ce230a41138cf8930f25641a08963066a005c00e850712e60094008876f08fe3e747e2497f89563f3a058c76d0ee20b2405880e701be3d5479e816705ce3d9c7d7891f0722480c90e8f8d050a48024b9c017003a1d343b6876f0ea2239494d85530c0a054c2eb496392b201941a0834512c525ae3b6876f0aa6262a4b1c7710eda256c0b94959868200441a3807512b124463b6876f0ee2258c48885db0bc6342a488c9630eda1dc4488927292c71db44b192730bbe3b9c1138c3a92c71db43b785db0bc64a624afc74d0ea60eba4adc151123d25661a2834108221dc48868f0b002200943b6876f08fe3c5434e8deb1ce20f1c6114929891e0eb2488c5df1a49215e00b801d0ea61d448ca81d903aa045a144c6fb0ede1dc41a08347210611e44aa891108fe009c012844d036a28a40a292170df628a4010802709d210441a083350e4624a428385190e16099c42b828901ce1524445923d218201a40178f4690af1dbc3b88f171e0e3c343528856925300841a083451d7e24a2144c76f0ee23e347aa8289129f489460f49298e9a1ee421a928e92231dbc23c90830f561d4c3b88347066a1bec009800f00a2028417e85130a5a1bbc06d8929134510461a083471222253c208872d1f8a3f3c25b8f1b12ab011403a49478ede0bf44209000925b3e7c7bb82fc902f1d4c3b6876f0ea21814625855f102e1b62208c72d0366251c4a789110f561dbc1a383350df63c6c7e2841108f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ba2159c2b31aa518563af857d0afe25f430a4ae98a262ba42864d058f1a19443dc489f8bc215c4322889e932b1dec4ca4cff8d0a11b45154147828e0e9a671c179183d336e3b38ee299ab217c40989d2996f1e94368494d8bd21d9434388010a521a744a64c978af2128c2fb87cb15da112c2d04c7b8bd20e9a40dc0f3232508b640d822c98f31c246794c6b801e42a2633c0890561312e3dc81cd10b12e56697907a95cf05e42b68ae71b112e265ca8b888b9308c411c802881bf037c2e44c1f881e362250bd175142d305686788b70a7a179c3394be9822646d40c94bdd988238941e08d2c9753160432d90fb0f1604842e84b8383a621625c0cd450b4d2cf66a28b2291c32cf44704b6582920a6a5b0c64f13c528760a38384905f20bc50e4b53a3a62cb2584ce23161234aa417c5c3024220ba5a6cdeb19e20f0c7384b498eb21d4c3af8254966f44c46954b31a2e22f72597c6c30d9e36dc1ff8bc2822304440dd4b258436268a591c90b0c512c1e1fd87c495eb3db46f244638c8a15042314af18bee3802576c12b027200a2238c15108e1286607d8a1893a710244e9468d92fe1a3256ad1b724a50b363b782cc8e4b1354392464f8c5a193a547c75b151d099e07e8266959b1bf482e418381fa060a4b8c63b12e12b260648e9a80131be40044a71842628da3e5c5f7230107c63c78a7083a318bc0f841b183621f2a0cdc1d103352b1e217902c958b017484844f38ed213ca559c403252d28ae3b48a2a955f1dc48774a9b8df6363a406c40510191f4620187d0951f161c5974a858ed64b5a382c4090e091536204854c94af1dc452b4a838c7e4b0a53ec65f1a0919261b88c6689cb1b248d244c78fea159c28944bd81da07fa168c2d118f10b6631084e484fb01348ec40b3873e09f432480b305b112e63109196895b1d5c883414f8972053c25a84ad094e402a25cc4bd098e130425c9010898f44d42639006897b12f489b4a778f4a382a537c13b094519ae3588e72802f19ac3068535099a005a535c65b0c5e43fc22981f08f6b18cc3da4a558df601b2346c6550355187e3af87571dea187c8d544738d0a1a342394a538842267a526c76906fd29262ff8864946b1e346bb836f085a41ba514c1790c1d288e3fa92889433149c1844a13880a23ea507c5f90b9d27ee20588fa93eb026c26849ef889a41824f4cd291306478469b44bd897a45024f1d0d30ac21a024efc2510fca0fba4ecc0510792091a4e9c11f034526064c089cd939a35541e18da4939b0ed41dc8e2a84cf149c13349c98e32036a171c40b011a457c17149c38ece1da471f49bd8c7616824d2c67f11f9268650a802a933b0d7c1fd838484a30c741364205840a094210ac4cf042a1b724ccc1791b11264621284f0930f468c3dc497f8dea45ba4b9c42123463bd24b7c65b249d25ae32d86311499258e32d895b8b0219ea4acc7d90831253e215875b192d25363b588e30f4e459c462884b0b1e0e1220bc2ab082d251e96e8e4508d639fa395c72b0f5d1d2e342877b0e9524b62f0864523c524ae7579191074924a64948b8307f22e02494c40307fa2ea2488c06319c520063b488009217064c0cc81d50c45240e6788ce708de33a2446c04f038d222e3c487b890b3210c3dc44eb89d6478a42bc04d009206e2420c2ab20d5043608690be884709742118c52902f18d409d85a30ebe15f42bf897d0719201636f890b07b91ffe1b38a0514691f5637d850a8da30ffc36847cf821206523e6c04724311f2e076879b808e029a39fc02b093d1bbe04482a705f50e4e66d8392887b1bc417e852d1ee10a1e207914f10b210f213fc27f050d0abe15790e90dde1b2435e8ef08ddf43a43778ef88e7737cc6b483b519f11bbe874892a857f009c18d82be8cef1bdc15e82fc8c3b44e43d746178df2456211ec13d047918262bc857d1c3517160aa836f207516fe37d83450e6116d623b90b68a9732dc20c454986ce04dc1c645298e7e1cec1bf424f805204a4127451b86ce22aa28cc6fd05fd13c61b3841923a211041d5804d1f3508f611e87e289cb075495a448d8ed6123225ec14f097a404a231c4cf08c6447a252c70f0c31067e1af840904523b0c1558ad5033e0e12251c5f70e711246205921a890f102c3e7447b8bbe47a2222c6f7057a1bc2215c4d90915104e014915108ea0c32208c6f50dfa06aa1d0c7a30ed24a1219ac6fd14510c2619083a083070c540c142c78a1e1bf48d486310a2d0abe86b849121ba39f2144c561230a0a162b086370ac909ae07e826a8503139c27086310c4909ae18a924684cf1cb42b2425584360b1a113c0d701861592104c02709390726355849e8377075c0ae41ad805612720c3c45114a9060618d852d0dde440c27084e3004e187484282c082ff0d3439880f7054905ee3c6842d0e0631ea0a7c14f201a12c489e414f894a12ac80d402d8f4200b2093c2ab100503fe1fe836514dd039e37d834104a902c62e285bf0ec101a6034826a80d73e347c184f11e4d01a686282a480ab38145dd811f19c901063198186807b1aac5af402d8f461e946e540178c7e1432003c341000e015400b8f0d00823c743b684110f3609fc614401780aa001c0208f1d068a0d04947874d0ea60d1c19a8061002e06cc0db896b04f224a200bc0610082001c02a83450682) (ReplayFast.packedGroup 6 0x18402f878d075e0d6c81390cd0e16260c88d805d003610041e083c312ee297c3d28a3d123217fc5888afb0ad6299470d82a116c608841c2884b0e962d52532c11f03da24ea51ec06100be0ea42568063000a1edc3ee49c5957a0f0c4e2466580c6018402f8665212d25d6030805f00ba3fec1cf8fe69233017c03084ad00c6194c3ee4887a082259243fc6fb0dad1c2e532870b0d9229fa39ec56b14551c2e4c18a908cfb013c93c44f98dee19f434544278af620b2189c421206e25ca167c0ad238e07e42fb8004815b1dbc431838f147a25d43af87590eba0db430080ad12fa2b14578806105461ab41a582ae815b28f430085ff0bb20b3c3d2838f0442218c3ac875f049247444ba8eb5239a006c4b881eb0e1613e4056876506262cbc36186cf1c624b4473043138eca1e9459883ff062639bc77291f91d190c4e3b287a50d92324c71b84870556261c2138429123207d44e440ad9d6a474451e86010bfe218c3af89710e1613e412481eb00360b3c60780ad0ece2ee439e86c51d2a11ac189473d947a17dc3008db11ca513e600d8a3d12ea0d2c0fa81e302e20a8c12f871d01b50c4e300853d09f20c4c3848be489f31c2465843138f4a280a056c2cf049228f4300838f0476218c3af897103d6303c2ff80ad003617dc2ec822106da1d648e88975239a36747738e8f1d8e32ac7388bdf18e614f4046873d09f221fc44391bd1076226c1708ed90556261c3178ef703ea044c1898eae8e7b2f7c22f84a90b4e18bc0cc8ed90ae2226c0bc864511523c8c569889d0e7936ce3d68a4e9b6328f430085ff059e1e94431875912ea39a45e5898703ea044c7578d3f1cbe36b63228e9a9a7f19744384c739b3a1dfc7634c0f87fa0ffc5c3470b855e0c7c1a581710545044638588630ebe04ec1c781111816169a088c70b12ea28f42fb813b10c61d7c79b875923e2474475a838f239a1dbc3d6863b04860054578826502211ad660786b50d833bcc3668e768d6b1b0435a8e70981f30a462086b3188904468e8838f22161d644c38111039a07d464182189817014404a470b82760924431875923e225d46058a190e15302e3ac898684cb1d743ac875f04ca1ab24bac13b23a247344ba4a3d827647441c791cd238e28f405f8d11006a464c0b94a3d82760e3c431875f0b4a014448885a30c761eb479b875923e2474475a8a3d0eb2261c3ae87590ebe1edc2e6811102e60a5435682ae975b0ff41ff8b84975739b405e8c8e949f1bc418d906c86330c645a44a3d80a228f412185bf933e28642df4a3d86961cce0fa8c828e1716fc10c44eb9b1210344c342cf83f2218c3ac91f10ebe04ec1c791cd1b6a0b3c2d285a7061a42dc2fb862f0e16092411d80ad09d637646de8dc1175e371c6e68c7508d614f4322808d209a463482844eb82761c2c12488630ebe0b3c2d3862f0b4a17dc2ec90b7061a36d48e687650e661e8c51e84eb175636c4638864508164772275c7a30eca1b2429e8bad1b8a31cc7108a030c8a102c2754a3d9b5a1b246df47339b661b246e4470b90c61d648f891cd0b3b1c2c2ce86c90daa303a2cecc0b0d9636da167d1cd0276218c3ac91f1059e09242ce870b9bb230443668dbc8b3b473409d91d1059e09242ce8c0b077e34ea2ced1cd0276474416782490b3a1b2469f459d877e1b2460742cf82760e3c0288db5239a4744167886306da3ad4385859d149e00a22cec13b08be218c3ac91f106da1d7c8e68971089a36fc0f58c731b6e376429e8bad0e6617b43b2808d14061e8c7a18dc90b3a2c8a385c13b071e014422f8db5239a474416788630eb247c4110836d0ebe3ad43858c7514be00a46de897103d637045d7853d011a13e43598c3f1102376c45f8701163e3772385c13b071e01448e691d1059e218c1b68eb50d921c2c51e80288e17473409d838f1d6a474416786c900a2090c00d86c31b761ac49318db903ea1c2c1844db5a39a218c3ac91f11ba236d43648dce9d6b0dac4314e9f8c7a16a218fc31f04d934be21a9190929b047c4a64bed97da0f1c6684cbd87862ec2651c179203930fe6ef86c51b7924161dc8d668d8f0ee469544db8772358a24dc9191dee44cc77f4275810609d21e4c7ab0d01098e41d8d808433086448290e51cde1b5461f4219843239f48638c488433438c87286c71851085e26d8ca281b3011490b844b04c61aac4ed849d01b209b410b821920460f22131c04504c601d412c9217089609847bd837313b634bc8758461038d098e2258045242e017405f80c718fe127424d82630d5232f2305c4a90c153a6e2b88a289cff268c17d4295852a206a703caf51ca5364e3b387691d6532f66c98cbc982f381c73f8e0d077e305a73fc3bd077630da703cc011b060f1c6a44e0395da16926a7c7610b1316242c38028983330646ce8c03078e353a60ccc1918820eec7124c19877e0ef460c4dcb9b4a38ac2078dde9b1f12242ee912e9ac3073c3404be38f7228643404b0396062f8a6aac52d088934de1ff83fb173134a66f88e7d107f0f0c67b43a3857a0e8a124c237071d02de05b824907550fa6042883e8227074c1f481129a2b11040fa8308991b10841f74b95972a463a26dc5eb0bd23232189c0cd09b60c9431341cd839a10fc189843706ce1e341d7456581fa1592686cff90881341e398851301de)) (q (ReplayFast.packedGroup 6 0x85472f86b11cb1085636e89c30e062af42b682151cf639dc34384cf12ba356c4d4864311a6290c6b483650efa230a10ac6b11ce61a1c2b6821502f207ac5e24abd9c8e1ac472046dd9386395c71f87031cda1b743bac7091cd51b762b68e710d121dd4267895d1ab61b7432188d31486230c1b28d62946303745188aa79cae2a4672f86b10e123962518ca7f01ba2a445538ac50e12270c55e83f9146239ec569c4cf1ad928c64ae8a310cd52b1672386b10e12390255ecdf3156b1ac46f64aa78e060372548ca7f01ba270c4ae8e3f1ce237ac2b683f90e0639b42678bb30e1239ac3ba868924f640fa53fc0dd13c336dc2cccdbd0d62166206ec98301ba2782532c3c319cd27a600291be81bb03743cbce451c7e0ab63618e4681bb27a44e1895d055e282c06e82ad1cba39e473e8a311be228f434384cf0ada11bc3cb4a3d87fa0fec6498a6519ed28c634384cf0ada11bc1fc87979f7a2ecc4e5879724f50ab64e189e9055e282c06e82ad0c8f1b0c72f42ad938627a41578a0b01ba2574323817d055a287e1fe83fb0d86086450b8a5f1929191e4e1895d07f20ab647a88a30936133c4d4417d8d8637ca06ec0050f12257472b8aab1cda2a945548e711cde15b42678a311bd628f45d988e311ea45b40bc817d119a48ec3218bc301a6290c3dc8a1f05560ab438e8d63085215747308c8f09c6436c1df83330a82191c06e91fd225128f651e8e7094cb086452fc237067a0e3c0b582a4947b001455583fb19e246fc6b183ff17860ff464783bf11e2308a518ce6f1cae15b44ae83f91766239c8b68179117a190c5e18a1f1cc217a47d64a1f800a2aac3c4871d0f720c840f04a0b9b6e36ec3618dbc93d3260c47449e583ae21624f0ce391c6e1b0c71849d587fa0fe463b49c5800a3b3c1a48d0c935f1e243c082ae9313151467c49778c5e1dbc40f442b857a2624222423f8cf608fc3ad842a92cf04643f04965831a0fca4b0c631230925764c1895c885718c426c842b2096189a4aec7a1121225744b087091ce525863d089091cf61ac4736495d92121e8424d45579c8e155c7384957800a16244ea8028929318b432888870eae19ec5b049458e060aba49dc6b11921248e1e18cf092330f0c4f449098e0623a638982ae91b337bc4f483c31cf5221e002865112862f8a3f3d2411c8d1d1e2fb87f28e1704a4370c00511d1183e002823312fa1a546a741819dea1d343ab842111162a1c4918191031e18b4311861d0a421be40c045998e1236e222cc3b919950f766dd86c31b6d0b3e318925e84ff196c2e84115857218fc051827f089e116408a427f800a378c01483eb1c1d04b600286e10cd20ae42c440d3911610343a383dc80c7101430740618df2462202fc7a322d5017623a89bc8037001409e812c80330dec1e1873a801b03f494640059306017c002801b04fe25dc19e806100ba0a84006801916aa091c03185d9157a23643b3859914be1e94002801b04fe25dc19e89af1276102c1a58b7303f2221a031c01b04fe017c4bb805d000a0d2c06980630fce2af42b2908080bf017c002827f0036255c1a582cf1569017e002805f04fe271202fc05f0d9e0b3e3618aa681d30ffc3d28a4c80bf006c1a58ab50d92006c1a58b4e800b09fc02f80e9217225dc00288d90fce25942ec89450a6a05b433988b711220b3c4ae8909077231ec4a48961208e37d448c91ca800b1f9c00d8b3313ca0012074d0b900be14d413f89770fce25944ab90471bea17b4037905d12ba25842b68673116e22445b5896680bf1f9c38580e900be09fc167c9e1059e255a4f0c2cf138b1b244b342cf859e006a385c0e900be09fc00d82cf12ed03a602f89e500be04ec002405f84fe018402e80e900c601744e2816d04fe018402e805f01d30a8c4ab405f8036017402f87e702e61814385827f21723fb44a483b9128a278435e80e8938b416c0a7470b80ba018413f82a312ed09fe3858abd04fe1b4c5b9427f84de09fa385c3bf0e1627124f2c5f72091271636a8a0a92eb0ffc514496d87fe2b9a4afc81f03552466030805f12bd23660f5801a84ff006c030805d001a00641468fff04fd1f9e0fc801a8e173fb400d466582820c3228cc62f0fcd12b63d188fa886f028c28c40e9a11e25b2068cbef1f79033e1fc8c1e81670504698830c80371c2c00d83bd01d202ca00dc70b130603a400d85d9095a03440678a31157a166421b8a5f081e199425b89748b331fe43f091cd0442046457d8b5508da166444a88c5163e1acc5b68b630d8a1c045b940e99fe612b2060c769240d006e2568ff311b212b402f805d02e607b409d801b0ca62bca00dc70b00360ef4059ca0b0d92287a00dc0b302322364256877113061c2c06880c1003600345188abd162224ec57d83bb080a15ac2ee89770b2a415444c89af102a06a40468ad916aa11fc30b846d06aa421c89340b3895a260c38580d1019e018c030805f00ba0da40748387086e24645188abd16222bec52f85dd081e432486f8d8f200a43dc84d803101652466030805d077a0f1c150894891b312b402f805d20ad12b64c1870b138a23644f2891900be01844c188d907521034256870b00ba0f0c0b98119204e28f452f80b503da2d0449d8b2713fb19bc0bc8b47101524664c188d90e16260c4e2891913cb260c4f289fc9233) (q (ReplayFast.packedGroup 6 0x7ec15783dd800a1e2438e90da879304744e18deb07f239c44ae88f52476228c10c82af0e262bea0a3ce711cde38fc08e80631386257471881471bd60f2467883fb0f8a22dc1ee8e61156a1b9c1dc86431486358a1eec6511486136a1e4c005138604740a38deb155627a46b1836504320abc52f8789130e10345b041479ce2248c4ae83f911ea228c91d83f91ce208641578713077a2bcc6b1411d930636dc2cc8a0a8237150489e40639306018a06ec0050be2155437c86590e0627d41d2406381ba0f744ae85bf00c636bc71f8c8909d61c0c0938e4280c7001403180dd07ba1be408d81f913161c3c0a385e9158204720a3c00503f2262c38786f9154604764958559069e1cc208dc3dd154e191c4e180dd07ba018c2df89e10236051c4e183dd00c616fc4f086470ada2eb41e4811d088f001448e918687932aac36e411b9322046c7388c95179635a40bc83650e062dca08dc991175a046c2b687030791047638184d082372eb45e18aab13d2358c3bc836515522a942b684e912ba32dc5619167023a046c22384730ee9051e7388c9519f21f9c1148146928317c436ec005230d191e0f580628b7f0f740de80628b23103451244d192ba0f246c289748793257447d86b10e12359473986870db906f6002897b0b7d018e1ee8063014b2b1471f406387ba03744e18b11014a06f44ea859107922ff455a80631282397a031c4d1179632dc3f38cf90e06018a268c70309a10f2655389c30c8e29ec5e58cb70fce0f2467c4a7b93aa1ac4381870792ba1c2464881271ce5191e4ea895d191e1c2473587031fd239b22c8c0dd07ba1be483b8ad9000a03741ee86f920ee2c440de89d5014a270c4ae864717fa22ec10b835f0e1e2ad411483c3158239a43d388fb109622fc1c28591163e2fd43838a7a956b2a0473046478c8e2ad45b6c9591be52ad62b686f920ee27544ae8ab519f23254734835f158623d4473801908be46f445e878d002e190c3dc8703081a2db255ac6b107861be483b8c788c8f1be483b8b4c837b029458883dd01ba06f43239123086e2b6455a88bb13861c0c26887e7196e2f2a55ac9c3156910de32a8007086e213c1078b9d8e06268a55ac56d12ba2ad431f8bab176a2ef255ac56d12ba2ad467c8ac311ea0dfc22f91bd02322a443f34ab58ada257455a8cd1158623d41bf845f237a046408f8a9117612ad61e18baa9523028c5cf81b9099a37da323c1bd0e062a443b8864713860f245fe806393161c3c2ec856d0df241dc4ae84d1179605e403188f50c8648ec3848c1f18aa35a2268c98b0e1e17642b6895d0bd241e45e0868711f628a436e8643183a1c2462a43c98ada1dc432386f920ee25741e48df3179639a40bc8291158623d43d3853508be46f440a84d087931dc432383c912b31c2455a43c98ada1be483b895d15860dfc22f81190d620ef41e4853512b20a445a7c7091cc525663848bc4879325743d3881511ea46f437c9077079205e4268c613099a319c28743c9a3a22e720dece571ce237ac73089230bd21be483b8bc302f20b5432287091c960ef46b1827312b1029658883dd01ba06f43818bef169a07b431b85550df22f2430b85d9079213440768ae9169e02925f7c7710c2d2d3e00a9196837b037431b83dd162221fc5a781bd17de2f265e48ad99cbe2b646f34bef800a17c431b85550bb235847b74bc997562ef408f83a7113220543374bbd997a2f2a5d5ccf916ab1ac463c41bd8aaa1be405183350a5a1c0c0de4b4f87ba037431b887f16992c464f083dc828f051c4ce48b187fa0fec627479787f646820d0c6451162068416a43dd93060f72323c3f913aa0ffc32a8bb087bb0f743cb44eb87fa0fec1ff8c8919d22c445de43dd8c8e03744e181b3055e1e245aa83dd13d235a40028e5f1b7a25743d38861169e13aa5b9ce7b0d0e1e125b6c0bd1cf50f765aa82af043206cc1ee8b6d0d8639745b98a1713d224125b9c0050ada1e244ae89e914be359c4c38c93081a2dcc5e481791b12216c38986dd0d0e39e25b9c40d13d2359c1b290770dea02f473c4b6d96c633c41dc89e91ac52d8e002878913d2358c4c38365081a297c5b0c71317552d565aa8b471b792d561ee8b2f07fa0fec1ff86c31926285c5889170969f05e40f58bca968f0ff41fd83ff192a33e45888bca966721144ce49918f1a2642598cc610caa2e72597c3fd07f60ffc6478cf117862c463b886548c8f1e5c58886471cad2c4650588e901ba270c4ae8b1109360864157817d0d0e0fe447187a7119a21845998b2f1ad22d1c5988c94968f05f41fc895d0f4e212c47388970ada09cc50b800503661c7438f8b4f0d3a2d1c2cb4b4f800a26745a3cbf50fcd2cbe1fc8365081e2cbc05e8c95076a08dc67c4b3387f2257447188cd04321a1c36183bd1ace0f0c50b827319262cc615586de965f0d94207914f183e02f41538179192a2f2c593c6fd01460bf2588c95d1ce237ac1fc88e30f4e23344308219055e2bee1de8d631bd60fe44918af384c21e24736836704e6323c1d582ab0f6e034a578c2610a35191e3238e5c95b30f0c6764abd877a359a518cd670d8635a20bec17d1be1098e3898e6a842b098c46440dd9306037410a8a3094ff0ff46bd4a318e1238e471886b11c65085606e8a7f14621c2410a46dd86ca1de446142158dba) (ReplayFast.packedGroup 6 0xf5e48c8dee80330344052800501a2018c00c83d70f16196c54f870f21b60d3c68a43d78be216fc1eb801901a204744e1898b0c9e2eb4243847b13221c24294855707ba3252294c95d11f6224c3588528890f2eb44c589c312ba38c45e18e4b1cda323c2b582ab06fe121c08c87f121cd193e1a286fb0e6517c60fc801888f7257423d8e531cf617c46b4856b0d0e225c1b2877f10e911ee4ae88fb11261dd21ebc1eb0033034408e806313860f5c00c847b0b7e191c41785810f16196c3dc87090e2217a43d687ab04aa2274327834105f203ac8ea80c310862fa43ee88c388a618aa327c70912ba193c38381271cf51c1e3588706913b1ad443dc6b10d963092417c95d0c8e23ec44985f10eeb1ac438485288dcf19b4717464787f20ffc5d8461992ba23ec7de88930ad62bd42f8ce391ca64b5473445299c66398c96a8e4c88f725747388deb1cc22f0c55a847b1c961e2c32d87b90e1210342f48e0b0f5a48bc148447b8ad60f0c67883f912ba23ec93f83bd06ce358a00cc3d701a2047403189c30ca218b438187090bd2006443f852908f500661eb80630ca218b406887090bd22d348918703023a270c4ae898911f623d41af88932476228c2f886870c321dcc3c6916700324ab230cc62d0ca21ee420689a9163a0f7a2f4c78b105e2ea2294c0050ca21c0c4a185e90f1a1c3c3dc8711086a186223dc9d512ba39b47358fe9191d0f5e08e80630b7e191c373877508f60f5c2c0878b10f50f5e4ea89c313160f5c294447b80c611ec2c0878b0cb621ac020885514ae216223dc5bf0eea04744ea89c30dce257447d88930be2049c64a8c8708f6322a3bac06301a216fc32386e70c661bec43f87af0ea21d343ba887b8cb621ac02084530ef31f7442c477588f2262c30283d71f911b9e7388deb077a358c8f389228c8f0344323806289a3134471c43d3800a0f4a327c93b1929191e002894307a517a64ea85e912ba23ec47a88932476191c6f08df308f63792323c5f10556453c6b48d5908f635722f8ce351cf611ec72745e998ee32541de8c608b7f1c0c0684529997e0f764ae88fb1f7a200445f856b0b1e08a467543d78aae11bc48183c31bc10f263b8881e828f024431340d19306047403189c312ba051c1e483dd07ae2d1c06886430ca2196c2f48e6881a307e45218d6906ca2d1c723863112ba14a48c28c950c8e262c729856b0efe0342294c6310ea219ec2df43d79cfa25746f983f90a5239a41eb86430cb617a64c591dc87af0fe44ae8e471cd21e9c41d88fb112617a423985f1192a191c729905907ae1dec73b83290e2639ec34e8d808c8f18c42c089630c4639ec26682ab13950f5e1fc895d0f8a21bc79783f911f6224c82c856b0f4e20ec068869d07ae233a2f8c5e91ad20fe44ae88f5114618c42f88e530b02258c3118e7b099a26a22f8c95d1c8e23ec449888920b2046422f85f10bf7499418b45f18fce474467c45e987f2257447a923b0c620d9460f914f02ea0a9c87d8625129e394c2b4887b1cf514a66f983f91c8e18c432881ed1796336c2f4886f0ee6221c3dc840d0be2176429445f1823e17ec67c45e98ca237cc1fc895d0f8a23ec47a886f247617a46b4878d0f7210342f885fb9e5e2b3464a45f1800a10345608cf9144a05d40fb8a8b061117a61fc895d06ca307c8a78175054e2d044a785691cf61a1c46143dd8792051c08e8063138625741ee8e450bd217c4328865b20e239442b587770bf6191c6b3878d084a086415780d104c24222323c7770ad60d9406845fb87fa0fec6498acd19ed17c62f483dd0792047403189c31486359c1b283b9055e33dc389888b159a39e420680bd192517a61ee8e45023a018c4e1895d1be20fe42f486430ca2399c83891dc8bd30f7408e81470792018c2f48d671be20fe43188219055e09843898a8f1cf2188c26683c3139633dc1558273192517a61de8df08b332754566912287930f247238e4507bb1b0c0a343c9800a0f2423c814700c60f742ae8599158238e473e85571cd215042f8913d13161e2c32d90ff0a6217a22f8c005158218143c5865b0d5e39dc38e85e983ea436a2ccc3dd0792051c08e89c312ba1b0c4a39071147a23ec4008fbd117e224c08c858f217a08841c78cf687bb0f240a380630ca2250c2cc8e7d03ea0f743588e748b33018c27585d90ca218b40a385990d86155c4ae86af1f7a39dc2b487130b7f188c2dcc5fb1cf513ae316865109d516661e48147143e04721e4c14707920ab472244eb910e278c3ab864e8793051c08e89c312ba0f240be83f909d639f44a3907120ca3ef447d81190e8a22fc1de869f0786359c110872f142d13ae08e83f900c6270c4ae88fb11ea224c91d86c31c72155c73489b90a824b542668e5310d6160432d8bcb0c560a440ba8c1f08e717644c5896f18390f260a3811d00c6270c4ae862d079238dc73e8df107f223ec449847b1ca21e2c2fc88868793051c08e83c90d8611ca268ca651bc111ce031862d1386257471c86af11f639dc44987890e26221c73d85d91ada47a426680e31ca50f261fc817c828f047403189c31c7e051c1e48473156a2cbc7388e6f12ba23ec44e86b71cd61e242688cf10772358c2128a430c86196c725856b0eee16e42428ba10431134635b8e6b155627a46b183bf16c6308a239caab0ca2)))) (q (q (ReplayFast.packedGroup 6 0x46c03180191386257421d8e7d17961014867886f08e60b6c202895d1cfa1e9c41d8ab3192a3b7410c447392ba2f2c20288e71026433c4378a1311261e9c2398cf90fce274c1d381751cbe11ee31890fa88e720ec202895d06d22acc64a86fd24420af415388031cf510ee031801908760f0c67b83bd04c6359a21dc6c305bb37ac73883c319e2018c00c83bd04c6358a096c11b0072270c096817d138600e408d812d0032257416e8e7d1c72155c5e58e690a820a445018219192a3b7445d83b50e7611cc51a42dd92ba2a2420288e7112e1b0c4a3907110022cb408c87e119ed098e21687da825b2ad42f8411b8342001408d863700c6194c3c5812d158217e45f1412d825a006208dc11b034305f46f5411b823613ac01c8063034239f473883d70a5107863578e7683430064329812da42244743618abc823717e4031403980c600644e1895d04f600e431f8639023500e60d0817d034200e400c812d0822018c0f08e7d1cd2098c94982db91760ed408e8d6884c7006413d8e5f0ada270c16e41e1834200e400c812d08221b0c83b883e834300e400c812d0822018c13d8e711cde37ac55a8e57034215b400c89c312ba239c561837f115a117c08c86b7152239ac38981aa8343100483b8cf0825b00e4031801904f6270c4ae811b823605f40968e7d1c72155c7348e5f043206840f086af137239dc26787131cf50786200840319f223c410b41a18aae08645618401080633e44788c94825b006436183bd1ace08648ff82ae823b0dbc21686d88237018c00c827b138639c47378deb1c62395c2b683c71846046c73681ab11e233c420083b9176635e46b1411b8d6e098a01cc0050032018c0bb8431085e194c9088039090e2b2416d81e10a5a1c6419a854e8073018c2fc86530072149c4f140d1a24239c2031c0191386257403180d1025a262c08d8631087611ec08e8df3179639a472f8405219e22dc546411d88f6257408e83690d3623ec54484051bd206846f3443b931639c47258e61169a395c1b48a8d0d3622e208dc6051316046a096c0d100c60064316812d08f6018c31b801901a218b409689c309a2166473e83d78d5e1c4c73b412d938639c46f58e4b17862d3472b840506d21a6c25640d180c618fc31c83d680c7034423d8063025a262c00c89c312ba15ac21d8df3179610141bf81190fce1f8467c443b9386006409680d10876257408e877106d21a6c47d91850c9d0346031812d131600644e1895d1bd6392c5e18b4d0ad603422fdc369250d10ee031812d0c0a262c00c811b9386046c2f884d1087517c64ae8e6f1bd639845e18e310b7f1014968412d8b7e11ec2b5806307ae006420885bf1316270c0968e7d1be639a416ec2dd20ee33e216ec95d08021e9c7de883b08be17ec64a822906520ed416e8c631ad104b6949812c87af16fc302898b023610ec00c929307ad046e2ae84791cfa38e42ab811b1cd116fe00c8deb1ce20f0c9498cf080c700644e1806303da16fc23d856b0be22574383811d1be639ec5e58a6719f21a1c50987e7150a0dfc6b485d90f1a0dbc2168d77110e41ba383c95d0ee20da48c2864f11f61f143d3886f10761a6c73e8df31566325234dc56b0bbe49fa327c7991762102c63b45f18dea1ebc3b88e070ad61dc44ae811d1be6492c5338cf906fe17641da8949146a35a208ec11d0786285a2dfc1ed00c623a423d85998032270c4ae856b09a237cc2ab8bcb0a52101462884ea89a3177c1eb836909a114a672f8df31c7239ec5e584cf080a35b2268c56b12ba49fc47d817d080a45c2243d18512fe153a23dce5308771b0c72843d789a215ac4ae846f1f7a04b46f9840119f104b6361883f1be104763618df080c700644e1895d1ce237ac725856b0bbe018c5e18b4d01a30da493f8a1280c7177c2b580191386018c718895d078633c43b88369230a49fc8f78c8e80c700642ef856b1556270c4ae83c319e21dc41b487af24fe22a446988fb0806323c11e86f71cda018c72b86510259018e8aa817507ea0a9c8b140418ca22d0457b86268033260c00c8e3f158a034200cc063003218c4068847b0876018c068801908f61c0c31886f900821b5c0fc811d1386257424383d71ca639a473d8bcb19f215ac343835f023e222444a888f113220dc91d87c11096067c3bf8c951ad2145e212899e87af262c28b85290f2e257447d88f511261ac41eb45298f2e25745df8e4f19d60d7c4a6451792ba39247328cef0ad61ddc343835f1c7a21d444b8f5e890f018c0688019008207e44c586310df21b5c08e847b0f2e270c4ae8e4b21ce481a23dc1eb00810f763848e4c87af416434d83dc8083018c00c863101a201041eb843b8cb61c242f443d780c6034400c80410e060f5c08e85990df218c44e1895d131610ec23d8e530ad60dfc92587ae88f71c1c4ae8acd11b21a1c47a86b108f510ee03180d1003201041eb898b023a166437c8631138625747388deb1cc22f0c7258b4d0ad60a447de837f077a14d422f81191ac6145c39892570e5d0f5e002894303ee07941d2404180c6047400c80d10b321be44e1843720ee1c0c5a6804107ae37cc64a8e7b19f20aac1af9125045202f441b843b05b901062c0878b0cb621ac020870910321de21ebc95d11ea1ac41eb868708f72bd41eec95d0ad61ddc3e0835f18f1) (q (ReplayFast.packedGroup 6 0x126c3cb8e39027e25c4238843b075d1e5e4ae89b9099a133c0e88e5e8ef341f4677460788fa0a360258c5a84d301d44c0873b0d8626ac6784039807233e20fdc1d70bad01d600c863d028202cc1c5838f00a20dac1b689110be2074462d807503f6302a03ac01902820e3c1c587590ebe02cc02891d10ede23c404b82ef00ea0994134828d1a12304a1f4c9d51b4e100c63841fb828218f4626823b0be2104c0fd81d1018602a462d41fb8282104c25690ad03a21e7a06ec75b0c1100e61148c948033006401c8421206e049406e41818cb207ec1d240dd803200e406e811b83c6108481b81f5074903c6387860681bb006401c8421206e1b2c3c482ae81571e2c18940a58812102c62740998ca2060201cc9830071018607780aa80730184052803880c3260c0308df31bd6256401c40619306018400c80dd01e2026445d83c30235001600283e884eb001413a4777800a3b3a3bac0051a9d16260028588862700141894763800a2f8a399c0051c05044600281108e0f001464b427d800a09f230ac0050c29172600285c88e0b00145764471800a11c2373c0051391049600281248db3001450c46cb800a261a34dc00512e5193e0028b188c9b001440b424f800a093a086c005021919060028af88c33001459a460d800a1ffa252c0050949181e002892a8bf700149114187800a061a2f8c00512a109ae002826a861300141844413800a104a2c9c0050c99163600290da8a5300148a64333800a0cca283c0051d5d13de002903289d7001453c43a5800a0e92273c0051d7d13460028bf4895b00146b5441f800a107a247c005196511ce00289ac8877001463f43dd800a25f219dc0051fd50c960028a7485b7001450642d5800a2ab2165c005091d0ab6002850684f700141924263800a0cea10bc00511d5036e00280da80530014014412d800a454208dc11d0e75026607880dd00c200e400c89c3023639a467c8401042e02645e587e70802257414882b30a6a05d41da812c842f00644ae855710022b0c3f3827b1cbd046e078803901ba018408d4099800a1be4388870f0d1a09ec31f875311f2181c06d855901322e4c289844d0e06139a08dc0191386248c10b811b0595085e13d8217077a1ac41ee864311fe35dc38481750742396210bc40116a903c606e8061007203c410b87710032098c60e83bd0d1a2f2c20283691386257415687030ff21f848d6811902ea0aca156c0191dba0eec614421781e200e43b880190df21ebc31880610d1a270c4ae82171796397c202856d0bf5085e00c803900c21dc4078868d0df21ebc318821713860ab432782cb92ba0b2a156c0190ee21be43d78631042e270c4ae82c9055a1014165c7c5116e0ef435883dd0c8619b45a742ad8ee21be43d786310d1a0ef451a8b30842f39c47308e57055a190c16a81751aee4472078c0dd00c200e400c89c312ba0b2c16d80f10c9e085c3d3881508e638e45e5843b011a16340d4447382f60ef460e42cb80c2037401c80191386257416d82cb01e2193c47d87a70f8a23d44498815116e228c2398c951cd238e42ab8bcb09221f445cd8ac30cda13340ba85691e9a397a239c7710d620ef41ee86430cb61b9c3208ac30b26207c72d8d5f0e8a2c0a1eec70924223592078c0050fde0da43b8878b0e221c3c37d887f0c82196c2c087b9234e10c458588550a0e18ac1f580f0859700644e1895d1ce239845e18405130a0ab206ec0610072006423980dd07ba381c4c584ad09a239a467c87e7111214a44488643059512b634687530c0e0dfc39d8487878621e21eec0dd007211cc37c8019138641dc2438e53177e10141ee448788e600e437c87710f5e18c403090771316270c4ae84871cd22f2c72f840522ed121e00c803908e603744e183dd0df241dc243447380c2262c01c89c301ba12b42398e2d19d611bc200861888e715ac2398a651c7111ce4c5895d08e62e6a256c0dd00c2262c01c801913860b6c25684eb07ba394a275c95d0ad62e6c1ee8e38895b10142438bca86ff10b49088fab216103767388e4b169a00644e1895d06d21a6c16d8a1317850186459803900c22db46f54061807200641bf81ed095a046c2758ac1179633e43f383a71ca615ac27b85290c86194472f80dd192a08a4030845f0e0a1662030c5550012018426680890c1a22bc40a81a88a5348443b144f7803238e42ab84f6874f00141d344f78ad6165c44791bd076a35a490887030c86194473d911f1cbd13ae00c837f095a13461e18bed0d6221e48ff8cf2895b07b41bf80390032270c3b882dd0c2e13445e585571ca615ac25687710c2e38e444a888309d618b472f8529192a023427b84cf0b331c0c73d45299dba1c2435a44eb918a1dc440f92a71cf510ee00c89670875134616e848707b912b64b3859687bb0da44ae88fb0d361ac41ee44878c9e101476e86cb16f111ce2008709131110ee4e1895d0aae410a1bfc03903da2f0c202837f16990e9e0bb84311edd0dfe7388019138625741b482dd1c961a6c47d42dd800a0da438781770e2210c40fb8b0a855b484488e40398072391471f898305590b6e9498018825b257447388130352022444b91dd10020dfc1d3864308be15a4908850f1abe136426984d50501046e2008405171900e64c1803880c71a5494a403985ba05f416e812d0072) (ReplayFast.packedGroup 6 0xc2c36e451199da067c72d4487931a1b72223ca410db90ac603a844701fd049e100876501fe01d44ae82b107921c0c52187090c86145c0938991116205e451487450e9224ec3c2866a824f01d407f85170e06257411588b108b22e140938bc688b301d421280190ede18f439584408793080403a822b0792169a1f4c3b919e50f96451824a87931c241dc853a856303fc52089e91a761164115c019015a03fa0c0c1811485080655580ff0dba01d208ac4cf0ae205e449b861281ff03fc3238e711be601d44ae811519f210041da8d690e0639ec6318802822b045407fc6471ce201d400c865901fe33e46de83e90ece25741008c9504562f2c47a87a7247620ec425819f0b3108ae64a8dbd19f20d7c1f4895d0c7a473c72987091cee1a144ca85691265080667c8dbd07d21d9c6f9895d0df629545e587a7102a0f0461483410e1208043178e5f02f20ac4377901c840339dc2438cf91be61d9c4ae8e69179623d48de8abb157e1ca4729889b1cbe15ec1da87670f4e0f0440a88f524763b8c46588b711f60d7c342877b121a459c1108381045615d42b982b3035205d4044887105ee190c153866d1a8e16b410086a681ff19643238e7100ea00646f98e690ece03fc5e58dbd07d2257477188f5116e48ec1e48c9507ca17642fb91dd1ca6190c54687091cbe39dc38181d10d0a39ec26687be879304ec37d91d10a1635a46718e5e81ff36f431e8a5523ce0f2464a8d690a2203fc73d465980ea191c0f28ac10d7d191e323865900e91b463b7863d12bd1afe38884a48c8f1afc323807507862d5235fcb4d0c8f01d4323865992b237aa323c6e900320ef403a813b23a2169e35887091ac90fa61f48a550b4d178e35f8e6a84a7094c0e845b994ba184a211c78b0cb61ee203ac01923e601d20dcc349066e036a088c789011503460ba81790c8e397a03ac0d1003202b403a8e7d19ee24140688075157227a203ac0d100ea044456086af1cee1e240bec1f50e3a1dda088c6c300e902b609d80ad022101d67388075178603440be8cf1081206e20f0c789062506e63b2895d11ce22f41dc83c51ac6308c52186430a662aac0f181f503f2036c73084230cda178c72541a183ea1dda0bec0d1155627a46b18019077e308c09d80ac81a305f48c181a102fa460c0dc8d290b7206e406884870d8633e41e08c2923fe07822dccb4d03730454068c17d230603440d040d98af21862068c17d230601d42d3817d0032257406887670e5e36f473e8bcb037239a447388f5115a48ec1f2848719f216e472f81790da2226c51281191ca610343e587d72226036462945b98ede15ec31787f30ff604ac09c8b230d5e12b43248e7687cb04ec3f98e5f02f2307c8e88d6883732b046de895d0c6a17cc0dc8e531cbe15c40bc8a2911ea190c91d8c1f1ad21e343b141b98af61fcc05a8b4082fb00640dc8deb0c0205f20dcc0190c0206e43b385b90bb201d400c895d0cb210142fb85ff239a121c694878d085a27e43618e691ca633e496883c11c7230a44c9825d12ba239c45e91dd151a190c72f83e503a119665e583c3239a2e320dcc0190c0206e42dcc0190c02068400c85f70cb201d42d385d912ba1ba43b3872f1cfa39a472992d123ba38e432186451cbe15ec33d85b903a11cbe00c86e9077a0f0c518878d036608641578a1701ba098409d8367140a0ebc397815107b91ba600c80d181a22d34351c13b23a119662ff80188c8f15ec5a04609815e2c8a2f4c65b0bd1181e198833f01b5169e41386471b4d14466de8df3081e35a227cc0c522fd121e243873a89db08c473f446584aa0bea199c1850665118e0f781df231600144b244138cc2036a208c63d0fe6168c2bf8c5a87af19643dc42698c7a1fcc2d185a90afe15f4303423da06a1ee203ac1eb00e9022e38e89c480eb01d48c18601003101d603a808b03da06ac11e8e6f1cfa1ac43898e74847b022c03a81ed035606e436183d6837309a400c41898c8a23da08ad1cd0031022e03a808b1be239f400c83c3239a33da045c1a1003201d40f6863d026a3ea48e7808b0822028c3ef81b903d20624134823d08c617644328e9f0afa11dc209811521a22c9c17d842f0b920d5a231c95d0d8639a472f8e5319f219142008510847b18f405181b903123ea411e87e3046a104a134d1cd1699022e00c807503da18f409a8fa9239e1dbc04582690bb2219474f87570ebe15fc2be845f201e11f40c3823d009619dc2328e391cd2397c72984631cf511961e1877884d300640f691cf12ba09a43b384ed1c7239a472f8e530a82191471084651272133c0ba84011cf61a8c67c44ed8d8609a2045c63d031a022c69f84f9015d09a673883c3078e33c476e8c2280eb00645c58074842b334c23e4075803201d45348ac1041613b203ac1ed12ba01d4321826922461fac5a6817d142e0f0c73e8bb9042a16f471c421583da01d41348a0b169a05f450b801904320abc1e182150eb6182439d42159cfa00648e78135055e18f443285a70dd2117c3898039192a126c1948215163d1ba6051915317d60b6419a4487890e350c1dc8cd0827f04fc209426980ea006431e814104320abc30a85a30b4e1ba462c893104be1c74268407583da006431e876f00ea448c3f582690f1a04d45a68d290d8608641578bb901ba09842d3871308be))) (q (ReplayFast.packedGroup 6 0x7cc3a444918d92022c35e8eef0286365c0c08253194e139407187650356374c1b280bd108e1d6a129c14309ca039c11b8341137d038e07186bd0d92060404581431b2e02b43a440e384a6136c35e86c901161d947568bd9194e3a2c2f584691dde1e842058e8b09223ef426685cb0ad6038c76042538116136c35e86c91d5a2f646538eef1d16178c205825289b71be435e86c90116050c0d984e51b2e0ef433592630696078c19084f70e6108ae11582f883031cec04585450e76022c0a181810d62136a3adc6c901161d261de866a8e77022c35e86c90286365c1dc8d268e5f03b417d472b82ea069a38bc1090fe5022e04580188dab1bf403746cf8ca2044c3dc408b8d921c2436781431b361b5438486cf0d92050c04580ad166d1c563678143166d03663b780d88b5f2fe42d7900709764042377c5f70af218ec02e870509451ba6247812f07151b1e1dc8bfe8c1b103436542538f4230520bec40904a5022e0a180190d921b3c3848d9b0daa006436786c902861c24758817d1d8a1e5410c849b0dd21b1c36786c90f120c4c6eb8ca90d9e1b243c481b30c1a022c772460d87fa15ac3d087650c191b1e6cd8a5f0d8d1ba636485e58bca17ac74c46e38c5a1b5a36ec2a903ea1c74283417d80321b3c364814303661c246cd878f077a05f471146d5877a388a2f7c1430bdd1b460fa841e8d7f125c24746a78286006436a86c918060ee45f9466d8882078c13146598e2212960a884a482ff05fc1d2464d867e17b603982a48b5b10d493e45a981de1e6a2c2c71909bd158e0ac8a0e82b716140ad4551966623ea091c65b024514d60b6868087af03ec2b1415b8f26056a1e9cd6f23c908ae8ea82fa82f715642a880da818f031c06b81fc82a31e3421a83d6828714d40a881430366006436486bd02f60f4c5ec417b80321b240a186bd0a6a16a42d681b302f63ab408d822a82f7050c2d680190d9219ac20281510e061af477787a10bda3b042f285350f1a1c3c25085a90ad60f0c693836704e605ec6538dd3016e0aac7de8469095212ec7458555223117b629a8151036634bc35f4535828614d400c85e38d922b3a29ac5350b5a050c00c86c90d7a178c516822a8bc7050c00c86c902a21c0c35e8eef0f4216b470f85ed0a6a16a43ca8ead0bc61814760856b0c9a11e47458469246a3f247de8ed30f6a0fe46e9464d8df241dc11545e39d5a1c0c77780190bc63a2c91a8ed310d6196c2c088190fb914d624381430cb214d424381430c9a2f6229ac4870cda14d400c45cba4c23bba29ac1510e061e342d481430eca1af42f68eef0786349c139817b1ba610143d091f90522172c745853506464092336c5ad090e050c335c64d1c3d1966770864d8d7a0062323c40917f5183685284bb1f79178e37c8711036634bc387864f1fee036a2efc62d0f5d172e1fc87a523ba172c70545179252145c1ff840b18dd0ac63d282b08b5b05440d986dc8a5721c429581088b53050c272c4e510f613942f18c228b4f14647dd8870821315ec3178b23021218a22ccc12d0ec1160e3b7857b0ec115d6288802882ab05541d4457385720be22b4c7a90e610c96288832482871c240a8412f828604ba2a4c63b0a92168c2d084750e09152631d857d025a1c1423b85a88a77392c2ef8e3e8a2f10144944511a25a168a284ccef0d92347a09fc135027d0d862bd836089df076c06d4199821206620a8c151090f1b2400c446583ee0c2222cc6530ec504be0978028888f1e4413083730ee20934306437386e63952212c71f0e3a036a1b0c76f06c220c2208cb511a1d0fa63208774879310142048cdc85c3161c28442b18f423752134c40d100905460a886cf003105463ca81b304320abc3c8826104d2388c1e18d2b0ee20d9c126851b075e05443208d1b0056386a134c1b313d1094e2b5811f143a1652126c23b0a9108ae70f83c31a4d043608681290c3108062c1861883030fa46b241278a82280a08dc5ff0c99045637c9076820b09a4051841081a318dc45040a58e2a1c5c06d4099a3163bd203ac36500730aac08a4019803247cc03a80190ede03fc05280390842034404c86d10e0630cc1158cf9020a35a493183b718510416210878d020a290a068c07501fe294c01cc0a5024e2f2c0688c951b7a39c403a8019169638e41158cf9007216641af808d07fa1a1c15582e1023620d41f188a302ea05e43718e5f099a0932093c0a501a232546de8e7101fe01d400c876f0c7a01b45a5881f1c7239ec0568cf90072049c22c8d68824f0aac08d87091cee18f41fe895d06ca0f8c0ba877d024e397c2bd8d3f0c5227bc5cb412785561a1c1fe87670496133c46992d91ec9046e343885b10ba22fc41b88cd0d3e2bac27786e281a302940688e691b7a39c43b38ac101fe01d400c876f12ba1f5437d834514aa397c5e587030236394c3c580f10af20314076846482370ffc6d640d1814a36f47388ac101fe01d400c876f0c6a06048428d69192a0d940f68bcb01a20ff42f98e530c6a1dbc30b881f1c7239ec155811507c6397c42e8651119a094a082c1051201029607f80a5023601d204ccb4b0ede18d404c881f18660fb40f9882d032a1f3c5c040a584021d9407f80750032257409383c90f1a1c0c212851709e2116415880a511ea238c47d923b106e211422384870a22) (q (ReplayFast.packedGroup 6 0x12640e680ad061e01344768fe3070e013416384970ee2085c1218213003202c4132430f84be125c47542c78ee20a9402683870466080435482a2839b0a24056810d108e0d3c163838f0716237c92b804f0a1e206400c81cd04c90b1e08680ad0512211c1a782c710320c3c92b804d065d0d3e0078081010e0cbe476850e861f206412f83890eb20dac027813709d6124c2b2850f01de1dda163c289015a043412f87710f1e126424b8565061e23ac92b804d070e0cbc11a88b1038e0b1a187c28904be1e3c056877100320c3c1c4888d046608ec4828264861f097c14484970d92123a144c25f051211043db85ce851302b4144830f04be0d3c078430f815a0a243be82ae85131dc40078021017e03343f78003061e0a2423f88548efb1df412f44f18fde000c37e8e96821b29b408691c904bd04361a2855d04be04342788d11066e0d2447f88d9015a2404119823b1206241445d8018920b1dc4058845709d5240e12f848f0926078c06d443f887e175a480c38905420dac13648ff89e2344412f88d9092e23fc119823b09d523fe688838f11d70e2409b848e91b30d142ae80ad0b8f11e442a41cd8fc2097c2e385c1039a222a086c345015a13c408688d904a309441c748d98aba11e4467c0190da305b4132410d89e2344405683450aba097c086838f071608ec23c8019091e125c2d7410d9a22097c3b882a5009a0e1c119810c89e30d1410c443f82c61732128c23304a10d1612f86d1068a233c3c9843f09e1233e36888cb869e0d1412f887f01e1173e2e7838b0ebe1d6492845cf82be05b42e7404f809e2442368ca6d0da207d412f830f01e11b46220825f0fde1b443f0816d02be14c429985ce91774204833826584ca132c25f84c5201515be691856f211522e6293844891631a3c100cd7f040200a2166c68f0599140e37c86d70a061cc2453c5231fc5099613284bb0986406a450ce7d1c721504734489d8db2110244ccbe70d9a32aa443cb4b08f9097e056825e8dd3013c043844d0dd121fe3f7800290f734c42d2481b852e24c23cec14f003119b68a28e951d762ce477644958e021392197c0f906a5099689e84c92019097e12f82651086206c0b5807323a2078c68883a484cb097c43d890f03ea0e241b5832f026e10643fc830f09d61d643ce84e504ca1254184866c90f7097c197887b069608cc3848a6d04a10cbe1c587590f3a078c0fc8605065d21ee12f816d230621be38484e4865f47444374067865e49c403348799dfe39ec35c8efa90eb206c421486fa0a605ca3bac7710fde0da43ba48558b5e006212fc25f071e05ac12f8419130600641c7813707120dac0f181f503f205b410c82a50542344419b928d09d621bc136425f83f221544c18237047607d400c825f02d645f414a87e107164744001848f055e24c424a83090881097e0fa81e30c0a08ec0d982af0dc221d4151825f01b61254417908090eb0cdc06d886f892a099c840485593060862423c5230ac9210e0b5838e907f1da465b425185460944220404f809e01441c747658b3e11d43b2483b8556327a41acbdf1bb236744b68ed8905f149c7f1482b8a7a3a52270c53f08d233020a3c1510c5a207c32881470a5a13840208827804a064a40fc42d1a09205e0a888058e3a1f7e38f874583ee036a26dc57b0fbe11343144347868e029c54d44598bf2116213fc5810f1609fa1d3c7450b2d0b76318812283af17dc2bc89bc835b1c3c38884d08193075c06481ac83af1e2c32982dd10b106b63c5870f0e1205dc2fc83a715aa210c0eb81ad09b517960bc80ce8a77179429d47ff826a23e43ff8704900702fc06583548fff0dd415c87e787ea20a43e74573804e0d042e486fb0ae51d963b2838a8fbf15ec69088708fb70bf445382fe868f1bec062834716920be23cdd0ff1032048a332c5431d0d104e331841286230c4413646158c2a19923bcc76d0f351d963af87788e170da438546b58ed6430a22cc78b08b1139627286b48d9f1d64367461584161852392c6310e490f9e3b28d9286330f9c18c47d38afa25c23e8c7a514511f063d087d2849f093c12247bf8f4624b23dac0d5158d13ce23484f28f37407c557474b8f42200a143c3f9050d172e3b3874a8b2740dc2c943398dee0ce20dbc0fb036d162e2e5858a8a5340dc29441d78bf205dc329884303ae286a295c6fd0136482a084c10909c2035c415852a8f330cc414e46cf8ebe1b3c5a045a781ae169a04fc09f00a5198633081a08f2f1d7c4b887788f0b082c00d847501651df638e81a0825f04bc1ee838e8ef30dac09785b5091d1d6e3288c4a8dc3123c370473b877e1cea3a4cc8118ad087e12d821e8e7745ec66346e189d6008c37041a18f160682385c70b0fc11b2611d8c04843f0ae410f469b8f121a6a224c44902ed109e21383f48d7b075c3dc466b831e17ac313875f1a9517ae0c7862884cb1d4c132406980d20a8a2f1c65f03a10f3e2b683ce8b97172c1dc90ba8b9735441e18cc289ef0d2c15282a3218a0c7422041138226074c415838a803713dc11d8233003515163218c9c89ef0e241c7813d091d136e0ed81d70b9d006e247801b071512461e18d48872b0da43fc839507dd094e3a2869e8303110436c873081c71e843d3408b8f2a022c15780190d92022c35e818104a6050c6cb80e30922) (ReplayFast.packedGroup 6 0x6423c8281209e11541c883670f1a02dc1e5824b222a214c01b820305a608b222ac28107ce0b143758801028f1acc75b40b5855e00b4386813b029a000c05a83670c16051c3e784a4816b006408c84550ca218b429a8553016a010222ac2810a2e1ce403a84551746165c447923b0a071acc281470d9306251229bcec71d66222477345039bb62f8476d8ce31b4113c66ec840f1b3900b68e8802c84970f9c37580190e7e262c0e38281057e092a1c6c5171d1e3bdc6ec8bdf1db211740bc84cf0a6d00b64c1802c858b389477b8dd91b3a244c655402d8fce00b401c83e7029a1bac12480030a2e006423c8281071a262c302838f04420b1488a84d7092611762818ef6871b00b4367838a865f1e7c92e8ecb065e360a125cef71bb232ac7638ef30556122488740398af618bc2788518805b053412480030a2e1f9c3868983005a01d439c84550f9e11e400c803904420a2446088c72476228c44b84eb04964974765832f994242346e340759d1e3bdc6ec8bdf1b3a3b6465580751d8d00e6124838d0ebe1d741b5836d0e1e0c7c27184a108ba00a4038805300c20a6a016c14d0fce09244c187cf00061ce4016851702360cbc00c8767007208841f2846b1d123a0c74286451c310f963be86b31182376c77d8edb1d220f946564039829a09240018517071a0d6c3598ddb1df62f847648edb1d2200e4656470d8fce000c124814d0fb2260c016851707ce1ce4378870d11ea48ec45184eb049620ec3578ddb0bca3b6a41dcef71bb242346554835829a143a3f6cb6716b21abc5bb47e793061fb43f3814d0e06143a417cec91d6e176c774450f88f200644c586050aba143a3f6c8b312891f9e38187d9a3e60aba197ce8f1bb22f7c6ce8ed91956023419747cf96e224fc53189b315ba28ec59542558d8632d447a41d38f16196c2c0827f10b21ee42eb81d304a9172e3598ee8849735046ce8c6d1b1a092c6d14455839a35f47518e9d1d6e3acc6e1879f08aa0d9443085ca8f3f35f475c8c9f211a370a3bec69f163e1a1477d404396ca010a39cc243190a2eec6ab8df91c1a36ac70980751c511c365f086af17bd1bc677f8e951b4a3b346588be51dbe01d46ef46eb8f4a1e846ee439d9c560e7471246d1996e384a361c40507f22eba086cfa9021902966e580a48d7b137435e40478672011c33b45858dee09dc37880150b091af632f87b9022618aa35bc70101151ac6007866c869b0d3457446a982a20e9222bc457087d15be2b780188cdb008423f8ea0829b0534381808a853f0a7c06d460b8f1a10cc436414d828605322f4c6390ca2250c0c5801b004e00544ab414d81161c4c001814d0bd20ef42fdcd9b0d6e365a2f4c14d0d861ac41de8d9e84ff196c3c5827f0d7a21620a6c14d0d861adc70f4217827617dc1c78233042d04be2bd87890d1e160c1b5836d025d173e31785e8849f1944316824f12ad120e37a915880df1bd4037434f89061c5a121c243069e321210ec7e7043a169e5ed858f0f9d0d3e121834e8b1f03541608828843f1a4c10f45659d72327c6e18d7d211a38122adc5232061152e2d187390eae2cea146c28d0219143e3368281227913c60578b3c8807100c27845039bb20aac6554227844e17ea057c99b1932169c05744eb89d6370227fc02b233a4a82054c0a918b504361b68c5b021a483c054c0a901861e7a201c3fd080636aa278cc7507f23212275cdf91ae2326c8468e9284db09b414e44d79d7220ec6e1449391c620047de88c50b1d0d5618a835487671c342ad8b7c870f1774759434f880a2e1a1a2ca990c1644f42579136865f05e44dd42858d8a3b3213bc27705f10a0614082851d650afe47d9173057d0c4658f849a819f033c187cea302f22f3a163c2a506220a8215fceb91d2638ec765428985021acc58f8efa850b11a42368e8e850311ac2368e8084bf36cc59142558b82230a128d1451141085e1c5875d0eb21d7c3b885a310f61eb43748a4e825f0c2c10b812e849f18b45b442438816100c5dd42358dfe142a086c369091e0afc0864217804a18bc26e8b2284270354061835483f72e8c52641f1906a3aca0edc7710cb616245bd84dd0dd6123c8d341cd8f461e946e6410d8eba013c24740b195c62bfc5a285db1629029675d8da517ca3b7c5738dde812b1d643af81db03f5013e26b848a80870bdc17f86f704a9000e001804302d64742021c3450006010c52f88748087000c0278295008621fc12f91c9012a0e2c24781f1055d02560b58002809f210c001404d8fda4202001c1eb03f2000a024ccab0d8a32c2001c25f239201340de80030832013411a810d0dfa09cc12f879306ce152c3b880ad038e012402787d8809302040248e96809f0d9c3b883b3049d01364c880028093021c05f80cd050a143a001c049009a04341448503009e206404a800301e2097a04ac55901da143a027c7090091000e3f78c21000501364658049851202b4086825f039a084c0528819114e01341c7838b0eb2013c2878049091e124c128809501361dda026c0b1009a23b446740b18426097c1c4836b009e04dc275801909263f8c36840a5821a0734109828904be125c058838f0fc20e2c3af836d009e123c0248019105e125c24c850f04ca17040f184ff03ea02941404213810a02043f7800301d613c2058c25f0512))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c03ac14d039a00b4001870900ea02a44788713189a100c1f3822111f61e9c16288bf10c202fc2b240a980ea000c020814d0152092408c8234817f006423683108153053403a8041000602dc12a810d03b501d609d824900ea1e1443486150c7a1b241b680a9215901d60018041082a04ec05b8019029a09240018403005a1c2443187970de21b1403a40b78e2600b2020c02d008202dc4a18816816f00b405f8709016d02fe016804104c20d9c92c87910756000c38e860b029a2a5406740b7808209cc016879106ce098492c83ab00061c4c05b871d0c16479c0cd814d019e02fc49f89b314c62dc45958b77007605e415583292169033e0fb8256808307b4020802d01a205340018789019e1d6c384840307ce1c4c37587a710c207c416280e78d8a0062067c1b30235010602088f10082415400182490232053436780e7019e04363618bbb07fe36aa067c3e7039a1e9c430810d019e370a086c3e711ce225c04a810c81cf044c020c003005a1c243b887130082050407340418e3a1e2402040e7829a000c01687130dd6100c39c87cf02360f9c3d388e710c2225c275832f00310106328862d00822e0c44540c98bfa477a016c98301ce0da482a802d01ce1dc406486f90f5e18c432583690fde04543f085a7004e1c2a08ac7030193039c1b49055005a071c06480e706d21dc410e81ab0716418c09e8114843b1dc44bf41c781ce3b74064878b01ce0da43f7802d0ee21c2c1c58063252a2cfc16e821c8193039c1b4886901ce0da482a80c901ce0da40a6800304860adc0e3839d07160e2408c91ad02ea097c3d0887884bf0f9c4738897056608da0e3c0c901ce0da43f7802d0c6e1c2c1c580270b4e194417040c981921dc44bf802c8193039c76e802d0ee20b3c01680e706d20e2c08c814d0006090c3b88483038e097c3d1898b0191097e76d8edf0d5e3b620e3c771145e00b208ac78b1172112400c81c70a6205ac2d740e7805a039c08a82ae845b377c6588dcb017a3bfa0fdc1fb0459039e157825f20aa039c1b58b9c84bf00b415786f9029a1dc412f83670c160afc08c82d31a5e472c14683e70a3610641498731051205ea169c2af04be1e3415f802d051a0d9c3058771025204dc20c823309fe185c16381c7003218141a281b302f50b1e3c685ac857f474412fc2af0ee2000c01686f923961c0c15b814d07ce0b1428b80190d66097c713425587ce1bac6e18d7d1c0a135c12a423587ce08d20edc14d1746000c0ed81cd13164b4c00c42b7855e0a365a5802c84bf07343b387a710c2140a099ce251bb22f7c76c813306a219ba11ac2350d86097c6d54235839a23ec11a88e683b73b6476381db0c8a3b9a144c93f14c632dc595425f8da22eea067cd7d019e3812127cb1515fe02c4060424b8d66006211dc46d003108d644988ad041608d411bcbcf17aa22245eb4235845a32dc75e88891da108b674e8ea311363aaa105cdc31b8e22246e841f197ca377c6e58da513323b7a0edce2509e207c2099cdd91b3a179476c410d9746165a059c56d00bd00b60169293016503260fd8eb71d661abc75d40b3805a23c44c1802d23ce000c0a680c9046e0884059801907ce0b143758403045902ce08682370442076c0a680c90dd6000c20180b307ce262c04a82bf058902ce11b802d10d20db409980c9047608cc059820b0c7a3dd437480a90bc607a41d28234846f313401641db83da00b20a0c6ff1561032638180c9239200b438d814d0fda1c64268410d805a050431e84a281931c0c08680c9029a260c287410d805a18e43b885e915621bdc099838b071e08ec08640c9805a0c9c0a080b3041618f4119823707161ba46a2828d03a2197438d80c883a714fc33240c9805a082c268402d805a1fe411d87ef0466074c2c487e106d21dc406491a70f16196c0ed84570d31076e3c5823b04660da43f787710c1e06440ed40c9930603240e9802d06d241543fc82330442053400187710486093c5d291ad0b1e277c497819104be092c30283e708f202544c58fcb21fa428415f839f1b39092e3f083690c5a194429a824b085e11ca12fc6ff0c3a143a127c703005a074c3fc823b04661fbc12780c91069092e388839483a7260c01687f904660da482a87e1128a169a064d1cd005902d677b8ef308ba40fa04ac2810aad010e3b39254805b000c01680c904e641541b58043012a074c4d180e7055d025632d875f0f161c643dc88590d7a127404a4043819241541b58043016a268c0734113846e27da021c0c920aa1d7411b82730dee161452d87e5056e032482a836b0ebe092411b8273005a1e2c3b88043058e0cfc0b0816f0826286a064c02d0f16000c05a870f0e06032432d85810f72044c5bd8453188e116c2eb8a5713c908b68cd8288819308b406480b5029a1c0c4c1800300320e343598efb1d6e3b6c74892351dd1032605a8983029a00b438187cf0e22129400180c8845b04ec8e880b5029a1c0c4c1801900060e343f8822d0d66389a116c7670dd60f942358c9b1b8235c474982ab04a9074e3c5865b03a627944c740b5816a00b2101c77107160e3c3ae836d04be13741ee40b5a3920aba01bc5310ac500b64c1870d005a04dc01b823720aa0dac1a382ae806f00b409d870d026e0464001851723ae02d40a6800304de1dc41bd898b0c0a) (q (ReplayFast.packedGroup 6 0x197429681d0802f07ac09a91cf0036050c70a91eb0f1a06b409f80190d66027c1b0834906a203743d18ec90c8a005a04fc1350fa6385404f835b08760abc16386f902fd06b600d8e1523d6473c0d6832f061a0d1e3b3801901ba083e359820e835b06b400d8e1523d6473c3b380190d660d1c107c20f06cd0d1e09a863d04c200ec2a5420f9db63a44764853d0f7d00ee1308709007506b670a81350fe606b4157826100770a74150834700e600ea09fce15239e04fc1b34017844204d43e98e15239e1d9c471906911ea231445b91bd136a017c266820f172e3a7c06e85d9055e1be400b420f8442006c22f8a71146e386c107848b0ef90d9e2e58e6886b7473c09f43519c2a473c72f86b3027e3b6a186c13504fe0c321a3c34705410d263b785b50235027e09a807108ee027a1a3c16907510ce638784d086671c0c34c432f826a09fc28c432784c2496212bc37104ad0c5e2ff854904b20dc43c6815f075d0bd614e82a102c201cc01d83a8827f04d43e9879104c2037470d83730d2604fa16ec08501020bea113c25d06620a8a029c23900a500860f48021002237fc54140218dfa473c010841305ba0c5c1138b9e85c309743cc42dd91da11fc22787dc82ab1e340aa42d98ede1952169c6f700d90b3e2858a3480a701c402942c5803e003c12241598f2617e40ac91570ca617420e3c3410dfa06b44b58d2f0e060e9451a809b09da14aa0a0c26102b249641b887530eaa1e4c1b98c5322ae032c21981410a56071c24c80da828308e43db814082ab10dc2e2837e826309840f480cd81961092050c26101962012029c0a1027211dc02940cb886a0552010c63f0042032c0668ea1026211fa15fc78b0e321dda15dc57b0575077e0ef81ef016d0aee32e8ed484fb0adc13e41fb83f60e8a15bc027213d0ace3d28b06851b0cf46b98272841715b410542898ece08a48b0404f857a19dc050809b009e020419d8829016d0a1e37e863705ea1ebc3a9874f050d080e26c820308550a1e15e84671aaa27b420f420186d20af4345820110520a16012819484ff403c51b42738e32068212fc3c908022e4212bc2591155090e12184870f2a095c00d84191831095e12184870bdd09560fb8151016d093e2378596849b09341dc8490849b335c1de8cba8487033c05284870036090c56883b90499090e0fc8242849b050c2fd42438696022c12186f3190509262b8820a848701cc1a482a481ef03dc2b0421f8462087a11fc01f0ae508de31784da82b700940ad42358ede408a027c695009d01762be805c846722cc01c422d8a66118a05cc7a30171087620282b28237046c41842178f46227a105c3ff0fa1080e3db823e819f022c38180ce826f0af41ea8a86808f0af419c8137008e004400a851904021d744d3868a840311146aa84de83e31dbc0f841fb857a10ac1f9852d066507c637b885083b711ac00c41c78fba104c0cdc43304ba314a098c00f09a1027604e813082e715e42fb8732829b15ac35a40378892194c01b41098e2e1fcc3fd844d0211050610080290ebe125c2eb413d82b205cc8b480451a0504ee32d923e82031cec60383b917ed037e08080de826f0ce40258676826705cc0e5815c816b034405a412f857610f2094c6310a8d046e00d87711f1504562fb87d6822720b408785d0821b0b6429040d7808e1f8a068ce8f1db2133c77b40cf8e2630f205fcdf91c52133c70940b78e361b9a054c6411c110296389808a80831acc6f9403980721c2402040759942423470640418036086201cc01b09c900b606a80d70e41006e016878900360da43f78edd0e1621a436487e1004e1a4438987750b4d006e01691c3005a006c5788038803700b401c878f0ee201d42c08a9f0cb6006c09b8129087e1afc30c401b800600b401c80750cb61c2454f8581029a09243a3840307ce02945c78c4d00361c4c26a82210dd623ec1628095008102960a6802d007201d4124874707ce000c2018a9f0b021e3c13f85d9071e080c162801904421bac12a846d092501d601c802d029a000c03a8869239e23c41ad80b707ce1c2416280e7045901d603a813b023205340528aff0ed20a22052c14d000600b401c870900ea04ec09b8119021a1e3c054875f091e125c21f8643014a039c09940a9805a04dc01c87710e861b8203ac003029a04340e6802d04921c2403a83e70f4e21840f880b701ce02fa03ac14d0492000c01680390e12043410b85790bee02fc2d2838f0ece117c11088fb008322fc1884039805a470c01c83670082053403a80a9005a09843c48373049a000c13984030ee2474408c841904661c4c375824f07d102a6016857b0616111a01cc0cf008201d43198915003600b43848039029a161c28784d501522e3a067c039005a01d4020814d00060434067905504920dac1b681190e121b2438986eb049e034401440cf805a1c2406740d18e4a143a067c14d007202dc3758003021a0f9c162825507ce23ec449801908da46c4142403980ea00b4317857b061604ec28c80390f0a0c9c8078d450be2188c054c65d0e3e134201cc075027614643f9830b01521d9401c40bf9df232ac22e8e251bb236741948286815301d4097802c80eb05340e68041000601d413991e7080602a41f380bf11f623d408c8893237a08dc105898b03f502fe8e880748153) (ReplayFast.packedGroup 6 0x3bcc759840709121dec7ea8703026a3bda118c2310cb61182118c76b130600346558ec7080e17844bb8ef70f4208c2107c20f1306003477c40b5930600346968983001a310410789830ed600346558ed91df2101c11b85e107663b1c12b811d0dde1c2438180b4846f003438882371d6608e419c8bde847315b43d18646846f003465587a3080e1dac118c00d169647e4747420f8da6083a0b0c1610e51083e0a1820f13060034773420f8286083c4c1800d1881087e3938dfc84372f7c8e78eb2841f050c4f48543130600343f58e251956083c8ff8dd90f4a3f62107c723055d077622585d2826b1a2409a41cd82f61ef20e3c4ad0a2506c64378218801b00344c1886f1306003410c41ad864629da0c9ceb7023e2f820bfc1750b2105be8788cde82d3327c08f8b86817b0aac1af84070ece02f44f5828882c71db432a41618af21924383415b87f20fec672414782f2289209ed07f08fa1692096ca9508022802006c1b3001903362ee812c801b003432c800d0f0e0334157403784aa00da066c817001b27a400640cb9a6e333c2048bae80a7014c62e83fd199d014e20383fb18e901062b58646801b050c00d80cb205e0034384805319ea1004020400d819640bc0a1813d001a1c2400c811d00361acc2368ee91a66376c2f387a5019904fe38481c6801b04f4065902f001a050c72387110e1e34bc32780db00e633640a3413d827a08ec09f413d801a032c817898b0036050c09e870900321acc0a18d330e063bec3d080cc827b40bc09e413f801a032c8178143027b391c3848146826b15ac1be80c0819740bc065800d028604d411d923082131724084413595ae3aea096c56b0ef628aa08dc7f5098e1452084c29d054201c43208e090d5a099c2258a2281bb1a545ca40cba05e006c0a180cb01ba005a082cd250802387206ec01b161e100450840cb819600340a192311772006c0a1876701ba238c47d88c5112603dc85e8a1081ef179c00c40dd8d8a2572065c2af02863bb473e800d1d76179c00d8d39019603363b388010702124a065c7a523fe377a029ce27080234ca00bce2b080234e2006c01703f2005c32c80170c6a1e342ff87630cae0544006825d0e89003600b86350bfe1e343b18657001a00ec0b581510c0e0a8a01dc1510c6a1e342ff87630cae3cdc3af857f0afa182c2e4864d01b5003600b803b062e005c01d81390bfe18d400d878d02a217cc3b1865700920064483800d00a6096412e82470bda036a029c01b05ea0a8c13f80f70689003600c890700a60bd400682972101014e00d827f053215ba024c6350f1a17fc3b1865702a21f7a01dc5ff0c6a3cdc3ab875f02a21d8c30586570e89005e4f480171696032a00bc053009200ec00b80cb0df60d0438182cf019a095c39489a3036203aa066c03b002e032c0298143003240bc00d8a670ece1f5410740cb80a61f62057c2511dda20ac73e40a9843609da029c049015200ec082826100a6017470b833f019902a638480af002e050c01d8049027204ac32080a90036299c08282610ece1c4c37588e3118a0064065811b08d60c4411082a100e60332065c12b0196064c084887102c61edc1d440a98f221dbc1b7821f0b3101260248b4b0076012406e8135002e1bec167801b028647cc53380190ece1c0c0548519041d046e7418e89179a37047428645049102a653380190ece3514107862f0af61c3c3044049a3e600ec024863b0fa6128c157805380a61e341308373015101268f982af023647cc0a180170036299c00c878d0ece09848ff80cb06e61bac0c988e3027a23140248115027e11ac1888221054201cc212411ba3e623a206ec3410df61e441308373053a33642e480730fa6320a024c0af002e098401d876f08be403c1888221054201c40a4847d025a476c2258a271036268c17b403b80922d2c8f9804902c20abc0ad80dd02721e343b7811b007626f20adc1390ede11d42cd843b02b505868f982af009218ec25187d30f1a09841b981610c82386a0b0c04901ba16d20adc471064d02be30088248093005c0a191f30036012409c80af055e1c440ad825708c2198c3878413048e193c2f6415b803616ec8f98019015e1d9c107801b23e6006405782af00921e343b7862f06c21c3c250815b069e05bc2cf82a5079a16ba0adc78d0e1e0dbc2168a7d075a193c0b082a4815f0124082870904c204e48f9878d003616ec3b780af068e046c17a410584ae1f2c24b8704815f04ac0824049803247cc00d85bb0ece012415780af026a083a057c78d0ede146480780af06de11441998582815f14646a2857b0c5e1c0c0578b2280931c248f991ff04c21e341b980cb032604f40e68019003616ec3b388e311f623d441b8845247601243628c3f0e262f9469c819f093504fe7418e951d123a1412887be827b14643898236826b095c2bc85f7022a056c09e41058c5e1e443b7857b0a161bfc347876106de1b945914017802e0b6400b81e9020a08c411c812d1042295415780cd84c20332082c017026a473c3b7878d14aa00642ae8131020a0dbc216873f075a04fc74f81690b5d04fe228847d00e2059c8404105802e295409882e1027e157400c81350c7a1dbc08281ad02fe05c415241ad8f1a473c3b78b970ebe1cfc0b885ae82ff35144778c5a827f07a40ee80db013f))) (q (ReplayFast.packedGroup 6 0x1431886f915d203bc39840058df218c410181cd0cd61ebc003823705fe0be404d8004846f073437c86310f5e2b3443e866b040608dc15a82eb047108de003875310fa1be417d83ef013609ea0e6c2030df218c431084d3039a1ebc3a980071a960fc41fa82d50136156413041cd840613542698621010e18c437c802300220ddc2c98d4b07ea0b5415682b501360bfc0e68011046d080e10186310c461d442a3420384062b3417942618df20bec17f87bd057217c212fc00b00723322080c00b02010976005898084ab34d412a41fb95a207ea11bc887200106260058d7504c2340413b81891d5208dc3578ea4831309746fd825f003634040058d7504ee470c0c4427787723aaa12fc25f001635d212fcc2f04be098612e80031bf5097e1db8d0084bb002c6ba83b50776340400d8c2e84b70c4c0ae411d9a4a047461d42599a720fec6ef42578cf231f212ac5d50b99094629980da849b0b5c06f4249858a09f211cc17b212908de8e18ea683bf1bf480b81de8327265c69c40bd817a002c2c586c100363112071c42b07aa148205ec0e31dfa06f405e40e39de61b1473b40bd81c60abc05e8b4b1d2102f611b8ef3032607e47748d8b0179064e15787a10e063bea05ec76b049232b405e8a0317c1038e11b8eb7017a2f840fc800b1b420d740718ec9105e05f41bd8a391de5038e77980bd0326002c6d0835d06f63adc3b48be1195a102c51c8239070a3a4442580e31df61e9c3d189631db5038e6568769017a2f8420580e2849311ac73b423989d23adc0c990e1070a4714424869f112e0e9a05ec1f3017a2d9c0ef40bd995a3bec0d58ddb046e1e8405e8ef2846f000c69942318ed60aca026c04d04c9089e0059110844b2e9c08f8d7c84470f1465d421f876e0efc68b421b986e0ee45f8420f8016093468b88771b0507fe29284ee83f7140469641c985da009c0e441ef83720a7a0e9c1ef01b5066e621819b044627c462e419b9882088c655416f82de43c45cc4189a30605c427b416382c60586005816082c70f1400586c682c335a461483b719f10576005891e82b7002c0ae41598016162a0aac42103f604da0a8c1510e0636920a8cd9d0d8a35a20a1c68b0eba11120a0c75307e904fe29c8f2c826b1fd487989db0a1904c611482251992006c60441098af22d1402e9073137a3b9c08c845f0212006c692813102822f5c09a85c9001632946ca835d072e2ee409f8366828315e443241358c76042400d8d2520e60464773876f081204d4464884b0282461465241418452002c1c2835d1b2904d62bc8109003634944de845f1dce04d4652822917720d9c58f813f8e023baa09ac63b0af21444084813100ba2d140148ee717720d9c1a0825b053904c60959072821318ec0848c3a823b0edc6ca410994de34941db800b1b2903268e7907303fd02a607c835680931dac670400b8366002c01dc983007100862a18fee801b1cbc115400b804200340058983001a00844f48bdc806f08440544021804219640a18037033a0084817803b0092003477387eb1a5a07ac712821b080204fc5408e711d1e14f40648ef70f4248d427991e31db213342a240c98e06008201bd02f001a3b9c5ef89e91a5a1fac533803b1ce200dc7478109026a0ecc04a80c8821340bc0068e711d1e14f408440378042012409f803a804300ec01b8143004103265a98c5e804300ec4f48021019200345848ee71d1e15042ae800d1ce234b471284011d1e1fac0848135012a11e47e38c14821305842308ed90c861e8c47b402180760124084811d033605044b58020821300344f480c90076095c37781351a5a1fac5848bdf023e3b9c73883b30a8619cc45b88910b2a1d040ac40ff8792097c5db40c9a39200ee0a1803b0cb240bc0068d2d1d8e3b9c3f589e91c4a10040648e8f02123bdc3d088e7117a03fc2f08c5e82131c0c01d40c9801a00ec8178ec700921bec77389e91a5a0d040aa8bdf169604d49158f3a81470a9c83540a182b6445c667403b8142028c3c381f90076032207acef701a22482064c00d01ea04d42b58b4d0212050c0648e8f1a5a389420092768077028c02486350bfe1e3401d876302d6054432b82270e89028e4c180a3014204c209ac21f1d6504c60a1850e8147028c70a8131055d03a63d18188814700340508e150fd627a45a68b0901ea03a40e985e102690286051878701420aba084c53b070d028e024820f0dfa18fc051811b02c60abc3c882610d5a0dcc348810882c7083c0b18048841f00344f489830fd62d3407480f50bc22c242a18135826a47fc38982b1028605665ef82911c4904d64c182ae81eb104476340e98f763b9a024c143009102d607a8954809302d402489e9001a1e1c5ee4049816a01240fb86a9006f056401b40c98f461e941074049816a07b402486590169012600681350e9202d402480c91a5a3b1c5ef8e711d6615ac08f85dd018203a43d1820f9bb2207c76c40c98f0e02d2024c0b5009202d406482ae826b07e405ac0b50031002e4f4800a816b050c05a400b80160f1c1e28cdc816b260c0068ee7026a02d20b0c76f0c5e058209ac983001a34b41e089e91c4902d64c1800d1a5a02d4107870f026a160432d8d2f0e121f749088819093a21ac4138b7a826b083c118870f0e1212844c1860513161dac0068cab1d8e) (q (ReplayFast.packedGroup 6 0x24f2023c027006a00dc594807b00fe01e405689ff000201b449e8409034a16e44058571237a48ec589861104e21e2c3218ef514c100de001918300ee4724300803713ba2c0454e8ae50ad60494523827110b6224c5b58b1a806f460c30091c9009601dc8e491830c0200dc457886104e20494023404b806e22a444989d7138e27442b88b6b13cd011e01b88a91126291451f856d16d6294201bc07b00fe08bc8a58ae0806b009c5a18b1723922c142b8807700f601fc0018613040e22bc4308271024a027a015c003000100a60058a32804f01ec03c803b004e260c4ff802914c209c442f8813005624f42a680010a162bf2015c03b13fe00a4530827110ba2334441883700f201f43198b5715d60d644d88b6f03be1c0c56d83b116e900a601d84210c3e04ec5898029127a08b4334402993fe01ec03c80010a162bf408f91b90a99009e01d807b00f22d0c1038027124e000428581892392047c2a68b051542203c4498298804f1db401d8001205500762f782751a59003600e82d3001900763b785790f160034015801d006a173c02580290016009c2fb80370216011a025c2110d2e04ba023c02700760de408780dd234d00de2fb80290ede002c006801d004e15e409e40358e260032015c00d0e26002c006801d0ede009c015823500521bdc3c5803b0af217dc0eb8115006e042c1bc402b8d1e1a5c2fb8173006a2e52014c5f5001a002c00e803b002600441bc82cd1289009e01d8062803b003403791cf0bee1dbc3c58579001a011c108801d0c5e2b7c1928122803b00343c58719026e10c43db811304aa050a006c5f50116473c01d800b001a01747f2800d00ba17dc2f98579018e13e401380f90039009e3c5841304f2174200ec04b001a009c06485f70a9201742f983d30f161dbc0798019003a00a406c87ad01d60bfc05f8319030e00ac0a740d98bee1e2c2bc84a30b42057c0ee40c98bee15e400a851102e61eb457740bf81e6030c2fb800d004e1524535805d0be6031c27183d30076299c0058285054e006400e8029019203642258225017e14f489f9143096a405206cc0f30bee0992064ce8f0e963a4a02ed23f0842196c81b87b503ea104a025c00d0bee02040138549009603b4053404b810200540258172803b17dc012801d02e5009e2fb85790026008c0138375027a1ffc06c862f0f3500362fb85f30f1600ec2bc876f0dd6032c006812b019201740098211006e20cc31d854702120c8c00c87eb039a1f142a18fbe80bb002c2fb80c900ba02043c5803b0af21dbc0a485490272045439987cd13421e7209cc0810bee152425e40c98f1615e43b78b2480bb17dc095878b0076002c3b782fd05f6017408a9073019104ae37e82ac80bb04ac09c85f70be61e2c01d800b0af21dbc108917d00ba006412283410aba0854132400d8bee1e2c01d800b0af21dbc36a8b25055a1ebc00682fd01d60cf4158812b04910ac63b7878b00760454064c051042900362fb86d5055a00341a185a901920452156c78b0076002c2bc876f0f5a144410a85a0801b1b5400642858a520a141f94153a4d60bfa07fca67090e03fa087c153021e00a4256814300690a8e014833b23ed01762bc863b0dfa01743ed8e97139e0b7214fc0070ad109463d287a31d4604ec6e141cf839e094214ed08113b60992085c107172a042a066cfcb0199007600e8d448533177490a427d803609f2148c3fd12350a26634848718d90076011801d0a924aa20a4c0810a920522111c00b0446360a080c2371306040211bc2371306312211bc2370006306a143c00b1711003e1e0800e84b700e412d416386f6058a06ec68f01b909fe0f8828684fb002c60b42778016353213ac00b228d095e07d825684c318c415d423f804608fa12fc9691a7104be37b812e83031eb40c0422d83e608b211cc00b184d08de00591488203040462442338d120f62112c00b0725081e28489831a49080e3b58c6480c7285403141ff80160edc6d241cd9c5609741bd801b001e312204fc09f1306374400581cc813f006c60680030016027a0e6cccd077234f204fcda9077634f2034c0690e3a1944445894308c901a6005809f00d2250c3878464813f01a432887b90eae1c3c3888b4103ee09d2034c0690ca2263c1574069813e07e44a186510c5a0c8436c86810466180c0b8806902b9027e0fc894301f20d540e682cb1286194431686d90a5a027c29886810c4645740b885c6839b03e4328862d0f721d5c18a86230a5a250c3288275061220245a040ef81de31b20c7c55d1e7d05ee1db8d1c826311a400c40bf811602fc16888e1099e2d6a06ac35d0199026e1128cc8810b002c470400f8776097a002c6310df2021438180050dae0bcc26a84b913e5001604282070c620014007855901aa063c0e681ff0c4d003e002817b010a1c0c00786310df21b5c30d809b083a0572002c0850e061be400281310c62341a04dc7af0ea60fba007c085000a1be4318809b02621c4453e820302f6003c185866c84071be41a68730839b063c1fb85ea826306340a08ab681df04c46ce405d80ba15d2042c08509b2026e31886f901360cb43d787530f6e0fc204dc6210f5e1dc417940858df218c43d780850df218c43a887530bd6026c077909481371d4431885eb0ea6021404d80ef85e205ea04dc7511596) (ReplayFast.packedGroup 6 0x2f408a802100d23e1c3c58041012a1acc6ce80d51d8d018e3c0808b021501763c08789011602f401d8019008f1acc00e40418f021e2405280d680430294010878100c500863c08789017a0324010805d008e043c3c0874d00ea3bfc3d0804112c201b203ac02100ba1d340944047821e1e043c480bd0e9a1a240948efe80830434020835d0042017408780470f021e2c3b980751d961cf411d8ef680eb0434020802100ba1e043c480bd008e00ec586878b0e9a0d743e187a70ad6218476680051b8e01dc32a81eb00e901de1ae896100ee15ac97088970b2a006408f86b317bd01de6508bd50032047c03b83971d8d01de2368ec6808300840868781008e00ec586878d1afa04243c08789017a1a243d0878b0f1a360c2b5877300820c0c9528d4080bb043402e87810f1a01dc6be8d951ae236743c587810f1a360c3c480bd0d0a11bc96a86af112a223c6d288c5014e1a7c6a0822101de08fc1a0871104d901de3c0810d0042044c06680770f12035a064c0c91c8d03363c0874d00761004204806d0df640ac0658023177501de3c08077021a0d743c480bd008e1e2c08e86850c0a11e400c8095019904763c08077021a044c1ae878900762c34381856b017a1f0c77b41138f021e2c28740778f161e043c480bd04963b1a010c7810f1604343c480bd008e1e343b9807700423b9c3598e6880ef2dfc74e8113003100863c08789017a008408a80770f1a36743598d68822b1a143448ef680ef04341ae878100423e1c3c58b7f0f1202f401d8b0d25c2225c00c82171d46364476c402180421e043c5810d0f1202f401d8b0d0f1a1c0c7768da51d9a3be403b8ede8227360c75e8ec706ba1e8c67f407786ba1a1403b40218f021e2c0868789017a00ec586878d0042062474e8d7d1d460d747598685042e391a010c7810f161e2405e80210d5e3b1a010c78101ce3b9c3c080e71db21e043c480bd008e19140108018821f1d5c3d8867a821b1e04085c03b0f1233ea02ec03b0f0201745e8407f807601fc0ae410982a2368a020cd8300822e9a02ec78100ba040605a8c4080bb1e043c480bd008e1e2c3b9803b0d0a04041ae80b502ba01fc025805d186a1e942b58a2b08da058a080c7810f1a02d460440f380760892023c78b0f02262a011c313014a260c21090370046108c0fc8759008e46ac93180dd021a19740e8850e804710840fa81eb07da03c40798759191a46ac18d81950046038c16040f3884240dc77a87b5039d03c6389870c81db37641148cce81d730cc21092050626011c19b875907da207464640a5814a1e544a2808a81c70aa402340dd87da06e490240a78ef60532009c22b1346004c053815281b337f42439232818f00ec11381f9018e1c4c06bce47017a03263598eb2818f031c1648eb9019e370c26b80c910ba2334384906b0179032601d8d0b06be2bfc07880c3018a1c3c53f8417081a108c0e9830e818f094401d8d0b080e2c3416488f51146031c06480cfa47e30cc210813b03561ed43318195037e0042064ceb91b862d7475940c79d761c4c05e86af1d6500060008306817f000443940b5807609bc353898302c202d43668d2c816b09bc353898302c2002c1db86cd1b39003e210800f01c501fe210804680fb0ee46c3407b8a86006203ccec71b5a3b62036c7810076014c181816e80c71e2403d80bc808f00ec4c1804700f201b411e8789019e02f4031804d00f71ae400c406d8076260c0ae807b00fa011c067806d03d61e2c12d805d001a1b2c586893f04162bfa03ec03b008e260c067806d001601e408e86430c8a1ee43c5804a80db01b461c407b80c600ec4c1815d088207d41a940798076260c0fc815c80ef085c00c406d801605ec6c64063930621ba02ec00b1a82333c1db8c10809b097c0ff81008097012c10f821a8097002c1118c00808f06cc4c1804b00d200ec0ae84230c0a078c0fa8425008e018c29385310032017402640638942098c7f18019053a017605a8344808f00ec4c18046809700ec8f9830b02ba1b2c8f9878909c9011e220815c806f00742368226806b0d2c0ac402b80d23b9a008c197032a0044142402985222214174400f8842055415e8a87012e0fcc0ea80b6800733f45cc808d18b90006005800f000600041e183c7136e006c4a5400f80020ef4001c00f0006002c000848714420ee44f3400f8002002c0078a0713820efc00d8952801f000400583b9140d00064c180290002260c549802b13fe006c0078978805700044c183b51525009e15e83f3086202da000c02711662d5c015800116de009c1ac88d7006e42bc57e4001800200ec4ff400186f6000402389b1009600d449e802700f601fc03c87af0bbe18d45948afd045e22942a6404b80f201f43b887a90ede27fc57e8b57006e20e45754047806a24f4013807900fa07c437b8afd006e217c0238a6104fe0af402585df0ee2050479589ff0322070408f8f4880972b6c49e807b00fe01e4594822f115e20542a689ff0402035c341822116ae11bc5044047806a24f4013807b00f201f41e883ff04e20f841f189ff081a0d943b88a330bbe10648e881990882495c1729028806f00d449e802700f601fc03c8813115a153411789ff0dc62ca201ac1f3004f01ec03f8079004e00d401b8b29008e2bf411788af102a00ec4ff854d03d6)))) (q (q (ReplayFast.packedGroup 6 0x1dbc2918567094200643028fcd0e021554045828081270024012808901923f5c2b380a71f99002601280890126002405f8f63019312d400c40bf8ace3d84053c4c1003100260498025011200543b6876f1ed2002400c86050956155423c8f60812700940448015000e071404985b30b6e002c0048fb71fa61bb40e48fa280131db43b786050ede15542a981f908f200247e187090941024e04480070eda1dc4005820f073200c2012c74d0eda1dbc3b887511e3e009478480931e3a17442d9898b03f2083a049c08901261db43b7810a8127009478f8089216617e400c85230b563c240e2876d0ede1dc42af816d11fa3c1c274814b0fee1ff491c88d101263c5401b80fb016a001c22081e300c2036c787831d05163c32049c0071e221dbc49a844b20023c140498f0a804b059c78e80250b56055c04ac15f1e0d0096044800b1e3e1d340128f07020e06ec3dc402582ce3c74005811902ae04cc2d8802522ca3c5a044c015000e15a2041c76d0ede055c03bc5ab131501967ee8f691fbe14740e280be802b006403b8065000e0a6c3b7808301123c5400a8f1b2002112c2578f16811300540918083802a13240418015099204bc3b7806500ee001c2259001053501de3b6821880cb1db403286bb000e0a94005820d00ca0c7a035c4870f8d01960328015003212dc26486ab1f9d019600a8f1b003212bc3558f1680c303ec16d4047863a3c3201ec6ab04120bb200ac76d0ee200540238f1500320144291803d019901460228018808f1eac3b787a9003211e4358876d0ee200c4066403f80a2001c3b787a90ee2090415b81b5090214140a9403d83f23f8a00ac45f0f561ea42938015006a3a8401840358eda1dbc3b8801d0476089a018c0071139005600481f907ad00263b6876f0ee20074113846f0109001e3d587a90ee201dc00c81b300120c540038031006a14c470090d5002a3c5409288e50e5a3f4408d82a105de219a00ac007006a005401f833d0e5a029a00ac00722fa00d403b853121aa2d7c3fa8485001200643d5876d0ede1ea43b8850d007a490c7c6869d012a005438a403d80ee00d429890d50032131425d8916806b00c402380068063001c004801900ee00f414b8f17095e12cc78d8f1d0cfe099a003c03500321db42728219000e1c040458898802b002c01a800706961c0404580d480130064261806100ee1ea43fa87ab00ca046c49a850d22ca00943a8806b173e06cc29180090c0e1d4c173882912160bbc018876f002a1dc40a28443026a1a841378fa71e9e3dcc3558103040a3e62035c06100ee1ea43fa87ab00ca046c49a850d011204ac00440658ede11e40308065003201ac2ad84c9010704947e2406b80ee01843848b5e8013018403580fd0a46002439685608013018403b806b0eda1fd43b780190ace132c08e860500120862035c07700c21fd43d587a900d604a408d406b80d600d43b68219000e1e0a035c76d00d6001c10c406b8ede1db427484790ee209040868089010601aa03ac4b70031018605a8019008a1dbc23c84e9006a006426484b71f9e141406f8f34808b01940894035803201dc3a7874d0ede1dc4164803510ce09048be90010526382424f8112806b0b2403b807501f200d4022806122ca159c879801502563c1478a81b3003201dc3b6876f097e3c74302880702220322095c07700c2159c3b780770eda0064265810b023b130c7e44031806600c47c14061808a00640308caf0227044c84c8f16822712a425b8f1480c33cd425b8f04808b1d3c3a6876d052e00fc356872d055d00fe0d9807721e6044c0c1403581f201d416480770f561ea4022811d00c20a5c01f812b1f421d3c3a6876d0ee23f3c35686a5006a0aba030c11d00ea0114164801900c23c6c097c4b71f9d047603a80f9008a0b2400c811d124a018603b87ab0f521fd449a850d00c2006403b876d0ede07b43028264823b01dc3d587a9007e0474095c7f5025324d4286411d852e011e00c874f0e9a1db43b886ad055e0d2c0238158808b006403b87ab0ede1ea479e810f1e6611e408d85131e6a1134258847f008a3c12087c4bb003103e603a82c901f2043600c876d0ee2086424a808b03363c9c7c681af0e6d03e63b6872d043101d604482c9003201dc3d5876f0f52043c07c810d023611e408e812500ea3c52092c4c3024712ec78d411d8ede1eac03b87a901120b2408780f9021a046c23c80190eda04741218094823b3f142628916821b00643d5876f0f523f3c25d84c91f86043478b410f803212dc08741138222099a087c08900321eac3b787a9095212bc07c8fc51e36043623c92a90aee01140e3410b8cfe181207cc1b304d6060c0f3826681af066c7c8407780ee002c06b875311f22f4c6cc407781ae078c07c80770216126418a80da8217139c29740d780ee1c2405340d58eda1dc465c40cd803a1b1412e40c98426200c13540a78ee21db412e876d0ee2039c00e409781f207f203bc76d055e1db403b834b09c9020e353819a80ef1db43b8801d0496056203ac4c91f8901b64c18019014a1b1477f80638e121acc05e402780da0e8c19f80630286021c013406380da0e8c19f808300c501b60408097004e018e0c280b680bb00ec12e40418c6e1ac2010c0210e0626ba010c9af00ba00844a0878d0116006403187810f12) (q (ReplayFast.packedGroup 6 0x642a180111d8e226c2f0801523c615ec321867b10e23bdc0ba848c8023067420384a30bee2ea408c8015133a05e416f901c801f00146ec80011956019477c8439007634b43f58e8f01e23bdc01a8bdf011a003c759811f0022199c1488029091a225c26680d102ea213429b40118872000401a8bdf007634b40078eb3023e32ac03280051bb2101c015806e801f10e401a8bdf000a01a46ec4005800200140114001803e003c0008022801f007c008803b1a5a003c2048bdf00a2008a007c01f002201945ac800f1dee1e84773803b0fd623d48de8033002a003436a8ec701a2452a00fc067007634b46ec87a500c201943f5805700c600045ef8e8f005a007a02bcdd9002a015c5ef8179007634b41af87a500c21fac3d3886107be10340714057802a37643d2803b1a5a01843f58b59006e239c89288ad119a03c407a80d1017a452c3c48ec7001a1c7402b864303ea1632037ce8f011a3be400a8179034e204400c888309c101a6032803b0fd600b4033c1f91dcd0196080834b16b211040fa84290749007e00f8eb280c7007421c803480af3acc1f380b2806b07ac712402d9df23a3c3d283d1033a0ffc0168035099a074438b86430bb224e201ac7a507fe15044dc845f0ff61764852402d9df21e9474783ff11ce22b43d388150a82005403c8179113600b45018034805b117c016808d006b0034655402d834e046427e87d6804b00945ef81eb00390096759803b1a5a047c65584070cce0f9c01288fb0f4e224c40a8537034605d400e80051bb220fc23d8014804b1e946ec8005003900460128022800b10840088005169600d401087032202033c04c4011802201bc0194011807634b4008805116b2002c6ce83b718820374019826101d500465ac800b1b3a108402b806902ee3bdc61980151f0e3b1c2b8869b017a00b408a8a8503e6234c0518010803b00ec00e406187f602946ec405b930609f4107405980d20052000c00112c1015e000848280a30004346404780024612022c0011561010600091f4807f00043d7403d8c62005201bc0010ca900d60008616802b002c00a40258002456a00ac019002a260c76c86c5004900ce01083128063138400c40259306009476f84871dad00be2378253049d00560178014804b0054012802f890e01f2012c9831db2260c0318018803f305400c40158076260c68e84871a31002600d80b5046d001e05280bc8003029400381ed000e1db43b8876f03f2089c004800102ba01cc038801900161d343a88015255223b408b817102ca174c10785dd1eae3f4c7b4809b0b6e0e6c7ef827b1f810056003876d0ee21dbc0fc8227003200dc00c800102e205ac01740098ede1ea402081ed18d61de2003c00102e2002c00080070e9a1db43b787710ea200240398015131608e4220839904f64a7a00ac001001201cc00580070eda1dc400a8487003a0e640124015800200240398019002a02040128037003e3f2465789351fba12bc7e940258002001c220803104f605ac0b283091fbe3d5c7b4853100ae16dc7e9401f80321db43b78771006e00747e486c508f20974282829e802b001c7db8001001201c400c874f0e9a1db43b787a90ee23d04070801505fe0a547d18059060a007c01b801d1f921acc47686ad0179007e00387a905ba0b247db8001001201cc05a8439088200c4195827b02ca019441e4015800e3edc000876d0ee200547c882d718ba0e040b58f56802b00643b7877110ce091c23f801f1f9212ec01b80311fb9002605a8001000e1db43b787a90ee206bc94186a705fe344c06b4001803200042658001002a02240128f090012155404180948013009478480010032002400a876d0ede11e478a84a705023c5c35b88f2804b022400085d90016002400387ab0eda1dbc3d487710cf2095c4c58239183a1ac40db8441073e011a000c019004a3c740198113004a3c74004876f2552000478481d90b86056a000c0250ede1ea43d584790d623c740198f1700b6001c7888009002a1c8c39884fb0a0a156478c8f0504f6147c0708f1303860002012c0070ede009401a80331f6e3f2423c8935089613a47a09001051e09347c840338012005400380330cea15a201ac4c3003100ce3b6876f0b821812012c0190ede009423c8044804b014427480070ede1dc403a8fb50112141479a802501be0b2416b89d91f0900960038fb504de0a0c01f8f8480130024044800b185a00c43b687710ede089c044800900660064012847902ce057c017cfc91e9e17740ab4025802a022400480070eda1dbc3b88555047200940b38fb6804b1dbc3b68771011200542aa82390ab200940048033016a039427481670396057c7e48f5703fa141401790cb033a02ec7a04033806a002c61680308013009404480150e46001c3a68751001216ac2e890b30a460064045803d006602d42fc855f006e10e422081f503c601840b680db06020c740338f5d1f2a3d2c7d281c502964834047406781ca019a01bc76d0ede1dc401b403d811200943a6875100121744859808b0a46001c0498fb300163d840e286ed007a3e62049c01501120024859870922f1022e00c8523000e1dbc7dc80b5134a13a42618fcd126a112c8008f45049a3e4a004c0250112005400480931fbe022c7eb876d0ede006430284ab0aaa11e47e6408b8eda) (ReplayFast.packedGroup 6 0x41402c88e7112e008409c808501e601842668453013602ac444813700fe01d405180e50b7e057409e87b280ff1dac09c83b500fe037a04dc0150076026c0ac40618f42005402c80f300760564088876b0f4e212c4738897102601840a9805080c3008400a803b02b20444055888900c201cc051805b06ba057409e8385003e05ac11087b90f5a05d41f58fe10a9901861da806101ca354c0ae813d016d041600a803b02b2044401a800115a6021601d80848207133c4d4800081bb038c0058132818300f402340b98052057c1b140b782ea05aa055d1c101b1026e055809a8163039c12e402f845200ba054c139015100be2378385238a212444b802e81570ed402a40a982ae006c1bd80ab04b902963d187a1027a009401a401b80760562006c5f70bea000407381b30af2029400d800d08be076c4de85a1019a02141a58180801b17d40a1800d00871c4c01a400d8bea00043d0800d014a006c0508139008502962fa81b08143014c0138122811701a41e8812a810f028400a811280ff04c44dc40798a82021202fc071023e01e2028c14b00e5011621280b7000e08cc01a402b80361672013c015004e24240d54027808a009c00a8909005500de3578713000d00ae09c86ff0089009e00a86f50a9d005e0f580150076051200ac00b006e00ac8e781ed002a005c21080270076056400080510d0e00ec3b3805f02cd0146708842f09a100ae00b842103da0054321842f0002009c3d0803b02b204e43b3808b02ca05840b8816709a2040c09280b123b900560f680170842009c01d8159027201fc045816502c20054060802b02c6021c151885700a1022e00080850f421d9c267808b01be038406c856d08de23544dc8881117e224c87a8383049d022e13b84cf04ba10043d0876703b626e203fc017084200040138687007605643b391cf014a017e10787a10ae201fc26780a9080223ec02f8a850c8a022a054c571014603841ae877f0c8a02e203fc0db019e1dfc3f44017802e00dc0114017806e005c1538001004e1a1c01d81590dbe235c45680a902ea059403f84010e9501fe05180cf11b601fa054c001004e005c15a90370db600ec0ac83f10eb21ee409d8643015205a40f4842481531a1c15386df11ae22b43b380a908021f02054c0a3019e236c1e7810480ff106c08240178002009c343803b02b20fcc1f78175030a05943af8759002e213c3dc91010c8629640678401074203748e78a492145005e1f7875907e605940ba8001004e1a1c01d8159002e1bf43dc864314b2052200bc139008a0c8c1f98165030a40dc0008027007605640aa807f0c0e0cfc212852d04d6001c19a80170d5e033203fc1390151009e01a802700fd05260a480ce820b03648e7805a802f1dac3d08233119a0b0c47188dd002e49d408240c182ca05840b7400f801e03020c4c1890105062e11d800083130234044418782ba007a021c6870086039c0354183811e452c075417b8052057c2d1417783b600020b9c71303f505c60ae813d002900662f08018802b189400a416f8c4e00520b6c629002905ae315801482d3197c00a41678cba00520b2c18d0029058e2c3801482c318cc00a415f8c5e00520aec581002904ee09c9108825f04ec097415b880a06a20acc0010272285a095c1fb0e260b24095803501760ff43a5800082af00643628000812f04e4109809682ab0cc403f4153823e0dec113415182ea087209ac151026a03520a8c37b004602120a7c845070a05361148000826b006c09a414b876a0a1a0a4c3b501b50106020831e8273260c09c4145802201a20a1c0070496000209cc0010e1204e20a0c2690f7104f632d8014827702840de80528273092c0034137964201ca09ac0b500dd04ce1da807c814b0f6c00a4011814a0042000c0a500010426052810881db029407640c7814a031a001c0a50005026e052809a809b0294026412f814a0962077c0a501dd04b6052819281430294050412b814a3312029c0a500a504a60528168802f029400b4105814a0412092c0a50259048e052816e81970294065411d814a265a057c0a5015d046e05286ea822f029469b4115814a30fa02ac0a500a9044e05291ea8223029454b410d814a43c2085c0a515b9041e052893e820702945a24101814a2c5207ec0a515fd03ee0528b7681f3029454a40f5814a3a72075c0a51d9903960528d8281c702946d540e1814a387206fc0a51c5503760528e8081b702946b840d7814a326a06ac0a519f903460528e82819f02946fc40cd814a3a52064c0a5179902fe0528be4817b02945c340bb814a333a059c0a51991029e0528d0a814702946ab409d814a327a04cc0a5196102560528c84812702944d9408f814a3bb2045c0a51b2902260528dc08107029463a4081814a377a03ec0a51a8101e60528dc280eb02946d24073814a2eea038c0a5175d01be0528c2a80db02946504069814a3172033c0a517cd01960528b9880c702945ea4061814a2e9a02bc0a51d750146916867d013900d6052806d000100b60ba81791a7e0052015c18b002900a62bd8014804b256c00a401f8c46005200ec871002900460058a4a801f177400c40058bb2317c00c4001803a00040f58bde8003019c00780051bb21e9401d8d2d000232ac20380651df21fac012820313f618ec40988ad108a))) (q (ReplayFast.packedGroup 6 0x2040038039025a000412f87a50ed201ac2a8400783d60016008801f0036044406c807306f6015400280950ed6002c051835d000e053c4fd40078f46001c02c805b01c2176c0a6817c800b003c00286f70f46005400140058036004400580a306ba0dec00f805501b204443b5800f0f4e239c4258897070a0884001804f0009004600d800f0db6002c1da8108801f00ec0ac803b044e008c00f803b161a000c01a87a1001e15ac2b6803d00220144107815102e1004600f803b0039003e00f803b003a00ec01a87a1003e03fc526800f0022004a007c03b041e00ec01a87a1003e03fc0074023806a008c01d801f01fe015406c80250152016a012c0350f42003a011c03b161a1e8400f80ff11ce225c02a80d9000b00140c58596800b00ec93680d9003e15ac2b6800500b5007e005801f0272055c4e6401f803e009c01580ba803f00ec93680b3081e021c58687a511ea48ec8a782a7003e000c0d6884e803f01a41e881390255007608f8050802b00f401f4013807608e2003c0a5000500163b5803b019600440108003027200f409e815d000a05c408d8175024217442ec80130f92001a009c05f010201c404f80e300f62032003c003007a001a008c0030c6e06cc22c4007827a004c0b84005827a0092001c01500061e94008802900762c3401b811711f6224c00280d5000e029a00ac0230052004433380770009004e0bf87b8800f4b54000400581e204e400380eb0076097c07d8015000a00a400183d1009a0aa419e840d085207d40d0866103d6004c29680bf023a1eb404889fd02e1001e002803b00522c340088003000e03d453980d107f60072003c01b0052000405a801f002a00b407e8c310d5e1b74003402d8022000c01483fb00762c3400e401f807600a458680030f4a0fec47a923b002a0f44085806f067a0a340fa81a10cc207ac154852d0192004c20681470f5a061a002c03b00522c3400187a507a204e4029802d000a0354053806911c623d4466923b003e05cc01a401f807600a458680030f4a239c45688410556001c0698643079e04f2002c00307a200ec0298029161a1e94002912511ea233491d801f006a00bc42082ab000e328c09e80d2805f0044017800307a200ec0298029161a035c00e809c803f000c3d2802907a200ec0298b0d11f62114002819d0042005438c801f013a024c09482bf107e267400580b5018a030c0ae822100ce07bc3898040803f000c3d2802900762c3447d8845018e047c00f402f800a0674001835f07a200ec02980290272033408e809900ae00bc0004005802a00140f580c8800b005401b80bd020e00141398034800b000c0149125119a008436d8049081a001409e87b8805b000c1e8803b00a600a458680150f4a04e407a80d101d601b44738885006207ac031402980061e9409c803b001a00a453980eb0ed60fec89288fb11ea20dc422923b006e018c016806d00021abc0cf8043000d00b6014800d0076012c00a8029001a00dc0318003007629cc1fd876b0f4a23d491d810103ea0aa4283840d005a289201bc1eb002900a600d80110032008e0088667027202bc00182311045007e0a6899c803b1e9407b92d0802304e40ab803b0022097200ac1570039004609c815703f2023a002c03500060aac8b14003807600dc02280590046089401b8023003a00540228037004600ec00280270246000c471883711ce225c4428813003601840548011041e014404684f5003e1334032815f00520174395816c80cb089c02a888880c304d401b405d91ce22f402e4003806e009c002803b0ed6000c032405d8232026a022c0450076018402e806480c3011401b805d004600ec028405d804e00da022c00b008a017401d801d00f201740028003006e02a401d810d01d2083a001c667033a04e401d876b00d2097c93680030652025c09f404580360174002801502721dac02280db0512028c03a832901de0b8a022c05d0076089402e8015000a00ec086876b010a238c46681e5076a07dc07c804480bb008c01bc03b0176002c03e83b501c600dc0fc809e806f005401d80bb0ed600140298089027202044738885001601f41da80e3006e020c0f5807109ea133c0788034806f00ec05d8037001601f41da81eb01c500de00a803b000a04e402c80810106027c04480bb00e21dac0bb8126803f0ca439a815a802b00ec00f80bb01ba07ac09c801f010202243d18059013e1504002808300760054882924501da3e3a00ac01f000a01c40c48139010202243d18059002a027a00fc023003a00043d08037006900562a0818e800b2424002813902ae0202002c023006a0184002800b001a00ec00e8015041d007609c805c802b00ec0ac801502221dac3d0813711c6233400f83b501b6040c01d8059044a08742de81750c86007200fc03b02b20054088876b0f42033c03f80590052057c11280ab099a007c3218019127102ae3d08177137101fe00a803b02b204443b587a111c62334081400580c200d408c800d002a00ec0ac81110ed61e8409c88e7115a22f4042807f000a02ac1074005801a023c002817b099e060a055c0150076056408887a10ed6239c45e808500fe0464112809b8a823eb407480b880ff046400a8059099e00044e582a71e6e07943af842680c3002c00a803b02b204443b580350f42) (q (ReplayFast.packedGroup 2 0x50c3c4800d00021a1c08a80e703f2022c1af808f013203ac035801900120aac46088b502822c7c321810f0ce10026451890916ba00d2003c0ad000b00040738139000a002412f812f0812101c00b80be800b00140198007017e0204001805701f6001401c802104be002c060817919aa1834512400b80ae) (ReplayFast.packedGroup 0 0x260c01d8139000202c40a181e10272000c002863b008e242401a80070142)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40170 : (runProg 6 (evenMask 217) (s40170,get4 s40170 0) p40170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 36] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h28 h46 h52 h54 h64 h76 h80 h94 h100 h114 h119 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40170 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3441,Z6833,(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z4308,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u62 Z1513 62),Z5093,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u76 Z2284 76),Z5613,(R u76 Z2284 76),(R u76 Z2284 76)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3674,Z7174,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u52 Z980 52),(R Z4447 u114 114),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R Z1763 u114 114),(R Z5241 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2501 u128 128),Z5715,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z3879,Z7614,(R u1 Z389 1)⟩,⟨Z1129,Z4591,Z1129,Z1129⟩,⟨Z1957,Z5375,Z1957,Z1957⟩,⟨(R u119 Z2852 119),Z5935,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z621,Z4195,Z621,Z621⟩,⟨(R u28 Z1302 28),Z4923,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u121 Z2121 121),(R Z5475 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6366,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,Z6901,(R u65 Z30 65)⟩,⟨Z864,(R Z4347 u114 114),Z864,Z864⟩,⟨(R u127 Z1583 127),(R Z5131 u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2336,(R Z5639 u114 114),Z2336,Z2336⟩⟩,⟨⟨Z292,Z3729,Z7268,Z292⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z4487 u100 100),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z1816 u100 100),Z5283,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2613,Z5764,Z2613,Z2613⟩⟩,⟨⟨(R Z461 u12 12),Z4084,Z7699,(R Z461 u12 12)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z4635,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u71 Z2007 71),Z5399,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u119 Z2874 119),Z6034,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨Z658,Z4228,Z658,Z658⟩,⟨(R u28 Z1350 28),Z4957,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2183,Z5501,Z2183,Z2183⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6430,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3547,Z6978,(R u65 Z63 65)⟩,⟨(R Z912 u114 114),(R Z4376 u100 100),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5181 u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2396,(R Z5667 u100 100),Z2396,Z2396⟩⟩,⟨⟨(R u71 Z319 71),Z3775,Z7339,(R u71 Z319 71)⟩,⟨Z1072,(R Z4508 u100 100),Z1072,Z1072⟩,⟨Z1833,(R Z5321 u114 114),Z1833,Z1833⟩,⟨(R u52 Z2676 52),(R Z5802 u114 114),(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨Z485,Z4123,Z7823,Z485⟩,⟨Z1221,Z4666,Z1221,Z1221⟩,⟨Z2044,Z5429,Z2044,Z2044⟩,⟨(R u57 Z2943 57),Z6086,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4263,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 Z1405 28),(R Z4995 u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2220,Z5540,Z2220,Z2220⟩,⟨Z3325,Z6586,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3596,Z7064,(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,Z4415,Z952,Z952⟩,⟨Z1714,(R Z5210 u100 100),Z1714,Z1714⟩,⟨(R u127 Z2444 127),(R (R Z5687 u100 100) u114 114),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z337 7),Z3830,Z7540,(R u7 Z337 7)⟩,⟨(R Z1101 u54 54),Z4555,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1920,Z5348,Z1920,Z1920⟩,⟨(R (R Z2743 u54 54) u55 55),(R Z5838 u114 114),(R (R Z2743 u54 54) u55 55),(R (R Z2743 u54 54) u55 55)⟩⟩,⟨⟨(R u76 Z574 76),Z4158,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 Z1244 57),Z4700,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2079 u100 100),(R Z5447 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6202,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u80 Z788 80),Z4286,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1471,Z5049,Z1471,Z1471⟩,⟨Z2247,(R Z5587 u100 100),Z2247,Z2247⟩,⟨Z3382,Z6719,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3447,Z6857,(R u1 Z15 1)⟩,⟨(R u1 Z827 1),Z4320,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u62 Z1519 62),Z5100,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2310,Z5621,Z2310,Z2310⟩⟩,⟨⟨Z247,Z3689,Z7185,Z247⟩,⟨(R u52 Z986 52),Z4455,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1773,(R Z5248 u100 100),Z1773,Z1773⟩,⟨(R u57 Z2518 57),Z5736,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4050,Z7620,(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),(R Z4599 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1966,Z5379,Z1966,Z1966⟩,⟨(R u127 (R u119 Z2856 119) 127),Z5962,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨Z631,Z4203,Z631,Z631⟩,⟨(R (R Z1336 u92 92) u94 94),Z4937,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u121 Z2128 121),Z5484,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6378,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,Z6920,(R u65 Z34 65)⟩,⟨Z882,Z4352,Z882,Z882⟩,⟨(R u127 Z1589 127),(R Z5136 u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2346 u125 125),Z5648,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z296,Z3737,Z7279,Z296⟩,⟨Z1025,(R (R Z4491 u100 100) u114 114),Z1025,Z1025⟩,⟨(R u52 Z1821 52),(R Z5300 u114 114),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2655,Z5771,Z2655,Z2655⟩⟩,⟨⟨(R u76 Z469 76),Z4096,Z7718,(R u76 Z469 76)⟩,⟨Z1197,Z4643,Z1197,Z1197⟩,⟨(R u71 Z2016 71),(R Z5404 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u119 Z2907 119),Z6050,(R u119 Z2907 119),(R u119 Z2907 119)⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z4239,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R Z1388 u92 92),Z4966,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2188,Z5514,Z2188,Z2188⟩,⟨(R u126 Z3204 126),Z6469,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3569,Z7005,(R u65 Z67 65)⟩,⟨(R Z916 u114 114),Z4392,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1680,Z5190,Z1680,Z1680⟩,⟨Z2412,(R Z5673 u100 100),Z2412,Z2412⟩⟩,⟨⟨(R u71 Z324 71),Z3783,Z7366,(R u71 Z324 71)⟩,⟨Z1076,Z4528,Z1076,Z1076⟩,⟨(R u52 Z1837 52),Z5325,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2680 52),Z5809,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R Z514 u12 12),Z4130,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1225,(R Z4676 u114 114),Z1225,Z1225⟩,⟨Z2053,Z5434,Z2053,Z2053⟩,⟨(R u57 Z2947 57),Z6122,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4268 u100 100),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z4999 u100 100),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2225,(R Z5560 u114 114),Z2225,Z2225⟩,⟨Z3341,Z6614,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3610,Z7090,(R Z163 u12 12)⟩,⟨Z967,(R Z4424 u100 100),Z967,Z967⟩,⟨Z1723,(R Z5216 u114 114),Z1723,Z1723⟩,⟨Z2459,(R Z5691 u100 100),Z2459,Z2459⟩⟩,⟨⟨(R u7 Z344 7),Z3840,Z7553,(R u7 Z344 7)⟩,⟨Z1106,Z4562,Z1106,Z1106⟩,⟨Z1924,(R Z5353 u100 100),Z1924,Z1924⟩,⟨Z2755,Z5845,Z2755,Z2755⟩⟩,⟨⟨(R u76 Z581 76),(R Z4167 u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1268 121),Z4711,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,(R Z5452 u100 100),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6218,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z4292 u114 114),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1485,Z5073,Z1485,Z1485⟩,⟨Z2254,(R Z5591 u100 100),Z2254,Z2254⟩,⟨Z3388,Z6758,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,Z6864,(R u65 Z21 65)⟩,⟨(R u65 Z845 65),Z4330,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1555,Z5113,Z1555,Z1555⟩,⟨(R Z2319 u46 46),Z5628,(R Z2319 u46 46),(R Z2319 u46 46)⟩⟩,⟨⟨Z269,Z3708,Z7233,Z269⟩,⟨(R u52 (R u28 Z990 28) 52),Z4462,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1788,(R Z5253 u100 100),Z1788,Z1788⟩,⟨(R u121 Z2547 121),Z5745,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4058,Z7661,(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),Z4614,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1973,Z5385,Z1973,Z1973⟩,⟨(R u127 (R u119 Z2860 119) 127),Z5986,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨Z644,Z4212,Z644,Z644⟩,⟨Z1341,(R Z4946 u114 114),Z1341,Z1341⟩,⟨Z2151,Z5490,Z2151,Z2151⟩,⟨(R u121 Z3059 121),Z6386,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3522,Z6928,(R u1 Z38 1)⟩,⟨Z891,Z4362,Z891,Z891⟩,⟨(R u127 Z1595 127),(R Z5151 u114 114),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2382 126),(R (R Z5657 u100 100) u114 114),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 Z304 7),Z3750,Z7326,(R u7 Z304 7)⟩,⟨Z1047,(R Z4499 u100 100),Z1047,Z1047⟩,⟨Z1825,Z5310,Z1825,Z1825⟩,⟨(R u52 Z2668 52),(R Z5776 u114 114),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u76 Z477 76),Z4104,Z7782,(R u76 Z477 76)⟩,⟨Z1209,(R Z4652 u114 114),Z1209,Z1209⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5409,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6066,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u80 Z689 80),Z4247,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1392 u92 92),(R Z4979 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2194,(R Z5523 u100 100),Z2194,Z2194⟩,⟨(R u127 (R u119 Z3254 119) 127),Z6478,(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3581,Z7013,(R u65 Z71 65)⟩,⟨Z940,(R Z4399 u114 114),Z940,Z940⟩,⟨(R u65 Z1695 65),Z5197,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 Z2430 127),(R Z5677 u100 100),(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u71 Z328 71),Z3803,Z7383,(R u71 Z328 71)⟩,⟨Z1081,Z4539,Z1081,Z1081⟩,⟨Z1898,(R Z5340 u100 100),Z1898,Z1898⟩,⟨(R u52 Z2684 52),Z5821,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u76 Z522 76),Z4138,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1229,(R Z4683 u114 114),Z1229,Z1229⟩,⟨Z2059,Z5438,Z2059,Z2059⟩,⟨(R u121 Z2952 121),Z6146,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4275,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1447,(R Z5023 u114 114),Z1447,Z1447⟩,⟨Z2238,Z5570,Z2238,Z2238⟩,⟨Z3355,Z6635,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3619,Z7114,(R u76 Z181 76)⟩,⟨Z971,Z4434,Z971,Z971⟩,⟨Z1732,(R Z5223 u100 100),Z1732,Z1732⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z5696 u100 100) u114 114),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z3866,Z7582,(R u71 Z364 71)⟩,⟨Z1115,(R Z4568 u114 114),Z1115,Z1115⟩,⟨Z1937,(R (R Z5357 u100 100) u114 114),Z1937,Z1937⟩,⟨(R Z2770 u125 125),(R Z5854 u114 114),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4172,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u121 Z1276 121),Z4716,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z5462,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6257,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u80 Z799 80),Z4298,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5079,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2266 u12 12),(R Z5595 u100 100),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3417,Z6773,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,Z6871,(R u65 Z26 65)⟩,⟨(R u65 Z853 65),Z4340,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1578 u63 63),(R Z5121 u114 114),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2325,Z5634,Z2325,Z2325⟩⟩,⟨⟨Z288,Z3715,Z7259,Z288⟩,⟨Z1008,(R Z4475 u100 100),Z1008,Z1008⟩,⟨Z1808,Z5263,Z1808,Z1808⟩,⟨(R Z2556 u114 114),(R Z5755 u114 114),(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨Z440,Z4070,Z7668,Z440⟩,⟨(R u71 Z1169 71),Z4624,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,(R Z5391 u114 114),Z1977,Z1977⟩,⟨(R u127 (R u119 Z2865 119) 127),Z6006,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨Z650,Z4220,Z650,Z650⟩,⟨(R u28 Z1346 28),Z4950,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2162 u46 46),(R Z5495 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u52 (R u28 Z3080 28) 52),Z6418,(R u52 (R u28 Z3080 28) 52),(R u52 (R u28 Z3080 28) 52)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3533,Z6974,(R u1 Z42 1)⟩,⟨Z902,Z4371,Z902,Z902⟩,⟨Z1606,Z5170,Z1606,Z1606⟩,⟨(R u126 Z2390 126),(R Z5661 u100 100),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 Z314 7),Z3760,Z7335,(R u7 Z314 7)⟩,⟨Z1054,(R Z4504 u100 100),Z1054,Z1054⟩,⟨Z1829,Z5317,Z1829,Z1829⟩,⟨(R u52 Z2672 52),Z5784,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u76 Z481 76),Z4112,Z7803,(R u76 Z481 76)⟩,⟨Z1215,Z4659,Z1215,Z1215⟩,⟨Z2033,Z5415,Z2033,Z2033⟩,⟨(R u57 Z2937 57),Z6078,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4256,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 Z1398 28),Z4987,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2210,(R Z5527 u100 100),Z2210,Z2210⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6522,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3589,Z7041,(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,Z4407,Z945,Z945⟩,⟨(R u65 Z1703 65),Z5204,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2437 127),(R Z5682 u100 100),(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 Z332 71),Z3809,Z7506,(R u71 Z332 71)⟩,⟨Z1090,Z4546,Z1090,Z1090⟩,⟨Z1905,Z5344,Z1905,Z1905⟩,⟨(R u52 Z2692 52),(R Z5826 u114 114),(R u52 Z2692 52),(R u52 Z2692 52)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4144 u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1234,(R Z4688 u114 114),Z1234,Z1234⟩,⟨Z2072,(R Z5443 u100 100),Z2072,Z2072⟩,⟨(R u121 Z2957 121),Z6178,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4280,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1461,(R Z5042 u114 114),Z1461,Z1461⟩,⟨Z2242,(R Z5575 u114 114),Z2242,Z2242⟩,⟨Z3373,Z6654,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3642,Z7146,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z975 28),Z4442,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5236,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u80 Z2489 80),(R Z5702 u100 100),(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3875,Z7606,(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1124 u94 94),Z4576,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5361 u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2812 126),(R Z5860 u114 114),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z609,Z4183,Z609,Z609⟩,⟨Z1282,(R Z4909 u100 100),Z1282,Z1282⟩,⟨(R u121 Z2112 121),Z5469,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3022 57),Z6271,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4303,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u62 Z1504 62),Z5086,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u76 Z2275 76),Z5606,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3425,Z6807,Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3443,Z6850,(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z4316,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u62 Z1515 62),(R Z5096 u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u76 Z2287 76),Z5614,(R u76 Z2287 76),(R u76 Z2287 76)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3675,Z7175,(R u71 (R u65 Z231 65) 71)⟩,⟨Z982,(R Z4448 u114 114),Z982,Z982⟩,⟨(R (R Z1764 u100 100) u114 114),Z5243,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2507,Z5723,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z392 1),Z3881,Z7615,(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),Z4594,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1961,(R Z5376 u114 114),Z1961,Z1961⟩,⟨(R u127 (R u119 Z2853 119) 127),Z5939,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨Z624,Z4196,Z624,Z624⟩,⟨Z1305,Z4924,Z1305,Z1305⟩,⟨(R u121 Z2123 121),Z5479,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3046 121),Z6370,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,Z6905,(R u65 Z31 65)⟩,⟨Z875,(R Z4348 u114 114),Z875,Z875⟩,⟨Z1584,(R (R Z5132 u100 100) u114 114),Z1584,Z1584⟩,⟨(R Z2342 u125 125),(R Z5640 u114 114),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z293,Z3732,Z7272,Z293⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z4488 u100 100),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1817,Z5290,Z1817,Z1817⟩,⟨(R u52 Z2622 52),Z5766,(R u52 Z2622 52),(R u52 Z2622 52)⟩⟩,⟨⟨(R Z462 u12 12),Z4091,Z7706,(R Z462 u12 12)⟩,⟨Z1182,Z4636,Z1182,Z1182⟩,⟨(R u71 Z2010 71),Z5400,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2878,Z6037,Z2878,Z2878⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4231 u114 114),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u28 Z1351 28),(R Z4960 u114 114),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2185,Z5504,Z2185,Z2185⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6434,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3550,Z6979,(R u65 Z64 65)⟩,⟨(R Z913 u114 114),Z4380,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1659,Z5184,Z1659,Z1659⟩,⟨Z2401,(R Z5668 u100 100),Z2401,Z2401⟩⟩,⟨⟨(R u71 Z320 71),Z3778,Z7347,(R u71 Z320 71)⟩,⟨Z1073,Z4516,Z1073,Z1073⟩,⟨(R u52 Z1834 52),Z5322,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2677 52),(R Z5803 u114 114),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z486,Z4124,Z7833,Z486⟩,⟨Z1222,Z4667,Z1222,Z1222⟩,⟨Z2047,(R Z5431 u100 100),Z2047,Z2047⟩,⟨(R u57 Z2944 57),Z6087,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4264,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u28 Z1407 28),(R (R Z4996 u100 100) u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2222,Z5549,Z2222,Z2222⟩,⟨Z3326,Z6602,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3606,Z7087,(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z4416,Z958,Z958⟩,⟨Z1715,Z5212,Z1715,Z1715⟩,⟨(R u127 Z2446 127),(R Z5688 u100 100),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z338 7),Z3833,Z7541,(R u7 Z338 7)⟩,⟨(R Z1102 u54 54),Z4556,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1921,Z5349,Z1921,Z1921⟩,⟨(R Z2744 u54 54),(R Z5839 u114 114),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u76 Z576 76),Z4160,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u57 Z1245 57),Z4702,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2080,(R (R Z5448 u100 100) u114 114),Z2080,Z2080⟩,⟨Z2965,Z6206,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4288,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1472,Z5052,Z1472,Z1472⟩,⟨Z2248,(R Z5588 u100 100),Z2248,Z2248⟩,⟨Z3384,Z6725,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,Z6858,(R u1 Z18 1)⟩,⟨(R u1 Z830 1),(R Z4322 u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u62 Z1520 62),(R Z5103 u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2313,Z5622,Z2313,Z2313⟩⟩,⟨⟨Z261,Z3691,Z7209,Z261⟩,⟨(R u28 Z987 28),Z4456,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1777,(R Z5249 u100 100),Z1777,Z1777⟩,⟨(R u57 Z2521 57),(R Z5738 u114 114),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4052,Z7637,(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),Z4603,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1969,Z5380,Z1969,Z1969⟩,⟨(R u119 Z2857 119),Z5974,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨Z632,(R Z4207 u100 100),Z632,Z632⟩,⟨(R (R Z1337 u92 92) u94 94),Z4939,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2136,Z5485,Z2136,Z2136⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6379,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3517,Z6923,Z35⟩,⟨Z884,Z4356,Z884,Z884⟩,⟨Z1591,Z5146,Z1591,Z1591⟩,⟨(R Z2347 u125 125),Z5650,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z297,Z3738,Z7308,Z297⟩,⟨Z1032,(R (R Z4492 u100 100) u114 114),Z1032,Z1032⟩,⟨Z1822,(R Z5301 u114 114),Z1822,Z1822⟩,⟨(R u119 Z2658 119),Z5772,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4099 u114 114),Z7720,(R u76 Z470 76)⟩,⟨Z1203,Z4644,Z1203,Z1203⟩,⟨(R u71 Z2018 71),(R Z5405 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u119 Z2908 119),Z6054,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨(R u80 Z679 80),Z4243,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1389 u92 92),(R Z4967 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2189,Z5519,Z2189,Z2189⟩,⟨(R u126 Z3205 126),Z6470,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,Z7010,(R u65 Z68 65)⟩,⟨Z917,Z4395,Z917,Z917⟩,⟨(R u65 Z1689 65),Z5193,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2423,(R (R Z5674 u100 100) u114 114),Z2423,Z2423⟩⟩,⟨⟨(R u71 Z325 71),Z3786,Z7371,(R u71 Z325 71)⟩,⟨Z1077,(R Z4531 u114 114),Z1077,Z1077⟩,⟨(R u52 Z1838 52),(R Z5328 u100 100),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2681 52),Z5812,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R Z515 u12 12),Z4131,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1226,(R Z4679 u114 114),Z1226,Z1226⟩,⟨Z2055,Z5435,Z2055,Z2055⟩,⟨(R u57 Z2948 57),Z6126,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4271,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5000 u100 100),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2233,Z5562,Z2233,Z2233⟩,⟨Z3351,Z6615,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z164,Z3613,Z7092,Z164⟩,⟨Z968,Z4428,Z968,Z968⟩,⟨Z1724,Z5218,Z1724,Z1724⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5693 u100 100) u114 114),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z3841,Z7554,(R u71 Z361 71)⟩,⟨Z1108,Z4563,Z1108,Z1108⟩,⟨Z1925,(R Z5354 u100 100),Z1925,Z1925⟩,⟨(R u119 Z2757 119),Z5848,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4168 u114 114),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u121 Z1270 121),Z4712,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),Z5457,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6238,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4294,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1487,Z5075,Z1487,Z1487⟩,⟨Z2256,(R (R Z5592 u100 100) u114 114),Z2256,Z2256⟩,⟨Z3412,Z6767,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,Z6865,(R u65 Z22 65)⟩,⟨(R u65 Z847 65),Z4332,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1564,(R Z5115 u100 100),Z1564,Z1564⟩,⟨(R Z2320 u46 46),Z5630,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨Z270,Z3710,Z7234,Z270⟩,⟨Z997,Z4463,Z997,Z997⟩,⟨Z1802,(R Z5255 u100 100),Z1802,Z1802⟩,⟨(R u121 Z2548 121),Z5748,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4060,Z7662,(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),Z4615,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1974,Z5386,Z1974,Z1974⟩,⟨(R u127 (R u119 Z2862 119) 127),Z5994,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨Z646,Z4215,Z646,Z646⟩,⟨(R u28 Z1342 28),Z4947,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R Z2157 u46 46),Z5491,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3060 121),Z6390,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,Z6947,(R u1 Z39 1)⟩,⟨Z892,Z4363,Z892,Z892⟩,⟨(R u127 Z1597 127),Z5153,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2384 126),(R Z5658 u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 Z305 7),Z3756,Z7328,(R u7 Z305 7)⟩,⟨Z1049,(R Z4500 u100 100),Z1049,Z1049⟩,⟨(R u52 Z1826 52),Z5314,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2669 52),(R Z5777 u114 114),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u76 Z478 76),Z4107,Z7783,(R u76 Z478 76)⟩,⟨Z1210,Z4654,Z1210,Z1210⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5410,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u57 Z2933 57),Z6070,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u80 Z691 80),Z4248,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1393,Z4980,Z1393,Z1393⟩,⟨Z2196,(R Z5524 u100 100),Z2196,Z2196⟩,⟨(R u127 (R u119 Z3255 119) 127),Z6502,(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩⟩,⟨⟨⟨Z87,Z3582,Z7016,Z87⟩,⟨Z941,(R Z4400 u114 114),Z941,Z941⟩,⟨(R u65 Z1698 65),Z5198,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2433 127),(R Z5678 u100 100),(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u71 Z329 71),Z3805,Z7384,(R u71 Z329 71)⟩,⟨Z1082,Z4540,Z1082,Z1082⟩,⟨Z1899,Z5341,Z1899,Z1899⟩,⟨(R u52 Z2685 52),(R Z5823 u114 114),(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨(R u76 Z523 76),Z4139,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1231,(R Z4684 u114 114),Z1231,Z1231⟩,⟨Z2064,Z5439,Z2064,Z2064⟩,⟨(R u121 Z2953 121),Z6147,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4276,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1450,Z5024,Z1450,Z1450⟩,⟨Z2239,(R Z5572 u114 114),Z2239,Z2239⟩,⟨Z3357,Z6638,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3620,Z7122,(R u76 Z184 76)⟩,⟨(R u28 Z972 28),Z4436,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1735,(R Z5229 u114 114),Z1735,Z1735⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5698 u100 100),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3868,Z7598,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1118,Z4571,Z1118,Z1118⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5358 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2800 126),(R Z5855 u114 114),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4176,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u121 Z1277 121),Z4722,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2097 57),Z5464,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3018,Z6262,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z800 80),Z4299,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5082 u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2269,(R Z5596 u100 100),Z2269,Z2269⟩,⟨Z3418,Z6775,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,Z6874,(R u65 Z27 65)⟩,⟨(R u65 Z854 65),Z4342,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1580,Z5124,Z1580,Z1580⟩,⟨Z2326,Z5635,Z2326,Z2326⟩⟩,⟨⟨Z289,Z3716,Z7261,Z289⟩,⟨(R Z1017 u92 92),(R Z4476 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1813 u100 100),Z5266,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u52 Z2563 52),Z5756,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨Z447,Z4072,Z7673,Z447⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z4627 u114 114),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u7 Z1984 7),Z5394,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u119 Z2866 119) 127),Z6010,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨Z651,Z4223,Z651,Z651⟩,⟨(R u28 Z1347 28),Z4953,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2171,(R Z5496 u114 114),Z2171,Z2171⟩,⟨(R u52 (R u28 Z3091 28) 52),Z6425,(R u52 (R u28 Z3091 28) 52),(R u52 (R u28 Z3091 28) 52)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3534,Z6975,(R u1 Z43 1)⟩,⟨Z904,Z4372,Z904,Z904⟩,⟨(R u28 Z1611 28),Z5176,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u126 Z2391 126),(R Z5663 u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z315 7),Z3761,Z7336,(R u7 Z315 7)⟩,⟨Z1056,(R Z4505 u100 100),Z1056,Z1056⟩,⟨(R u52 Z1830 52),Z5318,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2673 52),Z5786,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u76 Z482 76),Z4114,Z7804,(R u76 Z482 76)⟩,⟨Z1217,Z4660,Z1217,Z1217⟩,⟨Z2035,(R Z5419 u100 100),Z2035,Z2035⟩,⟨(R u57 Z2938 57),Z6079,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z705,Z4258,Z705,Z705⟩,⟨(R u28 Z1399 28),Z4989,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2212,(R Z5529 u100 100),Z2212,Z2212⟩,⟨Z3317,Z6577,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3593,Z7047,(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,Z4408,Z947,Z947⟩,⟨(R u65 Z1704 65),Z5205,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2439 127),(R Z5683 u100 100),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z333 71),Z3823,Z7516,(R u71 Z333 71)⟩,⟨Z1093,Z4547,Z1093,Z1093⟩,⟨Z1911,Z5345,Z1911,Z1911⟩,⟨Z2719,Z5830,Z2719,Z2719⟩⟩,⟨⟨Z535,Z4148,Z535,Z535⟩,⟨Z1235,Z4695,Z1235,Z1235⟩,⟨Z2076,(R Z5444 u100 100),Z2076,Z2076⟩,⟨(R u121 Z2961 121),Z6182,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4282,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1464,(R Z5043 u114 114),Z1464,Z1464⟩,⟨Z2243,Z5579,Z2243,Z2243⟩,⟨Z3375,Z6662,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3644,Z7152,(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,Z4443,Z976,Z976⟩,⟨(R Z1760 u100 100),Z5237,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u80 Z2493 80),(R Z5703 u100 100),(R u80 Z2493 80),(R u80 Z2493 80)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3876,Z7607,(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1126 u94 94),Z4582,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1951,(R Z5367 u114 114),Z1951,Z1951⟩,⟨(R u126 Z2813 126),Z5864,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z611,Z4184,Z611,Z611⟩,⟨Z1288,Z4912,Z1288,Z1288⟩,⟨(R u121 Z2115 121),Z5470,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3032 57),Z6281,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u80 Z804 80),Z4304,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u62 Z1507 62),Z5088,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u76 Z2278 76),Z5610,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3427,Z6809,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3445,Z6852,(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z4318,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u62 Z1516 62),Z5098,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2289 u100 100),Z5615,(R Z2289 u100 100),(R Z2289 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3677,Z7182,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z984 28),Z4451,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1765,Z5245,Z1765,Z1765⟩,⟨(R u57 Z2509 57),Z5730,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u1 Z398 1),Z3947,Z7618,(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),Z4595,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1963,Z5377,Z1963,Z1963⟩,⟨(R u119 Z2854 119),Z5954,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨Z628,Z4199,Z628,Z628⟩,⟨Z1313,(R Z4925 u100 100),Z1313,Z1313⟩,⟨(R u121 Z2125 121),Z5481,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3047 121),Z6374,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,Z6911,(R u65 Z32 65)⟩,⟨Z877,Z4350,Z877,Z877⟩,⟨(R u127 Z1586 127),(R Z5133 u100 100),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2344 u125 125),(R Z5641 u114 114),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z294,Z3733,Z7275,Z294⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z4489 u100 100) u114 114),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1819,Z5296,Z1819,Z1819⟩,⟨(R u52 Z2623 52),(R Z5768 u114 114),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R Z464 u12 12),Z4092,Z7707,(R Z464 u12 12)⟩,⟨Z1193,Z4640,Z1193,Z1193⟩,⟨(R u71 Z2012 71),Z5401,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u52 Z2897 52),Z6039,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4232 u114 114),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1358,Z4962,Z1358,Z1358⟩,⟨Z2186,Z5506,Z2186,Z2186⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6450,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,Z6986,(R u65 Z65 65)⟩,⟨(R Z914 u114 114),Z4383,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u1 Z1663 1),Z5185,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,(R Z5669 u100 100),Z2402,Z2402⟩⟩,⟨⟨(R u71 Z321 71),Z3780,Z7363,(R u71 Z321 71)⟩,⟨Z1074,Z4520,Z1074,Z1074⟩,⟨(R u52 Z1835 52),Z5323,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2678 52),(R Z5804 u114 114),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z491,Z4126,Z491,Z491⟩,⟨Z1223,Z4668,Z1223,Z1223⟩,⟨Z2048,Z5432,Z2048,Z2048⟩,⟨(R u57 Z2945 57),Z6090,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4266 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u28 Z1409 28),(R Z4997 u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2223,(R Z5553 u114 114),Z2223,Z2223⟩,⟨Z3331,Z6610,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z141,Z3608,Z7088,Z141⟩,⟨Z964,(R Z4422 u100 100),Z964,Z964⟩,⟨Z1717,Z5214,Z1717,Z1717⟩,⟨Z2449,(R Z5689 u100 100),Z2449,Z2449⟩⟩,⟨⟨(R u7 Z340 7),Z3837,Z7546,(R u7 Z340 7)⟩,⟨Z1103,Z4559,Z1103,Z1103⟩,⟨Z1922,Z5350,Z1922,Z1922⟩,⟨(R u119 Z2748 119),(R Z5840 u114 114),(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4162,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u57 Z1248 57),Z4703,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2081 u100 100),(R Z5449 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6210,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z4290 u114 114),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1473,Z5054,Z1473,Z1473⟩,⟨Z2250,(R Z5589 u100 100),Z2250,Z2250⟩,⟨Z3385,Z6742,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,Z6859,(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R Z4324 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1553,Z5108,Z1553,Z1553⟩,⟨(R Z2316 u46 46),Z5623,(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩,⟨⟨Z267,Z3696,Z7221,Z267⟩,⟨(R u52 (R u28 Z988 28) 52),Z4458,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1782,(R Z5251 u100 100),Z1782,Z1782⟩,⟨(R u57 Z2522 57),(R Z5740 u114 114),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4055,Z7654,(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),Z4607,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1971,Z5383,Z1971,Z1971⟩,⟨(R u119 Z2858 119),Z5978,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨Z635,(R Z4208 u100 100),Z635,Z635⟩,⟨(R Z1339 u94 94),(R Z4940 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2140,Z5486,Z2140,Z2140⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6382,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3519,Z6926,(R u1 Z36 1)⟩,⟨Z885,Z4358,Z885,Z885⟩,⟨(R u127 Z1592 127),Z5148,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2377 126),(R Z5654 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z298,Z3739,Z7314,Z298⟩,⟨Z1038,(R Z4495 u100 100),Z1038,Z1038⟩,⟨Z1823,Z5305,Z1823,Z1823⟩,⟨(R Z2663 u116 116),(R Z5774 u114 114),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z472,(R Z4100 u114 114),Z7770,Z472⟩,⟨Z1205,(R Z4650 u114 114),Z1205,Z1205⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z5406 u114 114),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u119 Z2914 119),Z6057,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R u80 Z680 80),Z4244,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1390 u92 92),(R Z4973 u114 114),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2191,(R Z5521 u100 100),Z2191,Z2191⟩,⟨(R u126 Z3207 126),Z6471,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,Z7011,(R u65 Z69 65)⟩,⟨Z926,Z4396,Z926,Z926⟩,⟨(R u65 Z1692 65),Z5195,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2428,(R Z5675 u100 100),Z2428,Z2428⟩⟩,⟨⟨(R u71 Z326 71),Z3799,Z7377,(R u71 Z326 71)⟩,⟨Z1078,(R Z4532 u114 114),Z1078,Z1078⟩,⟨Z1871,Z5333,Z1871,Z1871⟩,⟨(R u52 Z2682 52),Z5814,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R Z517 u12 12),Z4132,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1227,(R Z4680 u114 114),Z1227,Z1227⟩,⟨Z2056,Z5436,Z2056,Z2056⟩,⟨(R u121 Z2949 121),Z6133,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4272,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5010,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2236,Z5564,Z2236,Z2236⟩,⟨Z3352,Z6618,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3614,Z7101,(R Z165 u12 12)⟩,⟨Z969,Z4430,Z969,Z969⟩,⟨Z1726,Z5220,Z1726,Z1726⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z5694 u100 100) u114 114),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3854,Z7572,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1112,Z4564,Z1112,Z1112⟩,⟨Z1928,(R Z5355 u100 100),Z1928,Z1928⟩,⟨(R u119 Z2758 119),Z5850,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4170,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u121 Z1271 121),Z4714,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),(R Z5458 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6245,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4295,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1490,(R Z5076 u100 100),Z1490,Z1490⟩,⟨Z2259,(R Z5593 u100 100),Z2259,Z2259⟩,⟨Z3413,Z6768,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,Z6869,(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z4336,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1565,Z5117,Z1565,Z1565⟩,⟨Z2321,(R Z5632 u114 114),Z2321,Z2321⟩⟩,⟨⟨Z272,Z3712,Z7242,Z272⟩,⟨Z999,Z4464,Z999,Z999⟩,⟨Z1803,(R Z5256 u100 100),Z1803,Z1803⟩,⟨(R u121 Z2550 121),Z5750,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4064,Z7663,(R u65 Z431 65)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z4616,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z1975,Z5387,Z1975,Z1975⟩,⟨(R u119 Z2863 119),Z5998,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨Z647,Z4216,Z647,Z647⟩,⟨(R u28 Z1343 28),Z4948,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2159 u46 46),Z5492,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3071,Z6406,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3527,Z6953,(R u1 Z40 1)⟩,⟨Z895,Z4364,Z895,Z895⟩,⟨(R u127 Z1598 127),Z5155,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2386 126),(R Z5659 u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 Z306 7),Z3758,Z7332,(R u7 Z306 7)⟩,⟨Z1051,(R Z4502 u100 100),Z1051,Z1051⟩,⟨Z1827,(R Z5315 u100 100),Z1827,Z1827⟩,⟨(R u52 Z2670 52),Z5780,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u76 Z479 76),Z4108,Z7798,(R u76 Z479 76)⟩,⟨Z1212,Z4655,Z1212,Z1212⟩,⟨Z2030,Z5412,Z2030,Z2030⟩,⟨(R u57 Z2935 57),Z6074,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u80 Z693 80),Z4254,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u28 Z1395 28),Z4981,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2198,(R Z5525 u100 100),Z2198,Z2198⟩,⟨(R u127 Z3256 127),Z6506,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3585,Z7022,(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,Z4403,Z942,Z942⟩,⟨(R u65 Z1700 65),Z5201,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2434,(R Z5680 u100 100),Z2434,Z2434⟩⟩,⟨⟨(R u71 Z330 71),Z3806,Z7385,(R u71 Z330 71)⟩,⟨Z1084,Z4543,Z1084,Z1084⟩,⟨Z1902,Z5342,Z1902,Z1902⟩,⟨(R u52 Z2686 52),(R Z5824 u114 114),(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u76 Z525 76),Z4140,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1232,(R Z4686 u114 114),Z1232,Z1232⟩,⟨Z2070,Z5440,Z2070,Z2070⟩,⟨(R u121 Z2955 121),Z6150,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4278,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1455,Z5027,Z1455,Z1455⟩,⟨Z2240,(R Z5573 u114 114),Z2240,Z2240⟩,⟨Z3359,Z6639,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3627,Z7139,(R Z190 u100 100)⟩,⟨Z973,Z4439,Z973,Z973⟩,⟨Z1743,Z5233,Z1743,Z1743⟩,⟨Z2485,(R Z5699 u100 100),Z2485,Z2485⟩⟩,⟨⟨(R u71 Z366 71),Z3873,Z7599,(R u71 Z366 71)⟩,⟨Z1121,Z4572,Z1121,Z1121⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5359 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),(R Z5857 u114 114),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z599,Z4180,Z599,Z599⟩,⟨(R u121 Z1279 121),Z4723,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2099 57),Z5466,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3020 57),Z6269,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z4300,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5084,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2271,(R Z5602 u114 114),Z2271,Z2271⟩,⟨Z3422,Z6793,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,Z6889,(R u65 Z28 65)⟩,⟨(R u65 Z856 65),Z4344,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1581,Z5125,Z1581,Z1581⟩,⟨Z2330,Z5636,Z2330,Z2330⟩⟩,⟨⟨Z290,Z3719,Z7266,Z290⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z4483 u100 100),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R Z1814 u100 100),(R Z5271 u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u52 Z2576 52),Z5759,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z458,(R Z4076 u100 100),Z7674,Z458⟩,⟨(R u71 Z1172 71),(R Z4628 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1986 7),Z5395,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R u119 Z2868 119) 127),Z6014,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨Z652,Z4224,Z652,Z652⟩,⟨(R u28 Z1348 28),(R Z4954 u100 100),(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨Z2173,(R Z5497 u114 114),Z2173,Z2173⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z6426,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3545,Z6976,(R u1 Z44 1)⟩,⟨Z907,(R Z4374 u100 100),Z907,Z907⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5178 u114 114),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u126 Z2393 126),(R Z5665 u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z317 7),Z3762,Z7337,(R u7 Z317 7)⟩,⟨Z1058,(R Z4506 u100 100),Z1058,Z1058⟩,⟨Z1831,Z5319,Z1831,Z1831⟩,⟨(R u52 Z2674 52),Z5794,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z483,Z4115,Z7808,Z483⟩,⟨Z1219,Z4662,Z1219,Z1219⟩,⟨Z2041,Z5424,Z2041,Z2041⟩,⟨(R u57 Z2939 57),Z6082,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4260,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 Z1401 28),(R Z4992 u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2213,(R Z5530 u100 100),Z2213,Z2213⟩,⟨Z3319,Z6578,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3594,Z7059,(R u71 (R u65 Z115 65) 71)⟩,⟨Z948,Z4412,Z948,Z948⟩,⟨Z1706,Z5206,Z1706,Z1706⟩,⟨(R u127 Z2441 127),(R Z5684 u100 100),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z334,Z3827,Z7533,Z334⟩,⟨(R Z1098 u54 54),Z4548,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1914,(R Z5346 u114 114),Z1914,Z1914⟩,⟨(R (R Z2740 u54 54) u55 55),Z5833,(R (R Z2740 u54 54) u55 55),(R (R Z2740 u54 54) u55 55)⟩⟩,⟨⟨Z545,Z4150,Z545,Z545⟩,⟨(R u57 Z1239 57),Z4696,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2077 u100 100),(R Z5445 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2962 121),Z6190,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4283,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1469,(R Z5044 u114 114),Z1469,Z1469⟩,⟨Z2244,Z5582,Z2244,Z2244⟩,⟨Z3376,Z6674,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3651,Z7158,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z978 28),Z4444,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5238,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u80 Z2495 80),(R Z5705 u100 100),(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨(R u71 Z370 71),Z3877,Z7608,(R u71 Z370 71)⟩,⟨(R Z1127 u94 94),Z4583,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1952,Z5371,Z1952,Z1952⟩,⟨(R u126 Z2818 126),Z5866,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z615,Z4190,Z615,Z615⟩,⟨(R u28 Z1291 28),Z4919,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u121 Z2117 121),Z5471,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),Z6350,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 Z808 80),Z4306,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u62 Z1509 62),Z5089,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2280,(R Z5611 u114 114),Z2280,Z2280⟩,⟨Z3428,Z6812,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3446,Z6856,(R u1 Z14 1)⟩,⟨(R u1 Z825 1),Z4319,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u62 Z1518 62),Z5099,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2295,(R Z5619 u114 114),Z2295,Z2295⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3679,Z7184,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u52 (R u28 Z985 28) 52),Z4454,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z1771,(R Z5247 u100 100),Z1771,Z1771⟩,⟨(R u57 Z2512 57),(R Z5732 u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u65 Z415 65),Z3955,Z7619,(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),Z4596,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1965,Z5378,Z1965,Z1965⟩,⟨(R u119 Z2855 119),Z5958,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨Z629,Z4200,Z629,Z629⟩,⟨Z1322,Z4935,Z1322,Z1322⟩,⟨(R u121 Z2126 121),(R Z5482 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),Z6377,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3503,Z6919,(R u65 Z33 65)⟩,⟨Z879,Z4351,Z879,Z879⟩,⟨(R u127 Z1588 127),(R Z5135 u100 100),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2345 u125 125),Z5645,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z295,Z3735,Z7278,Z295⟩,⟨Z1023,(R (R Z4490 u100 100) u114 114),Z1023,Z1023⟩,⟨Z1820,(R Z5298 u114 114),Z1820,Z1820⟩,⟨(R Z2639 u55 55),Z5769,(R Z2639 u55 55),(R Z2639 u55 55)⟩⟩,⟨⟨(R u76 Z467 76),Z4095,Z7708,(R u76 Z467 76)⟩,⟨Z1196,Z4642,Z1196,Z1196⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z5403 u114 114),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z6046,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R Z677 u46 46),Z4235,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1367,Z4964,Z1367,Z1367⟩,⟨Z2187,(R Z5509 u100 100),Z2187,Z2187⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z6462,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3568,Z7003,(R u65 Z66 65)⟩,⟨(R Z915 u114 114),Z4391,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u1 Z1669 1),Z5188,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2403,(R Z5670 u100 100),Z2403,Z2403⟩⟩,⟨⟨(R u71 Z322 71),Z3782,Z7364,(R u71 Z322 71)⟩,⟨Z1075,Z4524,Z1075,Z1075⟩,⟨Z1836,Z5324,Z1836,Z1836⟩,⟨(R u52 Z2679 52),(R Z5805 u114 114),(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨Z493,Z4128,Z493,Z493⟩,⟨Z1224,(R Z4675 u114 114),Z1224,Z1224⟩,⟨Z2052,Z5433,Z2052,Z2052⟩,⟨(R u57 Z2946 57),Z6114,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z728 u16 16),(R Z4267 u100 100),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R u28 Z1412 28),(R Z4998 u100 100),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2224,Z5557,Z2224,Z2224⟩,⟨Z3335,Z6611,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3609,Z7089,(R Z162 u12 12)⟩,⟨Z966,(R Z4423 u100 100),Z966,Z966⟩,⟨Z1720,Z5215,Z1720,Z1720⟩,⟨Z2454,(R Z5690 u100 100),Z2454,Z2454⟩⟩,⟨⟨(R u7 Z341 7),Z3839,Z7552,(R u7 Z341 7)⟩,⟨Z1105,Z4560,Z1105,Z1105⟩,⟨Z1923,(R Z5352 u100 100),Z1923,Z1923⟩,⟨(R u119 Z2749 119),(R Z5841 u114 114),(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4166 u114 114),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u121 Z1265 121),Z4704,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2082 u100 100),(R Z5451 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6214,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u80 Z794 80),(R Z4291 u114 114),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1484,Z5071,Z1484,Z1484⟩,⟨Z2253,(R Z5590 u100 100),Z2253,Z2253⟩,⟨Z3386,Z6755,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,Z6863,(R u65 Z20 65)⟩,⟨(R u65 Z843 65),Z4328,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1554,(R Z5109 u114 114),Z1554,Z1554⟩,⟨(R Z2318 u46 46),(R Z5626 u114 114),(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨Z268,Z3707,Z7232,Z268⟩,⟨(R u52 Z989 52),Z4460,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1787,(R (R Z5252 u100 100) u114 114),Z1787,Z1787⟩,⟨(R u121 Z2544 121),(R Z5741 u114 114),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4056,Z7660,(R u65 Z424 65)⟩,⟨(R u71 Z1158 71),Z4608,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1972,(R Z5384 u114 114),Z1972,Z1972⟩,⟨(R u127 (R u119 Z2859 119) 127),Z5982,(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨Z641,Z4211,Z641,Z641⟩,⟨(R (R Z1340 u92 92) u94 94),Z4942,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2145,(R Z5488 u114 114),Z2145,Z2145⟩,⟨(R u121 Z3058 121),Z6383,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3521,Z6927,(R u1 Z37 1)⟩,⟨Z888,Z4360,Z888,Z888⟩,⟨(R u127 Z1594 127),Z5150,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2380 126),(R Z5656 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 Z302 7),Z3741,Z7320,(R u7 Z302 7)⟩,⟨Z1046,(R Z4496 u100 100),Z1046,Z1046⟩,⟨(R u52 Z1824 52),Z5308,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2667 52),(R Z5775 u114 114),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z476,Z4103,Z7778,Z476⟩,⟨Z1207,(R Z4651 u114 114),Z1207,Z1207⟩,⟨(R u71 Z2021 71),Z5408,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2920,Z6065,Z2920,Z2920⟩⟩,⟨⟨Z683,Z4246,Z683,Z683⟩,⟨(R Z1391 u92 92),Z4977,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2193,(R Z5522 u100 100),Z2193,Z2193⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6474,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,Z7012,(R u65 Z70 65)⟩,⟨Z938,(R Z4398 u114 114),Z938,Z938⟩,⟨(R u65 Z1694 65),(R Z5196 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2429,(R Z5676 u100 100),Z2429,Z2429⟩⟩,⟨⟨(R u71 Z327 71),Z3801,Z7379,(R u71 Z327 71)⟩,⟨Z1079,Z4535,Z1079,Z1079⟩,⟨Z1879,Z5338,Z1879,Z1879⟩,⟨(R u52 Z2683 52),Z5819,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u76 Z520 76),Z4136,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1228,(R Z4682 u114 114),Z1228,Z1228⟩,⟨Z2058,(R Z5437 u114 114),Z2058,Z2058⟩,⟨(R u121 Z2951 121),Z6138,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4274,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5019,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2237,(R Z5566 u114 114),Z2237,Z2237⟩,⟨Z3353,Z6634,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3615,Z7112,(R Z166 u12 12)⟩,⟨Z970,Z4432,Z970,Z970⟩,⟨Z1729,Z5222,Z1729,Z1729⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z5695 u100 100) u114 114),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z3861,Z7574,(R u71 Z363 71)⟩,⟨Z1114,(R Z4567 u114 114),Z1114,Z1114⟩,⟨Z1931,(R Z5356 u100 100),Z1931,Z1931⟩,⟨(R u119 Z2761 119),(R Z5853 u114 114),(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u76 Z587 76),Z4171,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u121 Z1274 121),Z4715,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2091 57),Z5460,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6247,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 Z798 80),Z4296,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5078,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2264 u12 12),(R Z5594 u100 100),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3415,Z6770,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,Z6870,(R u65 Z25 65)⟩,⟨(R u65 Z851 65),Z4338,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1574,Z5118,Z1574,Z1574⟩,⟨Z2323,Z5633,Z2323,Z2323⟩⟩,⟨⟨Z287,Z3713,Z7258,Z287⟩,⟨Z1002,(R Z4471 u100 100),Z1002,Z1002⟩,⟨Z1805,(R Z5262 u114 114),Z1805,Z1805⟩,⟨(R u121 Z2551 121),Z5754,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z436,Z4068,Z7667,Z436⟩,⟨(R u71 Z1167 71),Z4623,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1976,Z5388,Z1976,Z1976⟩,⟨(R u119 Z2864 119),Z6002,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨Z649,Z4219,Z649,Z649⟩,⟨(R u28 Z1344 28),Z4949,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R Z2161 u46 46),(R Z5494 u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u52 Z3079 52),Z6414,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,Z6965,(R u1 Z41 1)⟩,⟨Z901,Z4370,Z901,Z901⟩,⟨Z1600,Z5163,Z1600,Z1600⟩,⟨(R u126 Z2388 126),(R Z5660 u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 Z310 7),Z3759,Z7334,(R u7 Z310 7)⟩,⟨Z1053,(R Z4503 u100 100),Z1053,Z1053⟩,⟨(R u52 Z1828 52),Z5316,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2671 52),Z5781,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u76 Z480 76),Z4111,Z7799,(R u76 Z480 76)⟩,⟨Z1213,Z4656,Z1213,Z1213⟩,⟨Z2031,Z5413,Z2031,Z2031⟩,⟨(R u57 Z2936 57),Z6077,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z696,Z4255,Z696,Z696⟩,⟨(R u28 Z1396 28),(R Z4985 u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2207,(R (R Z5526 u100 100) u114 114),Z2207,Z2207⟩,⟨(R u127 (R u119 Z3257 119) 127),Z6518,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3586,Z7023,(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,Z4404,Z943,Z943⟩,⟨(R u65 Z1701 65),(R Z5202 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2435 127),(R (R Z5681 u100 100) u114 114),(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 Z331 71),Z3808,Z7495,(R u71 Z331 71)⟩,⟨Z1088,Z4544,Z1088,Z1088⟩,⟨Z1903,Z5343,Z1903,Z1903⟩,⟨(R u52 Z2691 52),(R Z5825 u114 114),(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4142 u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1233,(R Z4687 u114 114),Z1233,Z1233⟩,⟨Z2071,Z5441,Z2071,Z2071⟩,⟨(R u121 Z2956 121),Z6154,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4279,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1458,Z5040,Z1458,Z1458⟩,⟨Z2241,(R Z5574 u114 114),Z2241,Z2241⟩,⟨Z3372,Z6642,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z194,Z3632,Z7141,Z194⟩,⟨(R u52 Z974 52),Z4440,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1756,(R Z5235 u100 100),Z1756,Z1756⟩,⟨(R u80 Z2487 80),(R Z5700 u100 100),(R u80 Z2487 80),(R u80 Z2487 80)⟩⟩,⟨⟨(R u71 Z367 71),Z3874,Z7601,(R u71 Z367 71)⟩,⟨(R Z1123 u94 94),Z4575,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5360 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),(R Z5858 u114 114),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z602,Z4182,Z602,Z602⟩,⟨(R u121 Z1280 121),Z4724,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),(R Z5467 u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3021 57),Z6270,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4302,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R Z1499 u125 125),Z5085,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u76 Z2272 76),Z5604,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3424,Z6800,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3495,Z6895,(R u65 Z29 65)⟩,⟨Z859,(R Z4346 u114 114),Z859,Z859⟩,⟨Z1582,(R Z5128 u100 100),Z1582,Z1582⟩,⟨Z2334,(R Z5638 u114 114),Z2334,Z2334⟩⟩,⟨⟨Z291,Z3722,Z7267,Z291⟩,⟨(R Z1019 u116 116),(R Z4484 u100 100),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R Z1815 u100 100),Z5275,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2585 u54 54),(R Z5762 u114 114),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z459,Z4080,Z7675,Z459⟩,⟨(R u119 (R u71 Z1174 71) 119),Z4631,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u7 Z1990 7),(R Z5397 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u119 Z2869 119) 127),Z6018,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨Z657,Z4227,Z657,Z657⟩,⟨(R u28 Z1349 28),Z4956,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2177,Z5500,Z2177,Z2177⟩,⟨(R (R Z3120 u92 92) u128 128),Z6427,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3546,Z6977,(R u65 Z62 65)⟩,⟨Z911,(R Z4375 u100 100),Z911,Z911⟩,⟨(R u80 Z1640 80),(R Z5180 u114 114),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u126 Z2394 126),(R (R Z5666 u100 100) u114 114),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 Z318 71),Z3763,Z7338,(R u71 Z318 71)⟩,⟨Z1070,(R Z4507 u100 100),Z1070,Z1070⟩,⟨(R u52 Z1832 52),Z5320,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2675 52),Z5800,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z484,Z4116,Z7818,Z484⟩,⟨Z1220,Z4664,Z1220,Z1220⟩,⟨Z2042,(R Z5425 u114 114),Z2042,Z2042⟩,⟨(R u57 Z2940 57),Z6083,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4262,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 Z1403 28),(R Z4993 u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2217,(R Z5536 u114 114),Z2217,Z2217⟩,⟨Z3321,Z6579,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3595,Z7062,(R u71 (R u65 Z125 65) 71)⟩,⟨Z950,Z4414,Z950,Z950⟩,⟨Z1712,Z5209,Z1712,Z1712⟩,⟨(R u127 Z2443 127),(R Z5685 u100 100),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 Z335 7),Z3829,Z7535,(R u7 Z335 7)⟩,⟨(R Z1100 u54 54),Z4554,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1919,Z5347,Z1919,Z1919⟩,⟨(R (R Z2741 u54 54) u55 55),Z5835,(R (R Z2741 u54 54) u55 55),(R (R Z2741 u54 54) u55 55)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4152,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u57 Z1242 57),Z4699,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2078 u100 100),(R Z5446 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2963 121),Z6198,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 Z787 80),Z4284,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1470,(R Z5045 u114 114),Z1470,Z1470⟩,⟨Z2245,Z5584,Z2245,Z2245⟩,⟨Z3378,Z6690,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3671,Z7159,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 (R u28 Z979 28) 52),(R Z4446 u114 114),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5240,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u80 Z2498 80),Z5714,(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨Z387,Z3878,Z7612,Z387⟩,⟨(R Z1128 u94 94),Z4584,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1956,Z5373,Z1956,Z1956⟩,⟨(R Z2821 u114 114),Z5869,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z620,Z4192,Z620,Z620⟩,⟨(R u28 Z1300 28),Z4921,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u121 Z2119 121),Z5474,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3034 57),Z6354,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z811,Z4307,Z811,Z811⟩,⟨(R u62 Z1510 62),(R Z5090 u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u76 Z2281 76),Z5612,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3430,Z6823,Z3430,Z3430⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40170 ok40170)
