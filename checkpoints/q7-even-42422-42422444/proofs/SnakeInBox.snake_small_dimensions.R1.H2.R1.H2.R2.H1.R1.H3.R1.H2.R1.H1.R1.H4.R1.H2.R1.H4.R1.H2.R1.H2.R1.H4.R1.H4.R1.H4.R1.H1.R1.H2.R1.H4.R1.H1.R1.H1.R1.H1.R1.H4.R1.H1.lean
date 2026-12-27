import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s40252 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293455) (lf 8781587004781436207116) (lf 90117)) (node (lf 12013854883) (lf 1116992772206690358) (lf 8560226107782356140102) (lf 12013854883)) (node (lf 15637995657) (lf 9150611967044938924060) (lf 15637995657) (lf 15637995657)) (node (lf 8634112179769926238370) (lf 8855491114249139077204) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 774704907479523466) (lf 3391821) (lf 8560081966206000955414) (lf 774704907479523466)) (node (lf 1417261) (lf 1080987063388209163) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 125355869110316) (lf 7449862223) (lf 7449862223)) (node (lf 132506789404901) (lf 747672312786239496) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 99516339626131) (lf 3219847) (lf 8781623041275036631066) (lf 99516339626131)) (node (lf 33538661720085) (lf 9150359763266782461976) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775720983) (lf 126455917625396) (lf 52232775720983) (lf 52232775720983)) (node (lf 131407344877774) (lf 6125012661583527231496) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10404098780955983101962) (lf 1008892087766876188) (lf 7453376409769309945894) (lf 10404098780955983101962)) (node (lf 12819325087) (lf 6715389547731715719196) (lf 12819325087) (lf 12819325087)) (node (lf 14966939803) (lf 9150611983537613340730) (lf 14966939803) (lf 14966939803)) (node (lf 8121147479) (lf 7674512144379207122956) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1335435) (lf 3490077) (lf 765693303332274196) (lf 1335435)) (node (lf 125355869642914) (lf 1026932871938015243) (lf 8781623070961850581072) (lf 125355869642914)) (node (lf 1044953874766004360) (lf 8412526040109193527340) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 9003074085041039229124) (lf 8634112172065223917654) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1302667) (lf 3539285) (lf 8560199059796312801302) (lf 1302667)) (node (lf 130303739125925) (lf 15301927012) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396644407632502292496) (lf 8633895980591412068404) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 109412288176133265261412394) (lf 1103503963892465676) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 84023517438318590189256710) (lf 128651921014795) (lf 936856480001851424) (lf 84023517438318590189256710)) (node (lf 100617327796375) (lf 8412535036313332006936) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 112162400469046) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507191877809) (lf 8191093033839028895752) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18143888187405) (lf 954857688331354156) (lf 7305703380186586021930) (lf 18143888187405)) (node (lf 14161584323) (lf 8412526031313100505116) (lf 14161584323) (lf 14161584323)) (node (lf 1810637) (lf 9150539935839179931724) (lf 1810637) (lf 1810637)) (node (lf 9445854497302812360920) (lf 7010456379322219577356) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 73735) (lf 3522861) (lf 7674728321559367811092) (lf 73735)) (node (lf 2617548809) (lf 1026937269984591883) (lf 2617548809) (lf 2617548809)) (node (lf 1679437) (lf 8412553061706957799468) (lf 1679437) (lf 1679437)) (node (lf 131407277777123) (lf 8855473106447699329120) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 9731940489) (lf 3539301) (lf 999883785980084250) (lf 9731940489)) (node (lf 4228243499) (lf 15704342539) (lf 4228243499) (lf 4228243499)) (node (lf 16174948497) (lf 8412634130898297126964) (lf 16174948497) (lf 16174948497)) (node (lf 7315742797) (lf 1044926380867649574) (lf 7315742797) (lf 7315742797))) (node (node (lf 7896026205551422750854) (lf 1008889885857349643) (lf 7453232293481722200100) (lf 7896026205551422750854)) (node (lf 8120623129) (lf 8265096191712208519192) (lf 8120623129) (lf 8120623129)) (node (lf 66526426882073) (lf 123157516910646) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007735) (lf 7969786148149640167432) (lf 1007735) (lf 1007735))) (node (node (lf 2214846487) (lf 819754097288069172) (lf 7969885249331675054128) (lf 2214846487)) (node (lf 15369543875) (lf 8412553052910864777244) (lf 15369543875) (lf 15369543875)) (node (lf 1008928926440472734) (lf 9150611993433217990732) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 2105589) (lf 1044912086343483404) (lf 2105589) (lf 2105589)))) (node (node (node (lf 614411) (lf 3309887) (lf 972859988789952534) (lf 614411)) (node (lf 7046832137) (lf 1026938371845161046) (lf 7046832137) (lf 7046832137)) (node (lf 8707854109071898132676) (lf 8634031084182186917932) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8781695141208057757862) (lf 131956697071716) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12013723795) (lf 3441009) (lf 7305793443383040573466) (lf 12013723795)) (node (lf 3959873587) (lf 8264843990133075312664) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632900) (lf 9150548929844295155764) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15906676909) (lf 5682263782215928414216) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214797321) (lf 10201686040) (lf 8560054953404329705510) (lf 2214797321)) (node (lf 102816351084699) (lf 8855446045267516456984) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622493337) (lf 8412670162993851039802) (lf 123709622493337) (lf 123709622493337)) (node (lf 2023603) (lf 8191327221019652587528) (lf 2023603) (lf 2023603))) (node (node (lf 53328528793629) (lf 1080962874132037643) (lf 7674737355146901635140) (lf 53328528793629)) (node (lf 14430036163) (lf 8486457122796149047324) (lf 14430036163) (lf 14430036163)) (node (lf 1153045214430691536) (lf 117661971955796) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3350935) (lf 8560054939110678544396) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3162391) (lf 675621310113693716) (lf 155659)) (node (lf 8338730055520019054755) (lf 918836587893719098) (lf 8560289158177139441734) (lf 8338730055520019054755)) (node (lf 15638143173) (lf 126454307012636) (lf 15638143173) (lf 15638143173)) (node (lf 57731139018789) (lf 131955623329876) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 918828892453707914) (lf 3539277) (lf 8560145016600784257046) (lf 918828892453707914)) (node (lf 24741897609229) (lf 15033491552) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 126455380754476) (lf 16040730831) (lf 16040730831)) (node (lf 16175145191) (lf 1103500665089097736) (lf 16175145191) (lf 16175145191))) (node (node (lf 117108525703317) (lf 3441021) (lf 972868784883023904) (lf 117108525703317)) (node (lf 134152566751380) (lf 7896017195049270280216) (lf 134152566751380) (lf 134152566751380)) (node (lf 103367511432038939215151174) (lf 9150666023434607001652) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856716849) (lf 747672307484590088) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 102814874558611) (lf 1116978478555529244) (lf 8560199068592405823526) (lf 102814874558611)) (node (lf 17248542897) (lf 8412490002516081475612) (lf 17248542897) (lf 17248542897)) (node (lf 122060556288154) (lf 8855491099955487916090) (lf 122060556288154) (lf 122060556288154)) (node (lf 7986667575) (lf 8781316788803793485836) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597603) (lf 3244321) (lf 1044916484389994516) (lf 1597603)) (node (lf 1368103) (lf 1053954472319729740) (lf 8560289168072744091736) (lf 1368103)) (node (lf 12175328513094859710474) (lf 98967589650476) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 9003074085041038983332) (lf 8855491115348650704982) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1695903) (lf 3277151) (lf 8191327228716233981974) (lf 1695903)) (node (lf 130304007577741) (lf 1080990363466727526) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448525) (lf 7527109350565335220276) (lf 14027448525) (lf 14027448525)) (node (lf 131407411962059) (lf 1103490770289606676) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 100615582834835) (lf 810731504870522904) (lf 1071965570347876384) (lf 100615582834835)) (node (lf 135801968320663) (lf 7527109335172172431384) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 8634031089679745056822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419314385) (lf 6494001586253917896712) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 85837127663781805736280084) (lf 1026915282100977708) (lf 7969885246033140170794) (lf 85837127663781805736280084)) (node (lf 15235342531) (lf 9150395794262824747036) (lf 15235342531) (lf 15235342531)) (node (lf 15101304989) (lf 8634040108973627719756) (lf 15101304989) (lf 15101304989)) (node (lf 1153058410180968664) (lf 7969687071156861091852) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 1122439) (lf 3473717) (lf 8560199058696801173524) (lf 1122439)) (node (lf 7046832167) (lf 1053958870366240852) (lf 7046832167) (lf 7046832167)) (node (lf 42336231399437) (lf 102266124582956) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407277777095) (lf 9150639026026098540640) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14026940553) (lf 3457383) (lf 8560036932408750424090) (lf 14026940553)) (node (lf 7449600047) (lf 16107233392) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 112162266251316) (lf 14430150867) (lf 14430150867)) (node (lf 7584194605) (lf 1103509466550960216) (lf 7584194605) (lf 7584194605))) (node (node (lf 1677910037) (lf 1026904287253135384) (lf 8560036937906308562980) (lf 1677910037)) (node (lf 991257) (lf 8855392002071987912728) (lf 991257) (lf 991257)) (node (lf 66526963769369) (lf 125356540198966) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007699) (lf 8560145008904202862600) (lf 1007699) (lf 1007699))) (node (node (lf 4228112411) (lf 954862086109429812) (lf 7674755358550294872112) (lf 4228112411)) (node (lf 14295867589) (lf 9150422815860589019164) (lf 14295867589) (lf 14295867589)) (node (lf 53332689952801) (lf 9150621000632472748108) (lf 53332689952801) (lf 53332689952801)) (node (lf 1941725) (lf 7453223273088327909388) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1663115) (lf 3227973) (lf 6125057705276382412822) (lf 1663115)) (node (lf 58827831877675) (lf 1080981567373705302) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854107422429315212) (lf 8265105209906579554348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1908841) (lf 128658296356966) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 3359091) (lf 7674737332057157451802) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 9150287705672744402968) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530389) (lf 8634085131775761973300) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856929895) (lf 6493920521460625080328) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 84122774184073) (lf 810733698323546123) (lf 7674638259462424887334) (lf 84122774184073)) (node (lf 102816283967642) (lf 8855464059666025971736) (lf 102816283967642) (lf 102816283967642)) (node (lf 16711950553) (lf 9150539925943575281722) (lf 16711950553) (lf 16711950553)) (node (lf 1108019663920054450) (lf 8781695088973470040072) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 87046200935750735069642768) (lf 12080701492) (lf 7969930296323065118788) (lf 87046200935750735069642768)) (node (lf 15503909063) (lf 116558702215196) (lf 15503909063) (lf 15503909063)) (node (lf 7181492323) (lf 8855446078252865290324) (lf 7181492323) (lf 7181492323)) (node (lf 3227913) (lf 8560081960708442816524) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548883) (lf 3326231) (lf 6051225691885624573972) (lf 548883)) (node (lf 6778429477) (lf 1053944574500093963) (lf 8191291228506517274698) (lf 6778429477)) (node (lf 14564335753) (lf 9150666010240467468316) (lf 14564335753) (lf 14564335753)) (node (lf 107598678058756990325784612) (lf 8855446079352376918102) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 385031) (lf 3260753) (lf 7674728322658879438870) (lf 385031)) (node (lf 33538124849165) (lf 1053967664244621323) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966972615) (lf 9150666019036560490540) (lf 14966972615) (lf 14966972615)) (node (lf 16712016101) (lf 1103464381473275916) (lf 16712016101) (lf 16712016101))) (node (node (lf 954848893111279762) (lf 3383707) (lf 882802288551657504) (lf 954848893111279762)) (node (lf 4228309043) (lf 8855247886883911794712) (lf 4228309043) (lf 4228309043)) (node (lf 119311441748119) (lf 8264979114614571089974) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312605488510795824) (lf 999873890375434248) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12550660251) (lf 10470121500) (lf 8560226090190170095654) (lf 12550660251)) (node (lf 17181425840) (lf 9150359765465805717532) (lf 17181425840) (lf 17181425840)) (node (lf 6510321749) (lf 131953878499386) (lf 6510321749) (lf 6510321749)) (node (lf 16577781975) (lf 7231799293808627335180) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 7674584206371291693076) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 13691314252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980291) (lf 8264961094718503436332) (lf 13758980291) (lf 13758980291)) (node (lf 57731273252903) (lf 131955757547606) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731789) (lf 3440993) (lf 738675003700281370) (lf 2214731789)) (node (lf 1062946280693907596) (lf 15436177510) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132506252353743) (lf 8412553066105004310580) (lf 132506252353743) (lf 132506252353743)) (node (lf 1071986469458690250) (lf 765696607303057434) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 118209782161559) (lf 918817895927611416) (lf 999913472794427424) (lf 118209782161559)) (node (lf 1107986125593821334) (lf 7822338305145354944536) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061472918) (lf 8265105215404137693238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445818464107210014928) (lf 7674593206973476683784) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 86322065875085) (lf 1053936877918584843) (lf 8191264189316566958122) (lf 86322065875085)) (node (lf 1613893) (lf 7822239228152575868956) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 8412724216084984234060) (lf 1826911) (lf 1826911)) (node (lf 1007709) (lf 765688905285763084) (lf 1007709) (lf 1007709)))) (node (node (node (lf 1122313) (lf 3359035) (lf 8781623037976501747732) (lf 1122313)) (node (lf 401445) (lf 1117009264881107028) (lf 401445) (lf 401445)) (node (lf 100344827939109294114947084) (lf 8633995055385167888428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407143526599) (lf 136354475212896) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1543675923) (lf 3441003) (lf 7453250302382673575962) (lf 1543675923)) (node (lf 11879686289) (lf 16644104312) (lf 11879686289) (lf 11879686289)) (node (lf 1761491) (lf 8486457135990288580660) (lf 1761491) (lf 1761491)) (node (lf 16175177963) (lf 5682227753418909384712) (lf 16175177963) (lf 16175177963))) (node (node (lf 48930482233367) (lf 1053925885017407512) (lf 8191120070829955956772) (lf 48930482233367)) (node (lf 34638576050203) (lf 8412679151501408124952) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762043093) (lf 9150666024534118629430) (lf 136903762043093) (lf 136903762043093)) (node (lf 679987) (lf 7969885227341442498568) (lf 679987) (lf 679987))) (node (node (lf 6375858207) (lf 1026919677798285323) (lf 8781587024572645507120) (lf 6375858207)) (node (lf 1026937276964839618) (lf 8412634117704157593628) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 12986944727638820388896) (lf 128656551526476) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 2105593) (lf 7305658327697637818380) (lf 2105593) (lf 2105593)))) (node (node (node (lf 80999653353768227677749252) (lf 3260743) (lf 7010510428015306260502) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 1117010364661170262) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 8486511174787770613804) (lf 5436465223) (lf 5436465223)) (node (lf 66528037642343) (lf 9150666053121420951658) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46731190542357) (lf 3506547) (lf 7674755346455666966554) (lf 46731190542357)) (node (lf 12282388627) (lf 6862963498122637312024) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 8486529193584326639668) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192090855) (lf 6124994647185017716744) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 84122707067016) (lf 837755301926486044) (lf 8781442903887011250214) (lf 84122707067016)) (node (lf 4094124061) (lf 126454038577176) (lf 4094124061) (lf 4094124061)) (node (lf 9150593986187843240088) (lf 9150548933142830039098) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 958549) (lf 6051198665889813790732) (lf 958549) (lf 958549))) (node (node (lf 2617548835) (lf 954863185621057590) (lf 8781623064364780814404) (lf 2617548835)) (node (lf 14564253893) (lf 8412724189696705167388) (lf 14564253893) (lf 14564253893)) (node (lf 15772459235) (lf 8634103163766457532500) (lf 15772459235) (lf 15772459235)) (node (lf 3195149) (lf 8560181039900245147660) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3277083) (lf 7305604288900155785236) (lf 1204359)) (node (lf 125905692565667) (lf 12482723851) (lf 8781623067663315697738) (lf 125905692565667)) (node (lf 972891882010476680) (lf 7527082324569524437036) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 125909316706469) (lf 8634103164865969160278) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187979) (lf 3391829) (lf 7969885235038023893014) (lf 1187979)) (node (lf 90673421238059478307602444) (lf 1080989264223535204) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712209) (lf 7896026217641687826484) (lf 1712209) (lf 1712209)) (node (lf 59930564976683) (lf 1103490769752735756) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1237015) (lf 116557292929035) (lf 972874282441244704) (lf 1237015)) (node (lf 3691307031) (lf 7527091320773662916632) (lf 3691307031) (lf 3691307031)) (node (lf 135804250415255) (lf 8265060179407863906358) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192074449) (lf 7231862342004387381256) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18143888236565) (lf 837764098019508268) (lf 8781623047872106397734) (lf 18143888236565)) (node (lf 5033730115) (lf 7527082315773431414812) (lf 5033730115) (lf 5033730115)) (node (lf 6241820701) (lf 8412670172889455689804) (lf 6241820701) (lf 6241820701)) (node (lf 2039929) (lf 8559964867118130970636) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630618117) (lf 3391789) (lf 7453250299084138692628) (lf 4630618117)) (node (lf 1035927981061849222) (lf 1008922873824018516) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509461699) (lf 9150404810258172526636) (lf 129206509461699) (lf 129206509461699)) (node (lf 65427854647335) (lf 8855464099248444571744) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 5435957257) (lf 3391845) (lf 855768595756744730) (lf 5435957257)) (node (lf 3288719399) (lf 1117021359509012586) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353741) (lf 9150422829054728552500) (lf 132506252353741) (lf 132506252353741)) (node (lf 1071985919098699946) (lf 1103509463061299236) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 6715326495144419672198) (lf 954846689523597323) (lf 1044957166320730144) (lf 6715326495144419672198)) (node (lf 3691421721) (lf 8855355973274968883224) (lf 3691421721) (lf 3691421721)) (node (lf 66526426882133) (lf 117659958689846) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445818464106941382832) (lf 8781397851398063046664) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 990878240020267148) (lf 1116987274648551468) (lf 8781623050071129653290) (lf 990878240020267148)) (node (lf 11953868503918561476612) (lf 9150404801462079504412) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101321423) (lf 9150593979034708475980) (lf 15101321423) (lf 15101321423)) (node (lf 893021) (lf 891789696731185164) (lf 893021) (lf 893021)))) (node (node (node (lf 1138699) (lf 3506491) (lf 8781343815899115896854) (lf 1138699)) (node (lf 860197) (lf 14227767307) (lf 860197) (lf 860197)) (node (lf 121510062301387) (lf 7896161321232462676012) (lf 121510062301387) (lf 121510062301387)) (node (lf 135805726941351) (lf 8855491123045232099428) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10403094675) (lf 3285391) (lf 7305703371390492999706) (lf 10403094675)) (node (lf 131953275011216) (lf 6715317487938654404632) (lf 131953275011216) (lf 131953275011216)) (node (lf 1728659) (lf 116560312827956) (lf 1728659) (lf 1728659)) (node (lf 16175177957) (lf 7453115184498247565320) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214797333) (lf 1116976279532273688) (lf 8560081973902582349860) (lf 2214797333)) (node (lf 94905178115550791936065562) (lf 117657945423896) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711885015) (lf 8265060181606887161914) (lf 16711885015) (lf 16711885015)) (node (lf 2007251) (lf 7674755336560062316552) (lf 2007251) (lf 2007251))) (node (node (lf 12819095703) (lf 1053941277911760948) (lf 8781695110963702595632) (lf 12819095703)) (node (lf 12027736550504384708614) (lf 112160655638556) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1013431976714764496) (lf 8412679184486756958292) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162371) (lf 7305676342096147333132) (lf 3162371) (lf 3162371)))) (node (node (node (lf 95118293082253) (lf 3195211) (lf 8560036930209727168534) (lf 95118293082253)) (node (lf 1053936882281627786) (lf 1026943867054456843) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6375989323) (lf 123156845821996) (lf 6375989323) (lf 6375989323)) (node (lf 7584161893) (lf 134700107522068) (lf 7584161893) (lf 7584161893))) (node (node (lf 83417800140907063963435012) (lf 3449251) (lf 8560226083593100328986) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 8264916047727113371672) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 125356405981236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 131957436268774) (lf 7969669054559328321544) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 118757524684936) (lf 954848892238331932) (lf 8560145025396877279270) (lf 118757524684936)) (node (lf 1564735) (lf 9150666008041444212760) (lf 1564735) (lf 1564735)) (node (lf 14832787611) (lf 8634085135074296856634) (lf 14832787611) (lf 14832787611)) (node (lf 2007253) (lf 7010429357724455305228) (lf 2007253) (lf 2007253))) (node (node (lf 11476967587) (lf 1035927978913873974) (lf 8560199086184591867974) (lf 11476967587)) (node (lf 15638077639) (lf 123155772080156) (lf 15638077639) (lf 15638077639)) (node (lf 15504007363) (lf 8634112170965712289876) (lf 15504007363) (lf 15504007363)) (node (lf 3162383) (lf 8781559983183671934988) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155653) (lf 3326223) (lf 8560262104693537964044) (lf 155653)) (node (lf 15235080355) (lf 12214919222) (lf 8781587036667273412678) (lf 15235080355)) (node (lf 14564335813) (lf 125354795368476) (lf 14564335813) (lf 14564335813)) (node (lf 1876069) (lf 9150639019429028773972) (lf 1876069) (lf 1876069))) (node (node (lf 918820095555379338) (lf 3440973) (lf 7305766419586253045782) (lf 918820095555379338)) (node (lf 26941055131685) (lf 1117015861950873696) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 8634112148975479734316) (lf 14027448523) (lf 14027448523)) (node (lf 136904835916005) (lf 1103473177297993736) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 117108525670547) (lf 3375485) (lf 747687700647411744) (lf 117108525670547)) (node (lf 93091568025196665124454420) (lf 94568200896536) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 8855491096656953032756) (lf 48934106488855) (lf 48934106488855)) (node (lf 1974385) (lf 6272586614173472079880) (lf 1974385) (lf 1974385))) (node (node (lf 10404224882845061103626) (lf 1026906483658555403) (lf 8191246172719034187814) (lf 10404224882845061103626)) (node (lf 12819292319) (lf 7527046286976412385308) (lf 12819292319) (lf 12819292319)) (node (lf 14161633435) (lf 125356808634426) (lf 14161633435) (lf 14161633435)) (node (lf 8121147447) (lf 7969660049559096819724) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597579) (lf 3522845) (lf 855765297221861396) (lf 1597579)) (node (lf 125356406513826) (lf 1026932874555457612) (lf 8560289163674697580624) (lf 125356406513826)) (node (lf 1663051) (lf 8486313016404165951532) (lf 1663051) (lf 1663051)) (node (lf 9003074085041039229092) (lf 8855473100950141190230) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1695883) (lf 3359063) (lf 8191291199919214952470) (lf 1695883)) (node (lf 130303739125901) (lf 15301640203) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396716465226540220432) (lf 8855256909476329340980) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 109412288167125515646877738) (lf 1103473178103300116) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 84023517546404981246148614) (lf 702645113813434392) (lf 1071964470836232224) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 8855256894083166552088) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976533143) (lf 7896161326730020814902) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507057856721) (lf 8560027915313891016712) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 33537319477261) (lf 963864884028997643) (lf 8560081977201117233194) (lf 33537319477261)) (node (lf 15235326147) (lf 8486313007608072929308) (lf 15235326147) (lf 15235326147)) (node (lf 1810589) (lf 116561923440716) (lf 1810589) (lf 1810589)) (node (lf 1153058410315284712) (lf 7305604284502109274124) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 188423) (lf 3309873) (lf 7969885233938512265236) (lf 188423)) (node (lf 7046750245) (lf 1035944471588290644) (lf 7046750245) (lf 7046750245)) (node (lf 44535388921925) (lf 8486340038001930223660) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608643271) (lf 9150621011627589025888) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11879456909) (lf 3359079) (lf 1044919782924877850) (lf 11879456909)) (node (lf 7449468971) (lf 15704612970) (lf 7449468971) (lf 7449468971)) (node (lf 8855446076609906966672) (lf 8633995059783214399540) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7315742765) (lf 1103509463195516966) (lf 7315742765) (lf 7315742765))) (node (node (lf 1253401) (lf 1008889888743620632) (lf 7674593222366639472676) (lf 1253401)) (node (lf 434201) (lf 8412670144302153367576) (lf 434201) (lf 434201)) (node (lf 66526963769429) (lf 8486529194683838267446) (lf 66526963769429) (lf 66526963769429)) (node (lf 974947) (lf 8191147077034557440008) (lf 974947) (lf 974947))) (node (node (lf 4228128799) (lf 819754097556504628) (lf 8191246178216592326704) (lf 4228128799)) (node (lf 117111747289283) (lf 8486340029205837201436) (lf 117111747289283) (lf 117111747289283)) (node (lf 1843297) (lf 125358016593996) (lf 1843297) (lf 1843297)) (node (lf 2105581) (lf 1071933684510359564) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1155211) (lf 3350935) (lf 999881586956828694) (lf 1155211)) (node (lf 860169) (lf 1035945571099918422) (lf 860169) (lf 860169)) (node (lf 8117504253868195217548) (lf 8855392013067104190508) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076843046387410583718) (lf 136354743648356) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161207443) (lf 3457393) (lf 7674728324857902694426) (lf 14161207443)) (node (lf 3691405331) (lf 8412417942723020161048) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726248130400632852) (lf 117659824472116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 15906480301) (lf 666607513789169672) (lf 15906480301) (lf 15906480301))) (node (node (lf 48930482233353) (lf 774704900767711243) (lf 8781415882289246978086) (lf 48930482233353)) (node (lf 104466155454634) (lf 9150593950447406153752) (lf 104466155454634) (lf 104466155454634)) (node (lf 16711885013) (lf 8486457139288823463994) (lf 16711885013) (lf 16711885013)) (node (lf 1859795) (lf 8560262102494514708488) (lf 1859795) (lf 1859795))) (node (node (lf 53328528777241) (lf 1116991672695062580) (lf 8781541999571487998020) (lf 53328528777241)) (node (lf 15503777987) (lf 8634031075386093895708) (lf 15503777987) (lf 15503777987)) (node (lf 1859683) (lf 8412724220483030745172) (lf 1859683) (lf 1859683)) (node (lf 3482023) (lf 7305703363693911605260) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286731) (lf 3211543) (lf 6051207677487115059220) (lf 286731)) (node (lf 1351717) (lf 954865384912748602) (lf 8781650087062056714310) (lf 1351717)) (node (lf 14564237449) (lf 8855491083462813499420) (lf 14564237449) (lf 14564237449)) (node (lf 59930162274341) (lf 136353669906516) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 385041) (lf 3178833) (lf 8781505945485701529622) (lf 385041)) (node (lf 33538393350181) (lf 15033171979) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893198023) (lf 8855491092258906521644) (lf 13893198023) (lf 13893198023)) (node (lf 16712016103) (lf 666609718516678668) (lf 16712016103) (lf 16712016103))) (node (node (lf 117110136316053) (lf 3473789) (lf 1044926379994693664) (lf 117110136316053)) (node (lf 1098977826827436180) (lf 8264952076524132401176) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151126) (lf 131953475846196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129454063665) (lf 792708304429383688) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537361555) (lf 1116978478823964700) (lf 8781559997477323096102) (lf 10537361555)) (node (lf 1556656) (lf 8486276978811053899804) (lf 1556656) (lf 1556656)) (node (lf 120960373571738) (lf 9150639005135377612858) (lf 120960373571738) (lf 120960373571738)) (node (lf 16712130791) (lf 675616912067182604) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 873787397950750854) (lf 3277089) (lf 6125057704176870785044) (lf 873787397950750854)) (node (lf 3691372583) (lf 1080976068271767563) (lf 8781650096957661364312) (lf 3691372583)) (node (lf 12175328513094792527882) (lf 6863008545114027376684) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1892455) (lf 9150639020528540401750) (lf 1892455) (lf 1892455))) (node (node (lf 927828394321723526) (lf 3318163) (lf 8560262110191096102934) (lf 927828394321723526)) (node (lf 130303739076749) (lf 1117019160754192486) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178595533) (lf 7822257255745224917044) (lf 132505178595533) (lf 132505178595533)) (node (lf 131407411962027) (lf 1103496267847827476) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 118207768879251) (lf 810731505138958360) (lf 936859778536783904) (lf 118207768879251)) (node (lf 855784546461073558) (lf 8412553050711841521688) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8191327264458147414166) (lf 8855392018564662329398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303419314353) (lf 7010510420318724866056) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 85837127663781805736280076) (lf 1026915279751708683) (lf 8560181056392919564330) (lf 85837127663781805736280076)) (node (lf 14161633475) (lf 98966515908636) (lf 14161633475) (lf 14161633475)) (node (lf 14832804045) (lf 8855401037858544992332) (lf 14832804045) (lf 14832804045)) (node (lf 1007723) (lf 8781343810401557757964) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1237127) (lf 3506485) (lf 8560226080294565445652) (lf 1237127)) (node (lf 319497) (lf 1080980467862077524) (lf 319497) (lf 319497)) (node (lf 44535388872717) (lf 7822338316140471222316) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407277777063) (lf 128657893703776) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14027202705) (lf 3260777) (lf 6494019610548032061466) (lf 14027202705)) (node (lf 1450033) (lf 16107044875) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 7896161325630509187124) (lf 1745107) (lf 1745107)) (node (lf 7315693645) (lf 1044953869060997208) (lf 7315693645) (lf 7315693645))) (node (node (lf 48929945346069) (lf 1035911486239457304) (lf 8781397866791225835556) (lf 48929945346069)) (node (lf 1405189058061565976) (lf 9150539907251877609496) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 12691900407449987498008) (lf 8855473083357955145782) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1007667) (lf 7453367386077380771848) (lf 1007667) (lf 1007667))) (node (node (lf 6375596059) (lf 963869285364187188) (lf 8560199074089963962416) (lf 6375596059)) (node (lf 15369609413) (lf 102265050841116) (lf 15369609413) (lf 15369609413)) (node (lf 53332287299617) (lf 126457528238156) (lf 53332287299617) (lf 53332287299617)) (node (lf 140753864851676) (lf 7969732107153134878732) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 1155085) (lf 3162439) (lf 8560027923010472411158) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1080981565829988363) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898083468) (lf 9150548925446248644652) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129454243941) (lf 9150666050922397696102) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1220629) (lf 3391859) (lf 7969885237237047148570) (lf 1220629)) (node (lf 12148170899) (lf 85772107743256) (lf 12148170899) (lf 12148170899)) (node (lf 121510330785941) (lf 8855446060660679245876) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129856897071) (lf 7969660047360073564168) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 119307280507029) (lf 810733704162213916) (lf 7969786164642314584102) (lf 119307280507029)) (node (lf 855786745484361882) (lf 9150611964845915668504) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272217) (lf 116560715481146) (lf 15101272217) (lf 15101272217)) (node (lf 2007157) (lf 5534689831825006821388) (lf 2007157) (lf 2007157))) (node (node (lf 10625756950164884619280) (lf 12080021515) (lf 8191291225207982391364) (lf 10625756950164884619280)) (node (lf 127008023044291) (lf 8265105201110486532124) (lf 127008023044291) (lf 127008023044291)) (node (lf 6913024067) (lf 9150593983432754987092) (lf 6913024067) (lf 6913024067)) (node (lf 3260681) (lf 8560172032700990390284) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548899) (lf 3162395) (lf 6125012668180596998164) (lf 548899)) (node (lf 6778298373) (lf 1053944576715079738) (lf 8560226109981379395658) (lf 6778298373)) (node (lf 15638077577) (lf 131951865233436) (lf 15638077577) (lf 15638077577)) (node (lf 107598678076771388835266596) (lf 9150593984532266614870) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 385055) (lf 3293521) (lf 8560172038198548529174) (lf 385055)) (node (lf 90673421238059478307651620) (lf 1053967666459263076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040714439) (lf 131952938975276) (lf 16040714439) (lf 16040714439)) (node (lf 16712081641) (lf 1103473177566429196) (lf 16712081641) (lf 16712081641))) (node (node (lf 954862087250813074) (lf 83571943604235) (lf 891809487940616224) (lf 954862087250813074)) (node (lf 3691405335) (lf 9150395792063801491480) (lf 3691405335) (lf 3691405335)) (node (lf 122610110881943) (lf 8412553067204515938358) (lf 122610110881943) (lf 122610110881943)) (node (lf 13577312604388730732592) (lf 1044909887320227848) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12550627475) (lf 810742499986800684) (lf 8781587019075087368230) (lf 12550627475)) (node (lf 2097328) (lf 94568469331996) (lf 2097328) (lf 2097328)) (node (lf 6510321741) (lf 136351925076026) (lf 6510321741) (lf 6510321741)) (node (lf 16577781943) (lf 7305586270103599759372) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630585349) (lf 3408169) (lf 8191093040436098662420) (lf 4630585349)) (node (lf 127005875298467) (lf 13690830859) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206375243971) (lf 8412535047308448284716) (lf 129206375243971) (lf 129206375243971)) (node (lf 61029808365639) (lf 136353804124246) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 3288473613) (lf 3490145) (lf 747682203089240090) (lf 3288473613)) (node (lf 1062944631225090188) (lf 1080992562489983082) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206733) (lf 8486340042399976734772) (lf 15101206733) (lf 15101206733)) (node (lf 1071986469458690218) (lf 909811795379175450) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 100615985488019) (lf 918817891967762443) (lf 1044949469739221024) (lf 100615985488019)) (node (lf 1107989974220062870) (lf 8412634115505134338072) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798001593970114710) (lf 8486466144289054965814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445818464107210014896) (lf 7969741112153366380552) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 86321998758028) (lf 1053936880133685292) (lf 7969930282029413957674) (lf 86321998758028)) (node (lf 55531042021443) (lf 8264961085922410414108) (lf 55531042021443) (lf 55531042021443)) (node (lf 12913153249393488019486) (lf 8486511192379956658252) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 1007677) (lf 792710503452639244) (lf 1007677) (lf 1007677)))) (node (node (node (lf 9739988966106397196292) (lf 3391803) (lf 8781695095570539806740) (lf 9739988966106397196292)) (node (lf 3288637449) (lf 1117009263874179083) (lf 3288637449) (lf 3288637449)) (node (lf 100344827939107644646129676) (lf 8855355984270085161004) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407143526567) (lf 8855473108646722584676) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1812111379) (lf 3457387) (lf 7674611231267590848538) (lf 1812111379)) (node (lf 16174686381) (lf 16643981323) (lf 16174686381) (lf 16174686381)) (node (lf 14430134467) (lf 8634031088580233429044) (lf 14430134467) (lf 14430134467)) (node (lf 15906726117) (lf 630578716770140168) (lf 15906726117) (lf 15906726117))) (node (node (lf 1677910025) (lf 1080947482513244184) (lf 8560054952304818077732) (lf 1677910025)) (node (lf 32439015923739) (lf 8486466127796380549144) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311441764505) (lf 131953610063926) (lf 119311441764505) (lf 119311441764505)) (node (lf 111830139851395718072385586) (lf 8191246156226359771144) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671579287) (lf 1026919680415924276) (lf 8191327243009885143088) (lf 10671579287)) (node (lf 1630279) (lf 8633995046589074866204) (lf 1630279) (lf 1630279)) (node (lf 123710025212113) (lf 9150666036628746534988) (lf 123710025212113) (lf 123710025212113)) (node (lf 17248952545) (lf 7453232280287582666764) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 81000833945388945089052676) (lf 3293511) (lf 7305658333195195957270) (lf 81000833945388945089052676)) (node (lf 129205167038635) (lf 14362402902) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 8634085127377715462188) (lf 6376005711) (lf 6376005711)) (node (lf 7584161895) (lf 131957099724906) (lf 7584161895) (lf 7584161895))) (node (node (lf 46732801155093) (lf 3252619) (lf 8781559990880253329434) (lf 46732801155093)) (node (lf 12550824099) (lf 7527046284777389129752) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406084) (lf 8634103146174271488052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192090831) (lf 6493929528659879837704) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 972861642219094152) (lf 918820090991050763) (lf 7305766428382346068006) (lf 972861642219094152)) (node (lf 4094074925) (lf 8855491081263790243864) (lf 4094074925) (lf 4094074925)) (node (lf 14967087307) (lf 117660227125306) (lf 14967087307) (lf 14967087307)) (node (lf 958517) (lf 6124985642184786214924) (lf 958517) (lf 958517))) (node (node (lf 2885984291) (lf 963870384875814966) (lf 8781695121958818873412) (lf 2885984291)) (node (lf 15637995717) (lf 8486511165991677591580) (lf 15637995717) (lf 15637995717)) (node (lf 15369789635) (lf 8855464092651374805076) (lf 15369789635) (lf 15369789635)) (node (lf 3244301) (lf 8781541968785162420236) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3326235) (lf 8191048004439824875540) (lf 1335431)) (node (lf 125906229436579) (lf 12483387450) (lf 8781695125257353756746) (lf 125906229436579)) (node (lf 1044949476048404616) (lf 7822230229749414133804) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 130307766132901) (lf 8855464093750886432854) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1187975) (lf 3424597) (lf 8191246163922941165590) (lf 1187975)) (node (lf 97318390292645) (lf 1117018060974129252) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192783) (lf 8264961099116549947444) (lf 62128917192783) (lf 62128917192783)) (node (lf 61030076604459) (lf 909804098797781004) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 47832447000599) (lf 117656804573195) (lf 1044931877552914464) (lf 47832447000599)) (node (lf 34638307581975) (lf 7822239225953552613400) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 8412634131997808754742) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192074417) (lf 7453223270889304653832) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 18143888236557) (lf 918828887084204043) (lf 8560289140584953397286) (lf 18143888236557)) (node (lf 5033746499) (lf 7822230220953321111580) (lf 5033746499) (lf 5033746499)) (node (lf 6241755165) (lf 8486457149184428113996) (lf 6241755165) (lf 6241755165)) (node (lf 8121032793) (lf 6051225687487578062860) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 4630683653) (lf 3440941) (lf 8560081965106489327636) (lf 4630683653)) (node (lf 126456052375686) (lf 1008922871206674443) (lf 126456052375686) (lf 126456052375686)) (node (lf 15772278987) (lf 100067101294636) (lf 15772278987) (lf 15772278987)) (node (lf 108203214782563847118798918) (lf 9150612004428334268512) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288604689) (lf 3424613) (lf 891797393312579610) (lf 3288604689)) (node (lf 4228259887) (lf 1117021358502264843) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 102266661453876) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941613) (lf 1044925281758674980) (lf 1941613) (lf 1941613))) (node (node (lf 7895918115861830975622) (lf 954846693215076376) (lf 1071984262045827104) (lf 7895918115861830975622)) (node (lf 8120623157) (lf 9150503878454858579992) (lf 8120623157) (lf 8120623157)) (node (lf 48934106603545) (lf 8412724203990356328502) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445818463007429755056) (lf 6494019600652427411464) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120956816359564) (lf 1116987273641295883) (lf 8560145030894435418160) (lf 120956816359564)) (node (lf 11953940561512599404548) (lf 100066027552796) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101321375) (lf 123158993305676) (lf 15101321375) (lf 15101321375)) (node (lf 892989) (lf 909804095509102604) (lf 892989) (lf 892989)))) (node (node (node (lf 106507) (lf 3522875) (lf 747680004065984534) (lf 106507)) (node (lf 7046733833) (lf 14228217940) (lf 7046733833) (lf 7046733833)) (node (lf 130306155323595) (lf 8265096202707324796972) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407143297191) (lf 9150639028225121796196) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013707411) (lf 3309935) (lf 7674638252865355120666) (lf 12013707411)) (node (lf 1466419) (lf 6862891440528599253016) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 8265105214304626065460) (lf 1744981) (lf 1744981)) (node (lf 16175177933) (lf 7674476113383164837896) (lf 16175177933) (lf 16175177933))) (node (node (lf 48930482233365) (lf 1116976279800709144) (lf 8560262117887677497380) (lf 48930482233365)) (node (lf 105015911276715) (lf 8412724187497681911832) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564384921) (lf 112162668904506) (lf 14564384921) (lf 14564384921)) (node (lf 2007219) (lf 8560199052099731406856) (lf 2007219) (lf 2007219))) (node (node (lf 14966579351) (lf 1053941275965161483) (lf 8560181067388035842110) (lf 14966579351)) (node (lf 12027736550504854511622) (lf 7896161312436369653788) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1153045214564942040) (lf 8634040113371674230868) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195139) (lf 7453250294686092181516) (lf 3195139) (lf 3195139)))) (node (node (node (lf 112710479126669) (lf 3244363) (lf 8781397859094644441110) (lf 112710479126669)) (node (lf 1053944578930204810) (lf 1035951068658057312) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 7449731147) (lf 8634103141776224976940) (lf 7449731147) (lf 7449731147)) (node (lf 8121032805) (lf 1103458883646619656) (lf 8121032805) (lf 8121032805))) (node (node (lf 86321931657363) (lf 3473785) (lf 8781587012478017601562) (lf 86321931657363)) (node (lf 3557187605) (lf 8412490000317058220056) (lf 3557187605) (lf 3557187605)) (node (lf 9003002018649834291348) (lf 8634112153373526245428) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1080995317913796814) (lf 8191029983444245594120) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 118757524668552) (lf 963856091224653852) (lf 7969876236634862157862) (lf 118757524668552)) (node (lf 11732412989545260630046) (lf 131951596797976) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832722075) (lf 8855446063959214129210) (lf 14832722075) (lf 14832722075)) (node (lf 2007221) (lf 7231790286609372577804) (lf 2007221) (lf 2007221))) (node (node (lf 12013838499) (lf 1035927979182309430) (lf 8781560015069509140550) (lf 12013838499)) (node (lf 14027382921) (lf 8486529180390187106332) (lf 14027382921) (lf 14027382921)) (node (lf 15504007331) (lf 8855473099850629562452) (lf 15504007331) (lf 15504007331)) (node (lf 3211535) (lf 7969930265536739541004) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 286725) (lf 3195157) (lf 8781623033578455236620) (lf 286725)) (node (lf 12013887651) (lf 12214255627) (lf 8560262136579375169606) (lf 12013887651)) (node (lf 15638077637) (lf 8855473069064303984668) (lf 15638077637) (lf 15638077637)) (node (lf 59930430971973) (lf 128657088397396) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 918828891648401546) (lf 3457357) (lf 7969849206241004863510) (lf 918828891648401546)) (node (lf 33538393350187) (lf 1117015860944044043) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027448519) (lf 8855473077860397006892) (lf 14027448519) (lf 14027448519)) (node (lf 15638257893) (lf 747672313188892680) (lf 15638257893) (lf 15638257893))) (node (node (lf 117110136283283) (lf 3391869) (lf 765702099425329184) (lf 117110136283283)) (node (lf 99517816152213) (lf 6715425574329711493144) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641470535) (lf 9150639001836842729524) (lf 52232641470535) (lf 52232641470535)) (node (lf 62129856913489) (lf 8559982879317617229832) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 102815008792731) (lf 1053928081825431563) (lf 8560181054193896308774) (lf 102815008792731)) (node (lf 105015911309471) (lf 7822194192156302082076) (lf 105015911309471) (lf 105015911309471)) (node (lf 122060556353738) (lf 9150620990736868098106) (lf 122060556353738) (lf 122060556353738)) (node (lf 7986798679) (lf 8191020978444014092300) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335443) (lf 3178785) (lf 891794094777696276) (lf 1335443)) (node (lf 1026919682631049378) (lf 1035940073810214988) (lf 8781650092559614853200) (lf 1026919682631049378)) (node (lf 12175202411205714526218) (lf 8633886968994110799916) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 9003056068993060733092) (lf 9150621006130030886998) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1302663) (lf 3277145) (lf 8560226081394077073430) (lf 1302663)) (node (lf 97318390243469) (lf 15301959780) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716473473078771728) (lf 9150404814656219037748) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 131407546245347) (lf 1103486372243030036) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 84023517546408279848181766) (lf 774702707851493400) (lf 936857579513495584) (lf 84023517546408279848181766)) (node (lf 135802505322663) (lf 9150404799263056248856) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068439) (lf 8265096208204882935862) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507057856689) (lf 8781388844198808289288) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 51129505521677) (lf 963864887586111532) (lf 7305793452179133595690) (lf 51129505521677)) (node (lf 13624729795) (lf 8633886960198017777692) (lf 13624729795) (lf 13624729795)) (node (lf 15101305045) (lf 8265105227498765598796) (lf 15101305045) (lf 15101305045)) (node (lf 1153058410315284696) (lf 7453178237092054122508) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 319495) (lf 3391797) (lf 8560181044298291658772) (lf 319495)) (node (lf 401447) (lf 1053958870097805396) (lf 401447) (lf 401447)) (node (lf 51132727140427) (lf 8855274919476792344620) (lf 51132727140427) (lf 51132727140427)) (node (lf 128108608643239) (lf 126458870415456) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14026940557) (lf 3408231) (lf 1071941381091754010) (lf 14026940557)) (node (lf 4228243495) (lf 1117024657037197323) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 8855355988668131672116) (lf 1728595) (lf 1728595)) (node (lf 7584194661) (lf 1044926381270302758) (lf 7584194661) (lf 7584194661))) (node (node (lf 18143619768341) (lf 1026904286984699928) (lf 7969741127546529169444) (lf 18143619768341)) (node (lf 991285) (lf 8486457120597125791768) (lf 991285) (lf 991285)) (node (lf 53332287332377) (lf 8634103147273783115830) (lf 53332287332377) (lf 53332287332377)) (node (lf 974931) (lf 8560081958509419560968) (lf 974931) (lf 974931))) (node (node (lf 6375612447) (lf 837768490630152203) (lf 8560181059691454447664) (lf 6375612447)) (node (lf 125907840311491) (lf 8633913981795782049820) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018385) (lf 8634112166567665778764) (lf 53332690018385) (lf 53332690018385)) (node (lf 2105565) (lf 6272631652368769122316) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1269899) (lf 3547567) (lf 1044917583901622294) (lf 1269899)) (node (lf 10920940892388130586632) (lf 1035945571368353878) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 8707800064226900869260) (lf 9150539918246993887276) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9076870068535266164902) (lf 8855491124144743727206) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013756563) (lf 3482023) (lf 8781532969282489057306) (lf 12013756563)) (node (lf 12282405043) (lf 8486204919017992585240) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726246480931749908) (lf 8412724202890844700724) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8855504637150434525356) (lf 6051198663690790535176) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5972959257) (lf 774704907143184412) (lf 7305703377987562766374) (lf 5972959257)) (node (lf 104466155454618) (lf 123155503644696) (lf 104466155454618) (lf 104466155454618)) (node (lf 14564368537) (lf 8634031091878768312378) (lf 14564368537) (lf 14564368537)) (node (lf 1859763) (lf 8781623031379431981064) (lf 1859763) (lf 1859763))) (node (node (lf 53328528777233) (lf 1116991672963498036) (lf 7969903274725300846660) (lf 53328528777233)) (node (lf 14430101703) (lf 8855392004271011168284) (lf 14430101703) (lf 14430101703)) (node (lf 6913040483) (lf 8486511196778003169364) (lf 6913040483) (lf 6913040483)) (node (lf 3514795) (lf 7453277316283856453644) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3227927) (lf 7969669061156398088212) (lf 548875)) (node (lf 3557138469) (lf 963872584167505978) (lf 8781695123058330501190) (lf 3557138469)) (node (lf 15637979273) (lf 9150638988642703196188) (lf 15637979273) (lf 15637979273)) (node (lf 107598678076773038304280644) (lf 8412724221582542372950) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 647185) (lf 3211601) (lf 7305793441184017317910) (lf 647185)) (node (lf 26941055082509) (lf 1035953267681312868) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 9150638997438796218412) (lf 14966972619) (lf 14966972619)) (node (lf 136905372803301) (lf 1103463281961631756) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 117110136348821) (lf 3506557) (lf 1071947978161569824) (lf 117110136348821)) (node (lf 134152566636692) (lf 8412526029114077249560) (lf 134152566636692) (lf 134152566636692)) (node (lf 122610110882003) (lf 136351522422836) (lf 122610110882003) (lf 122610110882003)) (node (lf 13577312605488510992464) (lf 936823494652723208) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12550643867) (lf 10470088732) (lf 7969930279830390702118) (lf 12550643867)) (node (lf 17181425840) (lf 8633850931400998748188) (lf 17181425840) (lf 17181425840)) (node (lf 122059885199514) (lf 128655343566906) (lf 122059885199514) (lf 122059885199514)) (node (lf 16712130775) (lf 6051207673089068548108) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 872488965) (lf 3227943) (lf 6493992585651732906004) (lf 872488965)) (node (lf 6912598055) (lf 1117004866834595916) (lf 8781695132953935151192) (lf 6912598055)) (node (lf 13893214411) (lf 7527091331768779194412) (lf 13893214411) (lf 13893214411)) (node (lf 61029942616135) (lf 128657222615126) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187857) (lf 3342687) (lf 8560289131788860375062) (lf 1187857)) (node (lf 792728653582860428) (lf 15436144742) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206735) (lf 7896044232040197341236) (lf 15101206735) (lf 15101206735)) (node (lf 131407411765419) (lf 1103503964429336596) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 100615985504407) (lf 819738704125280280) (lf 1044946171204288544) (lf 100615985504407)) (node (lf 1107989974220161190) (lf 9150422813661565763608) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061571222) (lf 9150539923744552026166) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132506789224625) (lf 7305658325498614562824) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 85837127663780156267462668) (lf 1026915282369413164) (lf 8781541985277836836906) (lf 85837127663780156267462668)) (node (lf 15235375299) (lf 6863008536317934354460) (lf 15235375299) (lf 15235375299)) (node (lf 14832803997) (lf 9150548943038434689100) (lf 14832803997) (lf 14832803997)) (node (lf 1007675) (lf 738667307118886924) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1368199) (lf 3522869) (lf 8191327227616722354196) (lf 1368199)) (node (lf 860199) (lf 1080980466318344203) (lf 860199) (lf 860199)) (node (lf 51132458639373) (lf 8265060173910305767468) (lf 51132458639373) (lf 51132458639373)) (node (lf 135805324288167) (lf 9150666047623862812768) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 936845489248239752) (lf 3359083) (lf 7231889373497756303386) (lf 936845489248239752)) (node (lf 7583703085) (lf 16107266160) (lf 7583703085) (lf 7583703085)) (node (lf 14295916739) (lf 8265096207105371308084) (lf 14295916739) (lf 14295916739)) (node (lf 7315693613) (lf 1071975466422616152) (lf 7315693613) (lf 7315693613))) (node (node (lf 18143619768329) (lf 1053925884748972056) (lf 7453250307880231714852) (lf 18143619768329)) (node (lf 1531963) (lf 116558433779736) (lf 1531963) (lf 1531963)) (node (lf 123709622509781) (lf 126456051843126) (lf 123709622509781) (lf 123709622509781)) (node (lf 811091) (lf 7674728314962298044424) (lf 811091) (lf 811091))) (node (node (lf 4228112407) (lf 1008905281637974068) (lf 7969930285327948841008) (lf 4228112407)) (node (lf 15369674949) (lf 7822338307344378200092) (lf 15369674949) (lf 15369674949)) (node (lf 12986944728738600517712) (lf 8855491109851092566092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249018097) (lf 8560027917512914272268) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 42334217707533) (lf 3211591) (lf 8781388851895389683734) (lf 42334217707533)) (node (lf 90068884532267570048622602) (lf 1080981567642140758) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 117659287601196) (lf 1695823) (lf 1695823)) (node (lf 66527500755045) (lf 131956831289446) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801122323) (lf 3424627) (lf 8560181047596826542106) (lf 46732801122323)) (node (lf 12550856883) (lf 6641602569237720039448) (lf 12550856883) (lf 12550856883)) (node (lf 121510599237781) (lf 9150593965840568942644) (lf 121510599237781) (lf 121510599237781)) (node (lf 110620845065368920025317422) (lf 8559955857719852957704) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 119307280507017) (lf 819740903148535836) (lf 8191147093527231856678) (lf 119307280507017)) (node (lf 4094124085) (lf 125354526933016) (lf 4094124085) (lf 4094124085)) (node (lf 136904298930329) (lf 8265105217603160948794) (lf 136904298930329) (lf 136904298930329)) (node (lf 991349) (lf 5682263784414951669772) (lf 991349) (lf 991349))) (node (node (lf 10625756950164750401552) (lf 12080734260) (lf 8781587035567761784900) (lf 10625756950164750401552)) (node (lf 8486466157489704943750) (lf 9150548916650155622428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6913024035) (lf 123159530176596) (lf 6913024035) (lf 6913024035)) (node (lf 3326217) (lf 7453376395475658784780) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195163) (lf 6272586620770541846548) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1080966172666970123) (lf 8781587038866296668234) (lf 55528894341157)) (node (lf 15638143113) (lf 136349911810076) (lf 15638143113) (lf 15638143113)) (node (lf 107598678076773038304034852) (lf 123159664394326) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 647215) (lf 3342673) (lf 7453376400973216923670) (lf 647215)) (node (lf 90673421238059478307651596) (lf 1080989263955099748) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040845519) (lf 136350985551916) (lf 16040845519) (lf 16040845519)) (node (lf 1117024664621465828) (lf 765688910721662988) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 954862087519248530) (lf 85770966892555) (lf 909823886718533664) (lf 954862087519248530)) (node (lf 4228309031) (lf 98966247473176) (lf 4228309031) (lf 4228309031)) (node (lf 135804250415303) (lf 102266795671606) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192107217) (lf 6125057697579801018376) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6862900449933387776138) (lf 810742500255236140) (lf 8191327237512327004198) (lf 6862900449933387776138)) (node (lf 1597507) (lf 6715425576528734748700) (lf 1597507) (lf 1597507)) (node (lf 6510321693) (lf 7896161338824648720460) (lf 6510321693) (lf 6510321693)) (node (lf 16577650871) (lf 7453160222693544607756) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1409392645) (lf 3195179) (lf 7969741118750436147220) (lf 1409392645)) (node (lf 100066766635142) (lf 963886877550231636) (lf 100066766635142) (lf 100066766635142)) (node (lf 15772262603) (lf 8633895976193365557292) (lf 15772262603) (lf 15772262603)) (node (lf 56631493189671) (lf 8486529217773582450784) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5435957261) (lf 3514795) (lf 765696601867157530) (lf 5435957261)) (node (lf 1062946280693858444) (lf 1080992560946429963) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174948557) (lf 8633913994989921583156) (lf 16174948557) (lf 16174948557)) (node (lf 1071986469458493610) (lf 909817292937314340) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 118209782145171) (lf 918817896196046872) (lf 1071971067906097184) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 8486421091800106762264) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 8855401025763917086774) (lf 1777753) (lf 1777753)) (node (lf 8892402629997261095088) (lf 8191102041038283653128) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 120956816408724) (lf 1080958476085461003) (lf 8560226092389193351210) (lf 120956816408724)) (node (lf 55531042086981) (lf 8412535038512355262492) (lf 55531042086981) (lf 55531042086981)) (node (lf 12913153249393488019486) (lf 8634085144969901506636) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 958557) (lf 855760899175350284) (lf 958557) (lf 958557)))) (node (node (node (lf 10268844169) (lf 3440955) (lf 7674539171474529533974) (lf 10268844169)) (node (lf 7046832165) (lf 1117009265149542484) (lf 7046832165) (lf 7046832165)) (node (lf 100344827939109294114897932) (lf 9150503889449974857772) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 127008828350631) (lf 9150621013826612281444) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1812127763) (lf 3506539) (lf 7969759136447480545306) (lf 1812127763)) (node (lf 132503030833297) (lf 16644137080) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 8855392017465150701620) (lf 14430134419) (lf 14430134419)) (node (lf 15906726093) (lf 6124949611188743929864) (lf 15906726093) (lf 15906726093))) (node (node (lf 48929945346057) (lf 1080947480969019403) (lf 7453277329477995986980) (lf 48929945346057)) (node (lf 94905178124558541550665770) (lf 8855401009271242670104) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272279) (lf 136351656640566) (lf 15101272279) (lf 15101272279)) (node (lf 2023669) (lf 8560181037701221892104) (lf 2023669) (lf 2023669))) (node (node (lf 12819095707) (lf 1035926879402246196) (lf 8560262124484747264048) (lf 12819095707)) (node (lf 12027664488512300269574) (lf 8855355975473992138780) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 123710025179345) (lf 136353133035596) (lf 123710025179345) (lf 123710025179345)) (node (lf 2105585) (lf 8560036924712169029644) (lf 2105585) (lf 2105585)))) (node (node (node (lf 81000834017446539126980612) (lf 3342663) (lf 7969741119849947774998) (lf 81000834017446539126980612)) (node (lf 129205167022243) (lf 14362001419) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 8855446056262632734764) (lf 7449747535) (lf 7449747535)) (node (lf 8121032807) (lf 136355146301546) (lf 8121032807) (lf 8121032807))) (node (node (lf 46732801187861) (lf 3408249) (lf 7969930273233320935450) (lf 46732801187861)) (node (lf 12550824083) (lf 7822194189957278826520) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406036) (lf 8855464075059188760628) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192058063) (lf 7453160220494521352200) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 118757524684948) (lf 918820095219302428) (lf 7969849215037097885734) (lf 118757524684948)) (node (lf 4094074909) (lf 9150638986443679940632) (lf 4094074909) (lf 4094074909)) (node (lf 14967087259) (lf 8412724206189379584058) (lf 14967087259) (lf 14967087259)) (node (lf 2040053) (lf 6272559594774731063308) (lf 2040053) (lf 2040053))) (node (node (lf 2886000675) (lf 1008906381149601846) (lf 7674755370644922777670) (lf 2886000675)) (node (lf 13356277897) (lf 8855446047466539712540) (lf 13356277897) (lf 13356277897)) (node (lf 15369789603) (lf 9150611997831264501844) (lf 15369789603) (lf 15369789603)) (node (lf 3260685) (lf 7969903243938975268876) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 738671705165398036) (lf 1597575)) (node (lf 125906229502117) (lf 954875276826345483) (lf 8191327260602071187536) (lf 125906229502117)) (node (lf 1044953874094915720) (lf 7896017206044386557996) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 128108474179749) (lf 9150611998930776129622) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1302673) (lf 3473749) (lf 8560181045397803286550) (lf 1302673)) (node (lf 97318390292621) (lf 1117018059967332363) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 8412535051706494795828) (lf 62128917192781) (lf 62128917192781)) (node (lf 109412288176133265261609034) (lf 1103496267310956556) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 47830836371475) (lf 123154362793995) (lf 1071953475719790624) (lf 47830836371475)) (node (lf 105015642841255) (lf 7896026202248525037592) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631447) (lf 8855355989767643299894) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303419363537) (lf 7674584199774221926408) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 15944730714125) (lf 918828891312324652) (lf 8781650069469870669862) (lf 15944730714125)) (node (lf 13356277955) (lf 7896017197248293535772) (lf 13356277955) (lf 13356277955)) (node (lf 1843421) (lf 8634031101774372962380) (lf 1843421) (lf 1843421)) (node (lf 13872496543863466164312) (lf 6125012663782550487052) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 4630814725) (lf 3457325) (lf 7969849205141493235732) (lf 4630814725)) (node (lf 3288653861) (lf 1008922874092453972) (lf 3288653861) (lf 3288653861)) (node (lf 15772246211) (lf 7822257251347178405932) (lf 15772246211) (lf 15772246211)) (node (lf 108203214782563847118798886) (lf 125359358771296) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436088337) (lf 3457381) (lf 936833390257373210) (lf 5436088337)) (node (lf 7449485359) (lf 1117021359777448042) (lf 7449485359) (lf 7449485359)) (node (lf 16175079633) (lf 7822338320538517733428) (lf 16175079633) (lf 16175079633)) (node (lf 7584194667) (lf 972868787232243750) (lf 7584194667) (lf 7584194667))) (node (node (lf 7896026202252887867526) (lf 963853892201398296) (lf 6494001601647080685604) (lf 7896026202252887867526)) (node (lf 450585) (lf 112160387203096) (lf 450585) (lf 450585)) (node (lf 66526963769431) (lf 8634085132875273601078) (lf 66526963769431) (lf 66526963769431)) (node (lf 974965) (lf 8560054936911655288840) (lf 974965) (lf 974965))) (node (node (lf 1302559) (lf 1116987274916986924) (lf 7674728336952530599984) (lf 1302559)) (node (lf 13758931139) (lf 7822257242551085383708) (lf 13758931139) (lf 13758931139)) (node (lf 14967038159) (lf 8634103159368411021388) (lf 14967038159) (lf 14967038159)) (node (lf 761917) (lf 936825693675978764) (lf 761917) (lf 761917)))) (node (node (node (lf 221195) (lf 3162431) (lf 891795194289324054) (lf 221195)) (node (lf 401417) (lf 1008923973335646294) (lf 401417) (lf 401417)) (node (lf 130305886871749) (lf 8412670155297269645356) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076870068535266394310) (lf 128658162139236) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161191059) (lf 3375473) (lf 7969786158045244817434) (lf 14161191059)) (node (lf 3691421747) (lf 7526974227183351070744) (lf 3691421747) (lf 3691421747)) (node (lf 51132995625029) (lf 8412679166894570913844) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175177901) (lf 8559919828922833928200) (lf 16175177901) (lf 16175177901))) (node (node (lf 1677893641) (lf 10201653272) (lf 8781623046772594769956) (lf 1677893641)) (node (lf 105015911276699) (lf 8486511163792654336024) (lf 105015911276699) (lf 105015911276699)) (node (lf 136903762043033) (lf 7896161328929044070458) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023651) (lf 8191291192222633558024) (lf 2023651) (lf 2023651))) (node (node (lf 14966841503) (lf 1053941278180196404) (lf 8560226103384309628990) (lf 14966841503)) (node (lf 98531217821735768159698950) (lf 8265096193911231774748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153045214564942032) (lf 8855401042256591503444) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227907) (lf 7674611223571009454092) (lf 3227907) (lf 3227907)))) (node (node (node (lf 112711552868493) (lf 3342667) (lf 8560054944608236683286) (lf 112711552868493)) (node (lf 8633913990596238000266) (lf 1053965467167572064) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989319) (lf 8855464070661142249516) (lf 6375989319) (lf 6375989319)) (node (lf 8121098345) (lf 1103463281693196296) (lf 8121098345) (lf 8121098345))) (node (node (lf 99516071190675) (lf 3506553) (lf 8191327230915257237530) (lf 99516071190675)) (node (lf 4094074917) (lf 8633850929201975492632) (lf 4094074917) (lf 4094074917)) (node (lf 1761367) (lf 8855473082258443518004) (lf 1761367) (lf 1761367)) (node (lf 131957436268750) (lf 8559964864919107715080) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1269787) (lf 1008892087498440732) (lf 8560172046994641551398) (lf 1269787)) (node (lf 11732412989545260630046) (lf 136349643374616) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967005387) (lf 9150593969139103825978) (lf 14967005387) (lf 14967005387)) (node (lf 2023543) (lf 7305577262904345001996) (lf 2023543) (lf 2023543))) (node (node (lf 15235063971) (lf 1053942377423388726) (lf 7969930297422576746566) (lf 15235063971)) (node (lf 15638143175) (lf 8634103132980131954716) (lf 15638143175) (lf 15638143175)) (node (lf 15772442819) (lf 9150621005030519259220) (lf 15772442819) (lf 15772442819)) (node (lf 3244303) (lf 8191291194421656813580) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 548869) (lf 3227925) (lf 8781695091172493295628) (lf 548869)) (node (lf 15235113123) (lf 12214951990) (lf 8781623065464292442182) (lf 15235113123)) (node (lf 14027366537) (lf 9150620974244193681436) (lf 14027366537) (lf 14027366537)) (node (lf 59930430971941) (lf 9150666041026793046100) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 7527046286980976582794) (lf 3490125) (lf 8191210135125922136086) (lf 7527046286980976582794)) (node (lf 26941055131661) (lf 1117015862219309152) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 9150620983040286703660) (lf 14966989007) (lf 14966989007)) (node (lf 136905372803303) (lf 1103486371437723656) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 99516339658901) (lf 3416479) (lf 792724797103849504) (lf 99516339658901)) (node (lf 134152566751396) (lf 7822230218754297856024) (lf 134152566751396) (lf 134152566751396)) (node (lf 52232641372183) (lf 128654940913716) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129856913457) (lf 738665108095631368) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671595675) (lf 1080949679992307723) (lf 8781541983078813581350) (lf 10671595675)) (node (lf 105015844192414) (lf 8264916049926136627228) (lf 105015844192414) (lf 105015844192414)) (node (lf 122060556353690) (lf 126456320278586) (lf 122060556353690) (lf 122060556353690)) (node (lf 7986798647) (lf 8559955859918876213260) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597587) (lf 3211553) (lf 972858889278324756) (lf 1597587)) (node (lf 125356406571173) (lf 1053954470104891403) (lf 8781695128555888640080) (lf 125356406571173)) (node (lf 99740291179273090748661770) (lf 9150395803058917769260) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9003074083391570215076) (lf 126458199326806) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695879) (lf 3342681) (lf 8781587010278994346006) (lf 1695879)) (node (lf 130304007577765) (lf 1053968765970890854) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716473473078755344) (lf 100067638165556) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 130307900137643) (lf 1103489670777962516) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 84023517546408279781031942) (lf 774702701744422923) (lf 1044943972181000224) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 100065759117336) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 8412670160794827784246) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507057660081) (lf 6272640657369000624136) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 33537050976269) (lf 1008900880973791243) (lf 7674737340853250474026) (lf 33537050976269)) (node (lf 14161600707) (lf 8855247889082935050268) (lf 14161600707) (lf 14161600707)) (node (lf 15101305037) (lf 8412679180088710447180) (lf 15101305037) (lf 15101305037)) (node (lf 1121531563521933528) (lf 7674539165976971395084) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 581639) (lf 3424565) (lf 7674755343157132083220) (lf 581639)) (node (lf 3288653833) (lf 1053958868151468043) (lf 3288653833) (lf 3288653833)) (node (lf 44535388921869) (lf 9150422824656682041388) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726957799) (lf 8855491120846208843872) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 11879456905) (lf 3424615) (lf 6272631660065350516762) (lf 11879456905)) (node (lf 7449468967) (lf 1117024658312331376) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 9150503893848021368884) (lf 5839167571) (lf 5839167571)) (node (lf 7584194637) (lf 909820591472197674) (lf 7584194637) (lf 7584194637))) (node (node (lf 13745439023113) (lf 1026904284635267083) (lf 8191102056431446442020) (lf 13745439023113)) (node (lf 8120606745) (lf 8634031073187070640152) (lf 8120606745) (lf 8120606745)) (node (lf 66526426865689) (lf 8855464076158700388406) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007715) (lf 7453340364479616499720) (lf 1007715) (lf 1007715))) (node (node (lf 2080595991) (lf 837768496066019380) (lf 8781541988576371720240) (lf 2080595991)) (node (lf 125908377182403) (lf 8855274910680699322396) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018337) (lf 8855473095452583051340) (lf 53332690018337) (lf 53332690018337)) (node (lf 2007277) (lf 7231862344203410636812) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1400971) (lf 3178821) (lf 1071939182068498454) (lf 1400971)) (node (lf 1400875) (lf 1053959969877868630) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 116559775957036) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9076870067985174806694) (lf 9150639029324633423974) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161240211) (lf 3506545) (lf 7453376403172240179226) (lf 14161240211)) (node (lf 12550840499) (lf 8633778871607937433624) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726248130400518164) (lf 8486511179185817124916) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1957999) (lf 6124985639985762959368) (lf 1957999) (lf 1957999))) (node (node (lf 5972893705) (lf 810733703893778460) (lf 7453277330577507614758) (lf 5972893705)) (node (lf 104466155389082) (lf 8486529178191163850776) (lf 104466155389082) (lf 104466155389082)) (node (lf 136903762026649) (lf 8855392020763685584954) (lf 136903762026649) (lf 136903762026649)) (node (lf 1728691) (lf 8560289124092278980616) (lf 1728691) (lf 1728691))) (node (node (lf 10625473221738958618640) (lf 12080021511) (lf 8781560013969997512772) (lf 10625473221738958618640)) (node (lf 15503843527) (lf 9150539909450900865052) (lf 15503843527) (lf 15503843527)) (node (lf 7181475939) (lf 8634085149367948017748) (lf 7181475939) (lf 7181475939)) (node (lf 3178761) (lf 7674638245168773726220) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286739) (lf 3277079) (lf 8559964871516177481748) (lf 286739)) (node (lf 6778363941) (lf 1026922976333217803) (lf 7969930299621600002122) (lf 6778363941)) (node (lf 15638143185) (lf 128653330300956) (lf 15638143185) (lf 15638143185)) (node (lf 107598678076773038304280612) (lf 8634085150467459645526) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 385035) (lf 3244369) (lf 7453367393773962166294) (lf 385035)) (node (lf 33538393350157) (lf 1053967666190827620) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040714443) (lf 128654404042796) (lf 16040714443) (lf 16040714443)) (node (lf 16175145189) (lf 666609718919331852) (lf 16175145189) (lf 16175145189))) (node (node (lf 810733705035423890) (lf 3539325) (lf 909820588183601184) (lf 810733705035423890)) (node (lf 1499191) (lf 8633886957998994522136) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 7822257256844736544822) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577312605488510992432) (lf 972852292208558088) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10671579283) (lf 10469212171) (lf 8191291208715307974694) (lf 10671579283)) (node (lf 2097342) (lf 8855211860285916020764) (lf 2097342) (lf 2097342)) (node (lf 1810525) (lf 9150666026733141884986) (lf 1810525) (lf 1810525)) (node (lf 16712130743) (lf 6272568601973985820684) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1409359877) (lf 3260711) (lf 7305649324896429572116) (lf 1409359877)) (node (lf 6912663591) (lf 1117004865827602443) (lf 8781695136252470034526) (lf 6912663591)) (node (lf 129206509478091) (lf 7822239236948668891180) (lf 129206509478091) (lf 129206509478091)) (node (lf 61029942616103) (lf 9150666042126304673878) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1140957193) (lf 3408225) (lf 8781695096670051434518) (lf 1140957193)) (node (lf 1062946280693907620) (lf 15435874315) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16174948559) (lf 8264979113515059462196) (lf 16174948559) (lf 16174948559)) (node (lf 129207851638955) (lf 747680009770287126) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 118208171548823) (lf 819738704393715736) (lf 1071967769371164704) (lf 118208171548823)) (node (lf 1107989974220161174) (lf 102264782405656) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076770979996205891734) (lf 116560447045686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303419117745) (lf 7453232278088559411208) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 85837127663781805736230924) (lf 1035922481624170540) (lf 7674755355251759988778) (lf 85837127663781805736230924)) (node (lf 8338874188302428700867) (lf 7527091322972686172188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832738461) (lf 117661435084876) (lf 14832738461) (lf 14832738461)) (node (lf 1007725) (lf 747674506507845644) (lf 1007725) (lf 1007725)))) (node (node (node (lf 1630343) (lf 3277113) (lf 8560262109091584475156) (lf 1630343)) (node (lf 7046750217) (lf 1080980468130512980) (lf 7046750217) (lf 7046750217)) (node (lf 100344827939109294114947140) (lf 8412634126500250615852) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108608413863) (lf 131956428636256) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1204243) (lf 3391851) (lf 7305676349792728727578) (lf 1204243)) (node (lf 11216124826914795126800) (lf 16643981319) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916691) (lf 8412670159695316156468) (lf 14295916691) (lf 14295916691)) (node (lf 7315497005) (lf 5460866824533992112136) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214797335) (lf 1053925882802143243) (lf 7674611236765148987428) (lf 2214797335)) (node (lf 33539064422427) (lf 8265105198911463276568) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384981) (lf 128655075131446) (lf 14564384981) (lf 14564384981)) (node (lf 811059) (lf 7674737322161552801800) (lf 811059) (lf 811059))) (node (node (lf 6375596055) (lf 1026919680147488820) (lf 8560226095687728234544) (lf 6375596055)) (node (lf 125908377247941) (lf 8265060165114212745244) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600517664) (lf 9150639015030982262860) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 17249018081) (lf 6272640659568023879692) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 42334217805837) (lf 3227975) (lf 6494001593950499291158) (lf 42334217805837)) (node (lf 102815948431523) (lf 1117010364392734806) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 8412724198492798189612) (lf 5436465227) (lf 5436465227)) (node (lf 7047274597) (lf 136354877866086) (lf 7047274597) (lf 7047274597))) (node (node (lf 29139004497941) (lf 3473779) (lf 8781541976481743814682) (lf 29139004497941)) (node (lf 12282388643) (lf 6715389545532692463640) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 123157382692916) (lf 119311307415701) (lf 119311307415701)) (node (lf 13503516619794991923246) (lf 675614713043927048) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 119307280490633) (lf 837755296490422283) (lf 8560081975002093977638) (lf 119307280490633)) (node (lf 4094124077) (lf 8855473066865280729112) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 8412679170193105797178) (lf 16711884953) (lf 16711884953)) (node (lf 958565) (lf 666609712812425228) (lf 958565) (lf 958565))) (node (node (lf 1335331) (lf 918834388602028086) (lf 8560262135479863541828) (lf 1335331)) (node (lf 14027382981) (lf 117658213859356) (lf 14027382981) (lf 14027382981)) (node (lf 15504023779) (lf 8486529211176512684116) (lf 15504023779) (lf 15504023779)) (node (lf 3178765) (lf 7674737324360576057356) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3244315) (lf 7010456383720266088468) (lf 1138823)) (node (lf 99517413499043) (lf 1116994971498381370) (lf 8560262138778398425162) (lf 99517413499043)) (node (lf 1044953874766020804) (lf 6862999537914772619308) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 128108474425509) (lf 8486529212276024311894) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 81605370723245044590002182) (lf 3375445) (lf 7674737329858134196246) (lf 81605370723245044590002182)) (node (lf 90673421238057828838834188) (lf 1080989262411497483) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092566125297862) (lf 7822239241346715402292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1925227) (lf 1103486371706159116) (lf 1925227) (lf 1925227))) (node (node (lf 954862087519273109) (lf 98965106622475) (lf 936845484885409824) (lf 954862087519273109)) (node (lf 4228309015) (lf 6863008534118911098904) (lf 4228309015) (lf 4228309015)) (node (lf 119311441649815) (lf 7822338321638029361206) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192107185) (lf 6493992579054663139336) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1286173) (lf 837764092583575563) (lf 8560262118987189125158) (lf 1286173)) (node (lf 4765294659) (lf 6862999529118679597084) (lf 4765294659) (lf 4765294659)) (node (lf 6241820749) (lf 8265096220299510841420) (lf 6241820749) (lf 6241820749)) (node (lf 1117028512710705334) (lf 7674521151578461880332) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 2483134469) (lf 3375405) (lf 8560036929110215540756) (lf 2483134469)) (node (lf 126455045701766) (lf 963886877818667092) (lf 126455045701766) (lf 126455045701766)) (node (lf 13893198019) (lf 8855256905078282829868) (lf 13893198019) (lf 13893198019)) (node (lf 61029808136231) (lf 8634103170363527299168) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731785) (lf 3375461) (lf 792718200034033690) (lf 2214731785)) (node (lf 3288719403) (lf 1080992562758418538) (lf 3288719403) (lf 3288719403)) (node (lf 14027432081) (lf 8855274923874838855732) (lf 14027432081) (lf 14027432081)) (node (lf 1062978719843958954) (lf 972867687720615972) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 118209782210711) (lf 954846692946640920) (lf 1044953867785797664) (lf 118209782210711)) (node (lf 450613) (lf 8633995044390051610648) (lf 450613) (lf 450613)) (node (lf 53332287348821) (lf 9150548930943806783542) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445818464107209818288) (lf 8560036922513145774088) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 120956816408716) (lf 1080958477897957420) (lf 8560262121186212380714) (lf 120956816408716)) (node (lf 55531042021381) (lf 8633895967397272535068) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101321431) (lf 8855446073854818779212) (lf 15101321431) (lf 15101321431)) (node (lf 958525) (lf 882782497342226444) (lf 958525) (lf 958525)))) (node (node (node (lf 83572548509830) (lf 3473723) (lf 8559982887014198624278) (lf 83572548509830)) (node (lf 303113) (lf 14228185172) (lf 303113) (lf 303113)) (node (lf 114912724082885) (lf 112161729380396) (lf 114912724082885) (lf 114912724082885)) (node (lf 135805726941383) (lf 126459138850916) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10134659219) (lf 3539307) (lf 8560054946807259938842) (lf 10134659219)) (node (lf 16174686353) (lf 6346382606463792283672) (lf 16174686353) (lf 16174686353)) (node (lf 1728707) (lf 9150539922645040398388) (lf 1728707) (lf 1728707)) (node (lf 15906726061) (lf 7231754255613330292744) (lf 15906726061) (lf 15906726061))) (node (node (lf 5972893719) (lf 1080947482781679640) (lf 7969786163542802956324) (lf 5972893719)) (node (lf 94905178124558541550600218) (lf 9150548914451132366872) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136904298930391) (lf 7822338323837052616762) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007267) (lf 8781541966586139164680) (lf 2007267) (lf 2007267))) (node (node (lf 14966579355) (lf 1035926879670681652) (lf 8781623053369664536624) (lf 14966579355)) (node (lf 12027736546106338197510) (lf 9150503880653881835548) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9445746397716005191888) (lf 8265105231896812109908) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 2105569) (lf 8781397853597086302220) (lf 2105569) (lf 2105569)))) (node (node (node (lf 81000834017453136398098442) (lf 3162443) (lf 8191102048734865047574) (lf 81000834017453136398098442)) (node (lf 837764100167843978) (lf 1026943869403299936) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302214727) (lf 9150593961442522431532) (lf 5302214727) (lf 5302214727)) (node (lf 66528037642341) (lf 136355548954736) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 46732801122309) (lf 3424633) (lf 8191291202118238208026) (lf 46732801122309)) (node (lf 6863008549520194945170) (lf 7895981166252251250712) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9002984002601856041108) (lf 9150611980239078457396) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 131407411994831) (lf 7674521149379438624776) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 972861642219094152) (lf 954848891969896476) (lf 8191210143922015158310) (lf 972861642219094152)) (node (lf 4094009373) (lf 128653061865496) (lf 4094009373) (lf 4094009373)) (node (lf 14832787659) (lf 8486511182484352008250) (lf 14832787659) (lf 14832787659)) (node (lf 2007269) (lf 6493920523659648335884) (lf 2007269) (lf 2007269))) (node (node (lf 11208532131) (lf 1026920779659116598) (lf 8191264204709729747014) (lf 11208532131)) (node (lf 14564335815) (lf 9150593952646429409308) (lf 14564335815) (lf 14564335815)) (node (lf 15772475619) (lf 125358553464916) (lf 15772475619) (lf 15772475619)) (node (lf 3326221) (lf 8560199054298754662412) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204363) (lf 3440925) (lf 747678904554356756) (lf 1204363)) (node (lf 98967590576290) (lf 954875280517398604) (lf 8560262142076933308496) (lf 98967590576290)) (node (lf 1044953874766020744) (lf 8264952087519248678956) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 130307497435301) (lf 125358687682646) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1695889) (lf 3490133) (lf 7674755344256643710998) (lf 1695889)) (node (lf 95119232770189) (lf 1117018061242564708) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418129) (lf 8486322028001467220020) (lf 62127843418129) (lf 62127843418129)) (node (lf 109412288176133265261609002) (lf 1103500665357533196) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 84022336846697872777953286) (lf 128652189450247) (lf 909834881834975264) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 8264961083723387158552) (lf 105015642841239) (lf 105015642841239)) (node (lf 118211661586583) (lf 9150503894947532996662) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419363505) (lf 7969732104954111623176) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 33537051025421) (lf 954857684640038923) (lf 8781695105466144456742) (lf 33537051025421)) (node (lf 13624713411) (lf 8264952078723155656732) (lf 13624713411) (lf 13624713411)) (node (lf 1810645) (lf 8855392030659290234956) (lf 1810645) (lf 1810645)) (node (lf 136905775456473) (lf 6272586616372495335436) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1105927) (lf 3506477) (lf 7453367392674450538516) (lf 1105927)) (node (lf 319525) (lf 1026937272333533268) (lf 319525) (lf 319525)) (node (lf 8634004080183119200394) (lf 8264979109117012951084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108203214755541699262988326) (lf 8634112177562782056544) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5436219409) (lf 3506533) (lf 972862187813208090) (lf 5436219409)) (node (lf 3154468903) (lf 15704580202) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 8265060178308352278580) (lf 15101206673) (lf 15101206673)) (node (lf 7315742821) (lf 999890384593862694) (lf 7315742821) (lf 7315742821))) (node (node (lf 7896026205551489900678) (lf 1008889888475185176) (lf 7305658340891777351716) (lf 7896026205551489900678)) (node (lf 991287) (lf 7896161310237346398232) (lf 991287) (lf 991287)) (node (lf 53332287348761) (lf 8855446061760190873654) (lf 53332287348761) (lf 53332287348761)) (node (lf 958563) (lf 7453277314084833198088) (lf 958563) (lf 958563))) (node (node (lf 2214846491) (lf 11543085067) (lf 7674737344151785357360) (lf 2214846491)) (node (lf 14295802051) (lf 8264979100320919928860) (lf 14295802051) (lf 14295802051)) (node (lf 14967038111) (lf 8855464088253328293964) (lf 14967038111) (lf 14967038111)) (node (lf 14020074998952721350716) (lf 972854491231813644) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 352267) (lf 3277119) (lf 936831191234117654) (lf 352267)) (node (lf 860209) (lf 1008923973604081750) (lf 860209) (lf 860209)) (node (lf 112713566560397) (lf 8486457131592242069548) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266394278) (lf 9150666049822886068324) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403111059) (lf 3408241) (lf 8560081968405024210970) (lf 10403111059)) (node (lf 3959857203) (lf 7895909108658213191704) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 8486466143189543338036) (lf 46734814781461) (lf 46734814781461)) (node (lf 15906676941) (lf 5534689829625983565832) (lf 15906676941) (lf 15906676941))) (node (node (lf 5972893717) (lf 10200743947) (lf 8781695104366632828964) (lf 5972893717)) (node (lf 105015911211163) (lf 8634085116382599184408) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 8265096210403906191418) (lf 15101272277) (lf 15101272277)) (node (lf 2023635) (lf 8560226073697495678984) (lf 2023635) (lf 2023635))) (node (node (lf 999903581552459926) (lf 1080962875676033076) (lf 8560262132181328658494) (lf 999903581552459926)) (node (lf 13893165251) (lf 8412670146501176623132) (lf 13893165251) (lf 13893165251)) (node (lf 1153045214564909264) (lf 9150548947436481200212) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3318163) (lf 8191120057635816423436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112711552966797) (lf 3375437) (lf 7674638250666331865110) (lf 112711552966797)) (node (lf 1053944578863022218) (lf 1053965465221333003) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7449731143) (lf 9150611975841031946284) (lf 7449731143) (lf 7449731143)) (node (lf 13282196226605860044900) (lf 1103464381204840456) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 117108257235091) (lf 3187075) (lf 8560262112390119358490) (lf 117108257235091)) (node (lf 3557072917) (lf 8855211858086892765208) (lf 3557072917) (lf 3557072917)) (node (lf 52232775721031) (lf 9150620987438333214772) (lf 52232775721031) (lf 52232775721031)) (node (lf 131957436235982) (lf 693629111553441800) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 85231410240267290920763402) (lf 1008892084880637963) (lf 8781532975879558823974) (lf 85231410240267290920763402)) (node (lf 12819325111) (lf 6641602571436743295004) (lf 12819325111) (lf 12819325111)) (node (lf 14967005339) (lf 123157785346106) (lf 14967005339) (lf 14967005339)) (node (lf 8121147495) (lf 7453151215494289850380) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476983971) (lf 1080963975187660854) (lf 8191291226307494019142) (lf 11476983971)) (node (lf 14564253833) (lf 8855464061865049227292) (lf 14564253833) (lf 14564253833)) (node (lf 15772442787) (lf 126458065109076) (lf 15772442787) (lf 15772442787)) (node (lf 3260687) (lf 8560226075896518934540) (lf 3260687) (lf 3260687)))))))
set_option maxRecDepth 524288 in
private def p40252 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24143df490392061efa478c90b0f7d23be48487be8ea723c43a948e991de1d4a3eec8e90ea500563ee80148fb71f6c00a47d98fb200529b7c35103920b041bd52cd81aa010c966527f80ce49fa945c7cd25151ea63ba87a8a4ab1dd492a52578eea495a044c0630111021603180848c471ddc311430b8ef60c2a11ac04d046910fe034843e8473013411c4237809a08da11dc04d047509fe033827e84ef019c13b427980ce09e291ec067247909f6033827c8f431dd43d044f58ef213d209cc04b027104fe025813e8283012c0a0408380c6020a043c063010d04f6025813c8277012c09d46218eee1882314c7770c5118963bb86248c4f1ddc31344fb8ef213ea27bc77909ed13ce3bc84f289f31de427c43098ef60c22186c77b06191e8e3ba87a28f4f1dd43d3419580ca0652933c77b24cd4db636f87caa6d70a0417c821ea6d317f4015483d91ca20f298bc5590f1a1e8297bc04925ed0df698b837c87db013c1f653678b824d96268858a90c322ac43053638f8a0e3243ec86310f94d8625a8460902723fc409535f81a2051408f535d804e0f429adc1f7044120d61f4852e84db20d413647ff8922199a04bc7ff012d4d662b585e0a6af032c24280aaa6ab032c9a9c48701554b9e973807480af05a402b47fd8082025c02087fca6a31c24251480d897a17823fec2350ffa0c3c406534f90d61f9a3f0c04100c21f8496e534da61207aa9a5c39b264d4d262cd923ea59f032c4374879920221e2437c06701550b5616a80aa8ff3025c967812080a7025c3fc87fd11fe23cc3f3886f00a6001c1ea53478d12198a9a2c323070d4d0e0619341809a02aa99fc5c309494cf61fc865ea67712dc0555339805a01d299bc6e918114b76237804125b94cd602083d6a667025c3fc88ff1116128a998c01b002e09fa997c3f70a594cb61fb8178a657010400380529007200c04b53298082053409053278d3610aa924c5c924914c963f4888ea6471f841ed480d91e62032990c7f9012d4c7e1658390a62f4c5c04b48eb920e23ac3a9531d8082014a98dc0410066014a98cc5c909494c5e3ff885f91b2217a98ac72d05b120be04b882f03d54b1e00a8097258e1f6a989c04b03b6144c09d486991e621a2988c1f9056121d64318874a5cf4b9c04b52c983f2087a3fdc7fb012d05fe1a88097259205fa924c097094a49243fc530f83ee087a986c041015e01c4029930b8fd21fca429c90710a54c269698828a60f225443187f68103018c06182a501014c163df88f5120e2412981c09d014a015a980c6e70ccd4bfe1f485328fcb1f9444f48f791f223da400c801012d22664838898a5fb07541c352fb891202aa97cc0c125c920d604b92c710694bde0608056905b23cc41652f590521fa647987e8a5e705340f352f18086025c967812690a3244442852ef81520e1a3f8c9010fe148fe3a987bf247e23a2976c60f25831d4c96088b6a5d7240441a52e9837e066c04b807325cf1fe447f87eea5cb018c04047e190ea025c3f08802a5c71ff404b52e1812e0f5c3fe92df91e621ba96ec39b07ad4b6e1cd850707b92036406811ea5b3035442152d780d2120c05552d5a59e025a421c843012d4b4e479880ca5a31a2439952cf901a23cc3fe48438ffe49a408f47df812e1c2440082cf859e1f7c421480991fe202240cc8d910314b360e3811ea597012402b481592022052435c8ff10d54b2640a92c792021fea962c1e7257b025c417d2bd1049203e40788d9105d4b0e40488ff0fcd20160f380f9104e240440252c1922223a213dc06704f54afe0cd896490631f7c41848cf920e233a95ec8ff0ff14aee04e8386a57301340fb823491c701340fb82368fc71f8c47152b78052087a95ac0c705b14ace1a48b02a563126423052af8f2a04c4177832ea55b1de41e485ab09e54aae10082030ed11f963f288fca55304c419852a780f611aa422c90710894a9608392a38ef60b9418452a18f1e4a4294fd25d00554a762e78771098e22c444d84e2a537041c3ba82e706114a663498730a52f1de426485530b5a042427a52958ef20b9c0858308a5271e342ac92918fa21e963ba87a491db23b43a9528f903e226e47c889aa51b1dd4343878b0f454a2e3ba86930f414a262d481b6a50f225c451c91111454a161b2836705e609e2423c8f9108d4a0e16b80aaa50300940138600a4fb16bc93e527f840e09e293ec07b036d49ee3c4853f0236142a93cc6d50b4210d423052778eee18843e484f2a4eb07ec0fc8368a4e70da4938c06703f209e2937c049018e015a183c77b060d49b606b810e8f531f3c3d4485d91fe2172935c87124d32364407526785ce0c1a932c0a3014e00aa931c6c524c31dbc30a925f8f7e22ec47c8908a4bb07ec0fe8768a4b7125405552598eba1d8c29652578fa21ea292ac78b0f4d494e06b8110a4a3169c235524f8ad21ea2926c7750f51492e435924991fe222a298c0fd042e00aa295c5310ebe14aa923c4d309aa1d9c3ac8307248b086c015451d8dc6490a286c51d0a1a05d2921c759248316bc3e5523f9222240a91ec1ff04ed48ee47a88b9920e22e291cc293246f1efc41e88e5121548d62d387ca895b12b425f80aaa4671d8c3af82350cc538469198de90a723842919c53d0a863772267c4cd099e00aa918c6c70b26113a3cec76d0f39) (ReplayFast.packedGroup 6 0x19cca4c549ba9362fa2a4ec8ad116d526e1b787bd0f6e1ecc263853717262eec271821d05c2225c60185e50fb9523e2b6948f0f5152663dd87b70f664bb62f292eca9271e2c3b0949306e25264a468c08a9330db468054978ada52562d485daa9271e2c6c354918fa20e3c1c381d90ade05d2a47c5df082605e2a46c1070611522e33d879ca913042c18454878b4a1f2aa42c5a509e5520e3c7868d29031f343d1547f89a2161aa3ec0d9032951ee27987630c4151e626592aca8ef132c27954758fa21f2aa39c6d10f9551c62f085db07264e5c1c7546f91762342a36c7cd0f9551ae36c873aa8d323c43f18712a8cf20e446f5465818a02129fec68d27f9518e3b28626a8c3227c484545f8f1a1e92a2ec59f099613d2a2dc7d70bc1516635f93f4a8af0f2427c5455831a514e1738368a8a3226445c860d0e9a1382a27c4cb09f151363478620a8970b9c18454498d861a8648188c30d41511e3ca8532a88b1e541975443879a13ea406c7d31019510644d84e0a87f23c446686a2a87b132427a543b918620daa1cc55f09e550de1e78626a86b1e54098832ea8671f5ca18c77b0f9550be3e987caa85b17c4358542b8fae0e3aa14c5a1086a1612a13c5a3284b06342c35423879a49daa10c5f50055507e44d84e2a83b1b0c351541b8faa1f2aa0cc49d0d8e1142a0bc5f50be600aaa0ac8c31205504e2658584a8230434185540f821213d2a06c0f50359502e4208296a81319dc3ce54078abe175aa02c2d30725500e428881ca8031ddc3e553ff84e61aca9fec5f10c454fee48182df10a20d62982d3050f394fe61738362a7ef0b7c1ac53f180c2016c9f853f580c2017c9f753f391ee23429f8c49d08a14fbe2f386a2a7db1f5c3e553eb86be4bf29f4c5af24fa02ac9f3c063036d23a62d0858a919318f446488e8a7cb1fc4436490b8086141c485926b024d1fbe01a804301624f8c48088090fdd4f8e0d08070a7c31dec3bb8222a7bf17dc35853dd85760df29edc0b3089200e403a53d98166112401c928ca7af16a40dd53d580660f5c88fd34f26393eee7dd844b223d4f4e2de84d10b094f460e980df03294f3e3718468a79b08841138029021a0f429e5c5f70df91bb6382862d0dd9177e2b585d98bbe1f142ec53c981ca0b9c0ca53c78ed2497401585f304494f1609c81410a2605ea9e1c22704420ba418453c1816a00e42258074900f1b4c4035369832a039c2c240058fe24bac00252118bfe4da28fbd1f708e611f48fa51f7a42211c48fb46518ca2195c3b453bf8b5a1f2a9dec3a9074e1da20bfc05f058205fa9ddc41102e94ee61728306a76f0b649dac7d5071d4ece24883eca763012c0ec80aaa75f00b4225931d275b4c2c03953ab912a12929d4c1db02714e9e36a86b6a74b17c431053a38e360b629d0c41502e91cbe0f388290fd24c72393c72f0e4e1f2a9cfc0af005a4c729cec2c325c54e6e1c080aaa7330c2411147f58fea01c29cbc1dd26a94e560638081054a0b64042838927271b6c920539183ba496a9c7c3890f954e36088811701b60c1a9c5c6ff0dfa4e262fb86b6a70f153c26492aca70b172c2505383872e0f52379c6f301554e0606b81408027004c1eb537f892a1bfa403c5f10d6d03e603880f9100e1fca9bec6d10d6d4dee30b8768a6f30b7c1aa5377889601ca824d049081a40fa7f6cfed0c623fda394c5cb03d11c8e39487230f950aae15587caa6eb497411053098b8e14040f4930902414dce2838126a6e31f0c1c9535fa4ea087a9abc02501c20c2410f534b8c624ce61cb83d6a66b12141f6532981ae04e2993c4bd0e754c8625a873aa6331b543e55317a4be184a002c071000a09aa986c1bf0feb1fd441581e6a5d31b5c15843a187460e843b452e78f9a493296dc88712110cce0a692cc86570cac3b083328ffb01343fe528d80b64b9a927c0b125d11f8623b87e0a46302e4250491188e64c62487c061264d2436030934a921711e496d490780b64c32482c7d5251924060e0935e91ff013c9ab48f983824ca2479c471266923b602d933891cb1dd492746a18f561a82351c7ab0d451a7e3d5869e8d3b1eac34e46118ede1842309c76f0c2501d602d807484d7017c135418180ba06020c1c05d03050f6602383d887af011c1eb407180b601c2213c061084d0f5602383d487bb011c1ee43db808e0f6a118c0450461049e02181268243010c09041238086048a092c0430249047e021811e884b0184212442980c210a2039c05b00e501de02d807691b7127491843038ee60c0a273c77109cd13963b884e489c71dc4271442b80c210aa1aac7ad06a90d663d6835886af1eb41ab44e18ee2138230ac76f0c2918363b7860c8c1f1dbc30748d98eea4c5a02bc04b00ad234e47c88ec918f23e446348bb91f222ea45ac9071209220648388809073241c41c401591e60052403c8f3100d21de47f93208fb323fc3ec486591fe21da42dc86510b52136432884c90832194420482390ca208a459c8b51165227e45a889e910f22d44434821916a2082466c8e511a5232647288c8910b239444248bd91ca22f23eec9110fb9230e48888cc915b2444461486390c622b2453c863114d22564318894915722ac46d48a991b222a2452c8d91149213e46c884e9057236441547db92021f6a3dfc90f0f7d242648687be920b)) (q (ReplayFast.packedGroup 6 0x13c026804b21360c648c1557f8f1e552a7a2c23d1e8955ee117894a935355f4abf4993aaf6264c106821113514a1e285928709c15696370821d2b47518c18349c193820cf419b8928938324b41a189c0ab43013402582e506613c3602580492b423bdc0a78f0cab4305840a9905eab3f1b84314559d8bde198aacdc04d2b36097412b913cab3701340248f2904a23c5293dc4c72b364a1c93d559b81e6526a995c7eb10e24cac1ea55998d5a1abc32e559784fe0bb41b255958b4606eaac9c113021e16b427943b988de110c21283b910d221eaac8c5f70d71563e32788e2ab1b1bdc2fb865cab17027c38052c583864b12ac4d2ab0469561e0e380d5024d56161d68768ab070afc118473987a213bc20f47358e6a1f0c39c53d38b4210b49e944bb89761772ac0c48f0d520eb421f4b0d91e2233434e4ae3961a560457180f317bd560607780f516852c365868ba101e2333aabfc923126e03d4494557daafa259c0798976aafb03c407789c8aaf7083c10689ceaaf3012c09d801f015555de0268237004202aaabacaef00de2b620d7c06f06ee06baab9c77f0f3955c6264956f8f2a1da299ac41d266a1082ab6c563255955ae2f3860caad316a42ee55678f860e42ab2c74d09be184aab1c7c92ac302140db555f886a11a2a9ec5ef2a79557644388beaab70bac082830a91b7164c96d88daaab31ba42f4869caaaf1b8c03f82b0aaab0f0401541af835e4a3c272538980d2019c9c4555381d60c32aa8c8bb11c1553e3398aaaaa9b1e2caa5c7d10f455526016928caa8f018c03395458dc20874159508b8fa2159c3d2507ba1160c5483d5543814601a4033875d0f165482aa0c59901e2542aa9fc215052554f63428620aa571e1c2f4923eaa3754aca8d8ad4aa771a4c3d14f91aa763e5c2218f90aa77111c2249090a2ef1e2c3d15087a10e0c648bb55398fa20e3aa9bc11b20c6058477d5535804208d2a99c2d9072554ae3e8952aaa6352e42e7552f8ab2517aa96c5690f49155e2ab945e9367169c4d9552b814254a61c3838eaa4f227c2704753913e1d4aa92c6d90f95548e2d78466a9d71b3ca7555218d6e1ae436886feaa3f159427a551d8de21ccaa8dc33f140d543e3b2830693671b6ca8749ad80d2019c36586c1135a201c4d95519917a2122a8bc06300ce0b4ca82543d8f2220d22a6c5a50a9a50f2a8ad01d03363dc2a89c7bf104606b2a88c20d041e274aa87c06900c612e423350218bce183a80ac067202a543c0cd819d2041543e80a806300ce3dd40cc8fb0a9d701a403386c30d9a53aaa86c6790c1d542603480650b3e5422a85c4c70a76138a450c84d11415426265858aaa0f19043b455058dba0ac285ac8cd10ad4056031806700ca3e7c85a81a12029540e466869eaa03505434f54e58f5a0dbca725023a04602841c390b8a9d728a44038a22956f1eb445a49b7936e2adc36489b2936f1af436189b6a1731f141c74fb580420882549ca930d8a1afc55b4a9395261af454c4fa19f6a3e82811c0a1003e4c2c0a04fb5a9d6408c0ce8fb49f433e8485c53658d8e2422985c06900ca4d92476c02d263a4c2c47654ff8f9206daa7ec06300ca4a22a7dc7e509c553e60318065036553de04c82d8a9eb1f8c47854f3a83e23baa78d46109c153be3b6879d11ea53b645c88b50e8e183a80bc78d0aba4a427d0d01703423e82a75c19903363de2a74c19d1f7d539e0ff8236a5874b0c08f54e58d8609a4481885106a9081610282070ed1538e3b4820706d1538606584c2a9bf18dc1ed54dd81aa1fe2a6dc43f0b4251faa6cc5c50b69535e061829d010953560ea835f032911762d3845d0f95534e14d94d183f209daa67c0272966133c08854cda99a3d14125916ea99b097c122825d1e6d532e36294a0a97f012ca5f54c989a25092a63c5e70c25531643780ab00ca0da2a61c44708863dea88fd11f07a953067c181551ed552fe027852aa97b196c11c54bb8d36109aa5cc8b3121152de36a86b2a96b034406a8f6c8ff3010c3fc54b38bf252c63c98768a95f027c37e54ad85a21b8c03e82b0a957074c06f8140a5ab070496a812485530aa4a54c0c3010952961bf82ed06c5528e2d7807f0375527e2b585daa923524433e867919ed5246684867b19e935be6b7878f2921525ea4f83929adf35bca49c56f24ad523e65d8373189135bea5287d1071e1e3c1c381dd292e0424a478d6f292603ac3c686930d2235cc6bf8d6b1976360c10894a2a94b523ca5294a786ea2f2aa52d48f1ade32ea3d4c56d0f51523e6b7837106da523c0848baaa8e31694a38549fa72e1782a47cd6f06da0dc45d594931ade1f441b680eb0f1e0e3c1c381dd292e329c1b6836f18520b843e8878d19c61df466c948f0bd21d5468386d72933168c3e5548f8f7a1edc3d984c70fba225ca4d8ceea53b1ef429b929c9adf52641bb837118921e34a49810b0ec20c1c3e8949906e2523c6b5820b043a0e4c07587bb05a6528c6b7866f293e5282a51c7bd0f76526c6c88d83113a19e445e94a0a0eb0c5c83a54a18bca183aa4fc7bd117e227c6b9949b898e14dc271548f8f1e52641b887d1071e0e1c0ee81d9291e35faa4cc7d10ec20c1c105810b291a524c075878f0f1a1df41c78393070e07740ec948f17960dbc5f7949b17ba2ecc5c384c705c208741698bf117ea) (q (ReplayFast.packedGroup 6 0x560a6b9cbef06e235caae7c3b5298d53a6a7495cf0d8e1b146de55cfa9d239643658dcca9d31af436086bf1b7d42fe1ba8377184d3d4e7a994e9217d05260ae8ef902923baa76fc5a509e9057e3c287811cdd055e0ae815702be3b7aae6c7930bde1972ae5c369053649caae4c5cb0949571e0608082ab8b035c0b48110ab872e0c5c483b5170956fe14d861d2b7b07e411055bb8996161aadcc1d728f956de2fd802aab5b2c9c58a833b16f9569e3ea8736aaf70e642218424aa630da41c354db8d5a536aa6ec1ff04f100f601e8609077552e636a85fd08661ac2963d2c716fe08445c452c7841a083c5d0529d8b521f4c546528780d2012c194832125561da41d6802aa49f199432e83290f220502917c75d0eae1d8c904d2ab046d463e02e80d5038e4b1a851c53b0a7e15046f54a5d8d96183251aca5d147214f451a4a5d8a8614e452e509b8b5613e282dd4b90ba13ea60d087f581621fd27acc05b00c23f4a7a9c1a103323ea27a2c50712793bfe0e78ee18a0e048276dc5a108cd3b4e3f880709da30a7c9724e858f2a0cd2740c76309f12aa6027804b0ec61d7429947e58fca1382546c6dd0f9529ee0a881c103d5298e7ac84491db5298643892df24d24b8c004812093f3179c35f860e92a717bc311494b8ec61d74297493f9e8a3cda49bc77b248124c615e805d249d24962f2860c8ccb19943ae86609227244c85d819d1f71244e0d081991f45228e21a86b08dd71b8c03f846a8b9f029c00e81548a13071ca6e449b89363b8c767819b1dc1126e24d8ed3033a3bfa24dc1a103323b420aac6db0da210fa017c1550ac614243e88155005e55fc3d1878b2b761bacad385cf09351bae2b7892c8b9f013412582632335142e36c862089370134024909b1e6900be28487d102aa428c01780eb0cd214d43ba80190ab215bc34986910d1624f449f8937129604444a98945098e164424e84e31262227492088bd0dc6532c1078924805f19a428481550a6a0134024802f0ab215bc34986910d1624f449f89371296254c4a284c70b22179436284e3113a22f4a65860d007a126c4fc8ee6805f0554530802f0ade126e284824b126e24fc0aa90a30b22244c05c86690a6a00fc2ac86930d221a2c98e893d12a625144a587e7098e095c24d85e50f0a532c45b88bf114622b4459850b0c7a173c37581c110ed29860aa80a7014a013402485590ade1a4434589f90b823cd24fcc509014e0294024801b2af608fcad585c114c127d62d094308a1305542ac850893e7012c024922e8a1300640a185092b5627cc08980a7014a1704025815d241127ce2b181548a1305542b18a6313e61a440aa86690a6a1564349868b2b7a56fc55484c7151a1b1419e89f90f0a091411f94cb116e22e445188df0a1218dc38749f382aa15644f94073a7ca01ca4f9c15514c614d4026804b00921a4c3488a7b1de23a047428149029e0cf44fa89f313e227dc4ff929d0b221b14a984a7b809a012c0a9816120b5298e3e881552146126402780492afe15642b1841b0762055429a804b0f461df43c595bb1ea656b484d8a630c62054c8564a6393f2290c53d8a630b22131c08d9286a137012c0248efb1ece0c648c74f53809e012c0248f5302a6426aad8c2232b5f1b843e551838f1a552a0aad5af02a942a626384e082ab055402680491ec2092c8ca4155809e01340aa95ab0fa21e94a2f90a92b5e1e2cada893d2af656c4adc8503230556d6025804902f156ae3c795a082ab012c024817902a929861118f2082ab4a848518499009e0124530878d0f16107c0aa90a92af5298695087d10f422984ada868b2b6e56acade4aa993fe08bc55453d5872e4f52ad5c78d2b812a364fb822f151944fe11e82411e8141a605380a5009e012cad585c094c3013c02595ab02ab013c026804b00361a44111815514c224a44a2821120d2140c89f4a618036088c026804b0a7e27d44e68a770236084483441558036088c026804b009224f44e58a6104223c540aa9068ab83013c02584c90a5d56d6345957b2b6a1514adfca43045e27c2adec9f3045e298aaddc0a7014a1e342e055b9809a012c83b95b7049e1a2c85655b7aaf614fcadac9f5045e29eaabdd57b125956c6027804b00923d8477d85031ea54f2e33193cb0cc9428e851804f009a012c02495af0a5656c47b08efb1e6a3d4c18c8503254227caad9c25d22d956c685195af0096013c295804d049646548c190770a0629caad7c0a7014a013c02585c10f1a56ae268852ea15356ac05380a50096054c0b390a90fa2517c2e055ab814e029402580490fa2517c2e08f6102ae3beaad4c1571ddd48be0ae922f02b254de0a78edea45f012c0ae804920133bbc0a48ee282bb05840ae81532011203e118880f024d482602580491df6053c788518f8c6227e2851d22f0f9a56ac05280a70ab21704ad690a3009e55fcad49537231e48243908392aa6f029405385c100960124a9b522fab56029405385590b82428c0258049245e55fcad4953793f254dc531527b8b2249eaad6c04d0096012479a815320ed48be053804f009a18ac37f92092336460c316919ca41348bc904862f241548be3188637245d463e027804d244647fc318918ea147012c024840f2146054c7ae55ab8ade2572ad4c0a7009e01343c587a30cc619943e693caab4f) (ReplayFast.packedGroup 6 0x1eac35d806100be1c9433282a293771eac030805f0e6a1a24151caaf2be60a8a444c66511862abc151c5e90d4501e64f583010cc2220c3d587730d7601e41518889132f26d41b98a2e9113222406287c90f861774061888305461aec030805b00be1b644cb91b1235e443c2e489a722ee29e24d8d3f5042a289a4cbd4dd04f207e4562488985463ac2155c18d0b110a8e3e487c70f86018402f86e10dba0aac1518a970422453203cc9eb0602198444188d908821f2435d805d00be3acc04f80c5087e00a41cf83ab0b0e01e44a78089157606c44cb84f9137627ac46c844101122aec4cb86d9044a222203cc7730dba01e44c3837513613ace46c8441124e02124ddc9b5142a26ec16f885706b12aee3e48a91831a28ee2c3876706d1222646c87c90f861aec02f86d91112283c8a8914f0bba44142e48a79076a28ea507c211041a26aa444c05d00c2016c02f8453219a21fc444818d10a221045298a0e924f1b74565488391b21f2435d806100b6017c55a88830db20dcc4934a5380ba017c9fb499f8f921f0ca03494f813e09e4014843e8cc30c044f588d90f921aec030805b00be267c3308ab511061b64493ca91042a0a5c41f888708a60ec41da8a47099613cc2b28563129d19864f58301133e236422087730d76018402d805f0f5626c455d86611fb6294c10580890f7e502c4934a5380be01848a6805b1fb61dcc46c89b108820224030805f00ba434402d8fdb03620bfc81c4661957627ac1808a530ee6267c4d8806100b65374330827903f22b1439280c31fee3d641218fc8958b018402d8eb301822b12330c9eb0ee60c044cf89b129ba2aec52986d91d6219841138ec68cc3017402d80611f4a075ca6e8f590e4a1c5c7fb8ff904f218bc00d8207155e21bc24886609d8f016c0308eb39f923d6411e8fe49d6323642208084958b01845628eb11e36091c8aa4eb1847a090479f4ac5a282459c1298f2e957727ac1808a530db21dcc46c899f1362110402e805b00be123421f80290b02089413c8f9f218e021415480c12196094c7814a9d8c6e199c5574a538ee6267c4d887ab0d7626d4517c8f11377016c02f883d041a0a5a4d8c7ab0d761b8436e8a97282a4fd24cfc37506e6220c49389870dba258a493c8d90f921aec030805b136226d436c89ab27ea2354443845307620ed44cf84cb09f2042427989270ac60d1c4dd49b191b21f2435d806100b61b8436e8a9727ea2354443845307620ed452684cb09f2042427989550ac60d1c5624883956a1b744d8430193d60c044414939893a1732441ca2f158106ae3df882303550c064f5830114a624e455d87ad0dae28bc46c84410f86018402d805f0b023ac47638e9b1106021c54e80c3150b0d7c1c84a538dae0dcc4df493993d61dcc35d92db11071aec3e187c913d62364369805b00c2114c51793f1150a114424c8eb326b21784441856912720d1c5294eb380c2016c35d88d908a2126451793f1150a1f243e195fe9d63063450c4abb80ba018402f8eb30d4e3ac254ec889110a210455d4883876a220a180c9eb145e0c045428a2f0d7623649f8888910822a7436b8ac0953b1aec4df837315392aee35d956515761b5c50855658ee61eb41b688f095772aec4cbc36d06e6265a55dc7730d7623c43d68a110da6283a54ecac10da6016c02f89bf128e2a8a507c05b00be283c4a3899694830dd41b98962860327ac3e487c30602176a4a3c215052d0c06517855f14820c0444186d30ad215ac4a748838ad215ac54e8347128d0c0629a88d90ee61aec030805b076a114c44188851176226c27384e10e92559418088f0948323643e487c30d76018402d805f148e1b5c369899f14820dcc10a8297107e221c22884990bb9253e55d8347129d2a1646c87c90d76018402d805f14fe1b5c36989a714f20dcc10a8297107e221c22983b1076a28ec26584f32be215945428347128128be35d88d9145e26fc37095f927ea2a8aafcc8d90d7628bc4df86e100c2016c46888d51176221c9f8845308a2126435d95f914f2179ca8655f98f921f0cafc83b514b257fe2af85e0abfb0634add55f9937e1b8455155f38ee65052af8c56914f20ed42b18a3a945f1eac3b9806100be0dcca24806100b6017c91b82950e1223c4442845091b3236436f8a3291b32a8c35d805b00be2364517899b0db61b5455a89b522ef4fd410a8373144f502c46b499b945e1aec02d805f1456266c368821506e6289c14b943b27e928be36e86e31455236635d8a2f11b21b5c3718a2727ea179c46888bb2a1928be3b986bb00b6017c10a8373052e2104af886bb00be016c10a8373052e20dc46193f5107622ec3e1860f0cd219ac33b8aaf22ee2aec36a8a2e91b31dcc3e186bb13361b544d887ab27ea179c46888cd1176226c46c89bb0cee57ca4d1c2ed06592366afb899f2bf223644d195fb124e15bc92655fb81e6542aa86c2112a1957e633482110c1d57de265956cabeb0b2c1c955f391e20bf430755f18e8e1efaaf7c54f09e557b633487a2abd7237c38755e98ab614aaaf3c66f041e1b34a5055e5804a088a029c0530002003488f55e383ee08e2af0c6c50c19577e47e9572abbb1d9433155db8be21b4c31155d98ece0cc2aebc2e706c90f661cb83d8abab04fc9c0817aaba7031404355d1891e1ab437d558383ea)))) (q (q (ReplayFast.packedGroup 6 0x1a8a3e0c5830f8125b64b6915517811f965e28bfd17fe302a3e0c0691d0e4c849e884230f821d843be87e515724b6e1b694a695731f443ea87711cfe4f441d8817d04ce4b6c995932f0f56459c57184e7113e24244b686bd1572078c5b4532f868a362e6c58a9522a94cae0ba840b02e14b6e3b885350a8615140ba8b6b22ce2dd23f2c7d10faa3a5c1d88267207234342a1949125b61e743a687e49d57088c15a47c18f823a624a2c5a108d610c4133819304de3aac2d0846b0796251255cc0f509ce4a3c0d449fd95720cec4fe494584de064c2188069084639fc015826713d225144a6c3751319251602580490ee227cc0b8894d22ce2512669cccf19a646c63b791669d5701a421183cb005628fe4e48a4512ee28fc3b98ea186ea459a0a3c1471d412ed619d8bb49d4f0b4c1c64ea180d210b474ece8726420e3a748c40f1d213a66102827e9d2f07fc13f4533a65e14ca749c89f132d3a461fb86649d0f027413f802503293a0e19d8d289cff036408a4b3f8a7a2cfa73ec77323612ffe362915493972f9c19d8bb0828f45042c185a10862099c034828103260d841af826f0f96051c015496d8d7a1afc5ff41478eaa1dd42118441009601340278115066a14cc0a3845713d23a0c027804d009200fc3ba89cb03a203d44c4833b12d907467568ea51d4e3a8c7548e7d03a200e4162847d015e4a324e5c04d00963a5c7468e911d2603d418d896c828f013c026804b009200fc3ba844108d60ec44e581471cf655f473f80f51d07294419d89f09cff01340258049120e25b47438e83063639fa73dcead1d563a947518e7d08e602d40e882c52a91051e74b8e7b1d1a3a6474e8ea11d223a4c0e88147017211f40688507058a1fe24e5c7770eea27244e78fe519c227644e585e70d46131c984d44111a14506216807d228138e635e86bf1c7129f66578ce5173e44149848ce894ef06440554a3994ee29f44e6897d14721afc3d58ab2a64f1af49934bbd86da0dd45de53278ee645546b55321a9aa075400c80aa9be71af435f8df29be31dcc7008d651be21b148d75315999e2e6c6558cd3220a4c263b786bf0bce0dc4a1f51678f561afc8b352dba20a1dc46868543229a1e7447a88cf116a1a8c868527f97920cec5d651b1a2aa2f2a8d7c36d22a945de8aa8d8ca2cf179ca1f51558f5a4fea559c77106ea03d4a894a959ce21b1472d4a8f951e1af435f8a94951f2a3c3628ab2a283450400c818f10dd45463c18ca6a29f1a8c3a785e706b232c28a6c7830efa0cd46535141853a53541c5510f99620dc45d051058f5a1eac65a4ce18a8614dc67046a18f561a82868ccb506e22e92866cba906e232e2865c7ab1a0d40e681c8cf30d7a33d281cc6c50d7e340a7f2c9cf0d7e27620d7c599035d3f7e0ed93c49fbb0714984417f839205fa7e4c48f29b53ec605c932a87730e641dc4f5988e65362485c1cf12151bb623f86ec8fc302e43f04f3f8d8a543278dc6bf2b9d3c0e0e581829d8f1684aaf4eb58ef255c2759c47f29bd3ac605a93769d37032c98a4e95806a4f8a562c6c727e12a763e9932694a71b6c9904a41816a4eba488c0bd1221243e23d890e921b11dc4864907805a241a517c5a528710aae2d182aa944f167cafe4a2188de55ea375c5af0dd5283e3ea940493771afca6349b183b24d124d6c6bd2ab1266e33594ca932f1644a4d49838b465322493c6d927f92406021890091cb1f3c47248d986da294a444c6d32859220e322922e8aaf1f3c2ab487f8d9e26b23e3c7ad14351c8e355927e8e2b016c02f898512c626c44c146a78db21b6c381899b14410a8e36e86d10db60a8c180c94f010901e64f587730d76018402d805f060201e436886d70da626d454b8373042a0a5c42086a70e2a3a6c3df47158d4e01e436883010da62a5c4f588d900b6018435d805f0dae26d41b98215052e20dc4288a53142a110402e871521a2063404447158d4e01e436883010da62a5c4f5805b00c21aec02f86d7136a0dcc10a8297106e21445298a1510821dcc13a82251d6a1efa353c0790da20c043698a9713d6016c35d805f0dae26d41b98215052e21043b986a70e2a3a543df471580f21a9c36883010da62a5c4f5805b0d76017c36b89b506e6085414b883710a2294c50a805d0e2a1604863927504491c5602d86bb11b2017c4da8373052e20dc4288a53142a1104151cabb011101e618089eb0ee61aec44187ab00f20a8c38a899700b6017c0308fdb0dc20a8454b82111f911c5603c82a300b6018436e86d913d61c541138fc88e2b1b6436e8a0e854727ac18088830f561dcc35d89270546265a330c43f09960e7c27c42a38db227ac1808661124e01e446c84410f921f0c02d805f05461c8c3e384830e2a016c02f8fdd1fbe3ec42ee85c9134e085453c47c780f2017c02d87c913d6236422086610602249c15187230db210fc01487c68e47017402d94dd0e46123c245827904f6081c0c685871f3a3eac7d1875f15391c8e21f80290756509413e42a393d60c044938a41054601e402d805f13d60c0449386d9044e1c8a3e3c2250e47283c7e24715844e3f12151c9eb0602249c44188d908821f243e386bb00c2016c02f94dd0546126438a87230906114421f887f074a2222151c9eb0602249c44194dd11b2110413c8029087e123c24586bb1376) (q (ReplayFast.packedGroup 6 0x3bae1e5953c9d4f1d442714ea18cee1c3a74ec37518293a1e24786fc9cfb0dd45f4498d8f561dcc1ba80f5131a25b447785430e9a507a73dc375181138e62f4896c9be7011c9464df185360e4a6c5c385065d36263c5865c9943328420b4d0581ea03cc5754d0380560bd467dc4d50ed1326e19f8c9a928b179c4a2860c996f035c1984cb589aa04d4a234ca1883615bc9654c13817e4cca5ffc77528d92f163e985dc977f1f54753403f94fa00fa5d3d5d502f129f653e842d00d22e9a5dec36d27ed2e9e998807f0b4206dc0c3827f015607e416882b4957f1dd4a3a4a7d80fe1684525c18d036d28e63ea838c928b51bc35141d1831a161c3ac941a807f168401f85870ec612ec0e88cd90ee62ef44a249778dd237fa4a2c267084625144bb8e0483a300fc25d85a10b0e1d8c3ac947f084628e453e8a4b128a099c9f692db03a129f652587710b42099c21193ed0f961f444a2903914fa34346708a771486443c2f386770d46234447b8ab98f3a1e046714a77a2ce33e2525c7d5149528e601f84bb0b42161c3b1875928fe341c53b85a127da27543ea8a39128b251413f4a399c5a1dc46078e5d1c9603d47498a3894ef1d64525c5a10f95291699e86669473363473987ad0d8a24224efd3b102e92766204846a928b07e43b544bb8b42161c26c87630ebe1d643e58945097526368b38e62928b09bc21682670faa1bf44a28375131a10c4034802a92ef459c6fb49458faa1dcc218806908462514015804d009e199c56486bd12da17a455641d18ee6459c0e8897713b203d460149d98f56265c730889f0d7a24224bbd1671c3d251655f802a897716842c3876706ca09bc26c947f086201a41c0837f02820454015804913e64c5219ac4b50d1e0f2c20d403f807e051e3eb814709761684211826702fa4f4474b842d12ee01a4743932127da1d6c3aa83351289253660880f51c0d25163ba894506da0dd493f49458eee1dcc4a291670ee639844ef8d82928b1ddc3b98e5d1b1a2ffc73944bb8b421f2c0a3842d04ce01a421184bb14ee25344a249cf91a623424a2c7770ee6251455f49cd8eda1dc466b49c98d7a1efc4b6885b0e9e0d6465d497d8bde1a143114977897217720a3c069085a051c74e485385a6569a0a3c5a1085a01a44f484bb14ed00fe0be842d04ce01a40a3803f0fca4f447438e97264233bc29987d50fa2214c4bb87730d7a45546bf49779c9a0cec1958d3e90a7392419d832b1a791f962188069151227620e8d1671c7900fe0a385a1007e50040e8476b8796189a0e8c069085a3a1c990842304ce05f453e85331d4e07443b98e371af22ffc723453386da0dd45df41d19c721dcc8b391551ae900fe0a385a104ce108c3e5876b0eee00fc6668de317ba3a846f3403f86be051c216806908820a042998457139e1ddc0be803f0092013402789cd12fa28e473f80f503a114ce137835f0326051c218806908820a04299802a8f83010c96a45338eee05f401f8049009a27344be8a391cfe03d473d4147a28205f413381470f820d842998cd9177a12d470293271c1114ce3f283611cfe01a42168e8726424f443e084570b0605f42188853096a54f4ae887d10a660fb496d826712ee291474b89c91cfa1af460949c981ea2722522c7710a8614dc5f68d711c5e0dd44efc6bd22a925de607897701ea3a5c4e4c9c913be18a24e4c413081e3bac8288f83206a40f4806904d204e410c02080af058a070c0a684810a0e014a299c5330eba18841fc840f0a5525de29a85430a6e38ac295925907f218824b6c7ab287d214e3f2836100d210b474393211d2e1f0422b82670846441425a953d10a625b465d8371175525b63b88d0b0d7a23c446689ad1a01214e9e8817d196a43446818cfb0fa234142a1877f0ce21e7447a885312ed1f961b08069085a3a1c99087c10b06108c0be8267096a37c474b93d102fa099c4e487e525b61eac3b88e9727a205f4133916712da03d43e88a450d7a455447788f11b02226c46685431572138a522ce5f06760cac6a347e58fca27561b6837517891f963b893d102fa1f9407a87d11b16150c52291770d8a2752522c33b065635124eace591b120b7c1ac8855108e226c181860b09cd27263b89105207227243e889d5219a150c521910f0bce19dc35188d111ee1e743be87810a6635ca521cba706e232da4eac7bf11e2216c466914e939344143b88cb521a21efc42d897786b20b841958ca086c31f0422b843100d2108c1b089d90fa212d4a9e89d514a2290c4e48a4512ee292c3b689ad0f560dd46f9531582e224a24ecc26f032600aa4eac36106be1f0422b8499085a01a421184b5096e54f453b89d5157e25344ec89df85360e2a4ecc7ab0ee20ad431482cb0cd22b2435e946893ab27544ec89df0dd226b435e88cf11be1c343e8867113c50d863e0842d04ce01a42118361147e273a8a6d46f0c1d3f9635e8e5e9be71af4a0a43618f820d843b8842d04ce01a421184b714ee2afc4a68945a2ce2a821b0c35f06c21f04216826700d2108c4a289cf896e29da4a2c04b009a273c7f289d90bce1a8c3ea87d111a2277c4f188f70a864534a0447c18b42108c23589450f820f2c0be82670faa37c698a8773177a37c46f9916722aa35823e0c945085a168423583cb0f814cbe47a879c981703d46064ab98e9a) (ReplayFast.packedGroup 6 0x69e1338423034e06a42bd85a31cf22ed48d883730e470cec5c041a98ee21f2c3ac87550eae161c0c68eab035246c48a0837311a2570c45d956b0cd219b43318b8a83533aac5c48bd106e629dc350930117f5069e1338919034e168c4ed8ba1128a19a43368ba30cca1e443918662834f24643e587590eaa1d5c2c3818d17422514334866d0cc62e8a0cfc03f27ea2a1418094dd04ce26140cb81150352067c0d38dbd01ea0dd43b88e751cba2afc2bd8e791ba20ed44258c8f1242353a0d3c2670846069a4b7cc571a42248610a82dd0605069e3d580f506ea1f543b89167280224244b686a1113e178c3a685e90dce138c29a81a70b3a2484554945f148d24866788e54834f2afc3e58c7f1b8201bc746419f8846432c9fe8771130a108c490891908460ddc85f8c2118322afc8a083b50b3a15ec46888d5183e226c4438453089e067c0d3901b0b8a139a490c92112de459c37385e3161a2aa467b41a98faa099c4c28423139228fc6de80f50ee20c04a6e8985035215ec751c33b1a9e39e6176837f06c906a61ba834d0f961d6473c8ea91d463ab474685870f7e011c23e805b02fa0d7c41181a91d4a0cec0e280b1058a0df28a7c5c91c6d36f66de86cd0d9631426decc7b0d9e36f251fc0f506ea099c3d587d50ee2459ca00890912da1a8444f874d0bd21b9c27185350a8e150c51f914ea8031b0c3608c4e9393432c4e493fd984a0ddc9f949c9a7fa0ddc4e453fd9232308460c83b52282234445d867b2ad54fee490896f22ce1b9c2f18ba1161a168c0c686670ebe161a9fbc6c10bce0ed48a0821528de184a9f9c77127e54fd60128278a7e730946798cc30d9e0ed40378909110e114a542ca851c7300a41d6839f043e189a542c43f24ca081c0fc83608357309466186cf00de06aa1b0c68f0c4500fe71c803f0b1e2a148688360a7e32f3c9f78bcd0b262f729f7c5950b36365a5e7c5970b2216645e74e39923a38e4542c03f0b1e1f54169941b0eb22a142c353e397ce166c6d053c59b3a166c5f15345917e2304426889f268a0c0a9d7c66d2ae54dde24185d692331b0435f8cc0807f00fc48e89191c731f541698e39055e0ac421f802901060314429873b0e021a0411153458ea2139299ec17d15654c9e36086bf1b814c260628082a5b7126433487309d571b0435f8bd09d07227c2734cf18d121992300c3ad0c012466678803f0faa0b4c71c8919087d39f62f786810c4538e6241848f0e6d383eaaa86209b1313640c9858699e31f541698d891c1e3aac67882d30faa39f47018e391d0539f63b98267123a108c73e91669c1f0b4c3ea8e0f1b1324143498d889c1f3aac01f891d05a633c421182670faa383c1a28e749c1f1dcc8b386bf22820dd446888d51176221c70792d197ae38e4947c33b175d3aae67882d30faa3aac71c83371a893aae678826f04ce00fc48e8dc31d560dd46014eab8d821eac3b982d30846242435088870dce214c24c845100d63aaa71cc37f071933c6133803f0846432c6788cf919b21eec01f8e391a0d497e241843e9c730b4c13384232282234446a88bb110e3324707c3b51e36114c105806b0569362639d873309061c02678c2d30faa334c3b88cf12362330c1da86cb1212221c2278453093201ac39d82b50cd2082c9304cf18ee20b4c3ea8cf3161a248437392d09097212c426889f0f7e1d242724b0d998233cc53b8cf095531a1c6c44a8f8f9a29f6349924c94ef1b0471c4a479c6a14dc70b4a3f8b3a12f42eb4a11a8c2139a4edcb9917422e741da9141098e14e4984494597322e841da894493931dc453b49c58f2219724c6c2ed2965248649086a0930b0e94245843e92df25b4490c6c12362330248ec5a303a124661d6839f2899245e29c8bea922b14e4707403f807e24542d08069086210b451d81930322245c024804f0669245e16a802b04320aba48ac03f06c120763d585e70d7e12ee92f860e86c31684216806928360b4ca568759055e161c0c880ab0036088a0a3c7ab0bce1afc586403f94fa0d842d0803f028e108c48a805d04ce434455f89190976245c40e9327149924663d5805d12d227844e289cd06e2272248bc77300ba261c4b786bd235d20763d5805d00b65034559881d0d7a214446c8a14922b017402d89d513b626145238a11281a500c46c43618b42051c01f826708462b0448a8abf06c124563b984bb22ce2a8a25dc37506da25ba1b0c96925b60dc44e2414786c2051c25d47e58d1e1cc21b0c26f007e017402d80690862168425d819312421ddc3e58361053e117c313802b1552245c48e8919122a246c07a8375035a4a3c4cb436189760d843f249218976064c2d0843104de00fc133806908462afc99e802b1242245c48e8a3f122a2a3c4c6533d89760d7c5df53338f16199a998c069099e13cc27a839f020600aa990c9ad27e6409a98acb150682329a96dca7723621db467b52d58eda1dbc67b528d8b564a3406c9456a51b16ac1e492ad24ff13e42b2810ea4b30d2458a51778eea1f3c3e5515589a600aa8a7ce3516b614d429c8e0d0f2214a429586890ec61354097924ea2831afc9f75105826257a246ec8c311b943463bb941aa19b0dc465d49d593aa4342828c23f0c7941362729043913e22fa81ec27f040e07e4311503589aa00aa813c6712ae540363b1875d0a51))) (q (ReplayFast.packedGroup 6 0x259c29a85390a8e150c5f58ae109a214b4548496788462aa44b3859115230cec5d949678faa1afc3d5877111e223bc0a388bd11ee1b9c9d78a91042a259a548c9451715259e25a89da923b0744a0d8a9117690a460d4819f0b420a440e88ba4852306a40cf803f0b421f543ab891d0b4210b4034842312ce506c3ac858703224a0c25a85e70d7e0a4439d8669258e183a48ec91d174127f6a52837f1619276e2f386bf1376183c1d8866908d61cc439d806b0dce0b2c34e943b05310a4645b88c32282099c2278baa8353067c216803f00d206a414885a113fa1f544ed8e7493fb16845c187d528361d642c381910f3227f45e94a3f9d4e0c0a296c795026214b24fbc89f2bf50a4601f819f03520dd42cc877108460a444fb81470dce1f5451f49f793ee0cdc6a449f7884627dc3ea83750ee216640a386e7147f2a6c10a8a3f10392a6e5428c9493ef168421680690faa39e41bf8bff03222a6c941839085231eac01f819f035203d41ba85990ee210b403487d5052227dc35f88ef108e226c19d8751187527de2d0941b0eb2161c0c8833b13ee2f4e9418392852300fc5c1819e8353341c8658b830faa33e42cc87710b42108c0d4829117a6051a0d4c59903521afc3b885a10846051c47786e711ee25145f185350a8633bc25c85d697c74ebc19f8c9e97a71b9c5428d0c979f12e43984bcd8f220fa42944b838b422aa2548d4a506fe2a42586d4dd13452aa6a52837f28362a46a6e87551345251625a8944950b12d494c4a3f8cd212d439849cb89a214a24a2c6890e61212e229955d0c25069e037884a833f067c2278a3f034e25145cd858f294a2afc4e54a3f834e067c4a293ef0fa6166c65e858f147e276c6d04a3fa94a28fa4a2c44f0b2e16645cc844f179e1f4c2cc85970b1e25145eb89db8eea1f2a4a2c5990b2e529494741a7833e113c0d38be9034e38140d3819f007e276c71c843f19b2120c24789451c165294525c33b1a5d276e0d3803f13b5291e45d860f0cd2552a4edc42319b21dcc4ed49c988a20a6424c89c8947f0cec68b49db8f56235c1ba8909110e1efc4208da318ce37dc0378215028e114440e82990dce126433489c985961cd24b7c7d50e61069e0cf844f034e303c01f819f089e069c5d5898512de38e421f8483091e25b44a28c15091e120c3bb87ab0ee21f54a52941b0e621674334872306e61b0c45a88f518122fe42a1957292df00fc0cf844f034e1eac5d5842317260dcc5ec8c0311ab0ed43608771121223bc8b388871176114c1448f1a889f168c54841a7807e235401f81a7089e36f407a83750846323c6e8806f1cba212e3b88215076a212c2298303110a1d2c47847e587565612227c423219630941bb88d527e5069e0cf803f034e113c71c87e5087d24661178fd68fcb120c24789450f5624646ea86c10fca32524a2c7cd0d1a1cc248cc483091e1eac48c86c3067625143f2c06f156605f43f287c5147525b63408e7d0cca573495c4945a94a348248cc33b294a30ea227c1a7033e00fc46b80f506ea1eac3b887bf109a246422789450af60da416d820d0605251622787ab06ea235c07a87d5128a1dc4490c7ab11ae1efc4268dd51b8625bc10a878f2bda2072227c3750faa235c2118c5719021dc422749198ee21eac1ba88d71212227c3df884d01ea108c19d89210f8a15ec1b482ed12321d446a4491991ae1dc448c49218ee21eac1ba88d70f7e213407a833b1212227c21189210ea2529468d8945947601bc99e479b8a72150c70647518ee2085440e83030ea21e6c27149218ee20dd446b833b0faa529448ccc33185a113e1da844e91af1afca0041a7807e069c46ace39087e123c24190d10f8a1f92350c6c30d8230620d3c03f0846069c3e289190ee233e466483b50352113e2f387ab121223bc0a3888711761b9c22792db14b9069e0d3803f052224643d58771084624244438bff19ee331c61383b500de114a148cbff217d069e01f8cf9123233240d381a986ee30a20d3c3b50bce1eac3b888ef117619ec52e419f807e108c13393f5150a067c2c781a703521a84226829117c511361808a4a85231ee43de8b85179a2f7c10a914111a2235c45d88411376113414b41a98f721ef40cb859b27de4f146258cbd1b32179c8a0821511a2235c45d88410c1e0a4c33482cb1539069e0cf858f17fe165c2c885990522069c5e981a91b690a465eb8db9035306343e981a8834f108c133803f06024fd4542819f0b1e165c2cc82912282235c42081a70f721ef43cc87d512424b445c182cb2a7d0a465258bd0834f292c5cc419f807e4fd45428301033e069c35088d505222f8a46ac26708461f544908b8517be0dcc8d846a1807e0c045cd82918b46292a0d3c19f007e4fd454281a71c0a1dcca6e8267130a108c14841a7884600fc13393f5150a067c0d342918f560dd48d88d9918ba29dca248def0dce33c20d3cc1b06ee334a0cfc03f27ea2a14a6e8267130a108c3ea819f1242069c60787d512420a4446a87710d4245048d888d106e622ec5c192c71e351a867558b8917a20dcc4b686a114ee178c3738aa917f523565eb8c0127ee2e42148ceab0ee22e645bf8ba1076a450446888d51176221c78d845305224fea0d3c7d51242067c01f93f5150a53744c281a7181d24862d18757831a06a63e587590b0d) (q (ReplayFast.packedGroup 6 0x33cc86581e306ee06aa229c453176e0ce4573445397fa16542cf84cb06ea114a5fecd3d06722d7a5c6c567151d06ae3b781aa9097207cafb803e9047323c3668e5c903f00fc2cf84cb0b0e05f451382910ef2108c741941b0d761b7436c881f174a330c5da8c2525aa432c1bb8ce6903f1de42cf941b0dba289c40f837506e62e3240fce4b144e303c2cf84cb0b0e05f42ca87790b3e506c36c86dd0d76132c21184539ba21dcc6478e5d00de085440f80eb09f20ec4229884b110a1d1c478481f8ee606b440f8823108e1efc3a5830294fb2ff43668b8c852300fc14887cd0ac629f2752c8470e9e0c0a6c4c3731929334e1b98b90961b2c341b14ca18f2617ec3b44bfb81864b925f1c27906d12aee1ba83731711267e3b0836492cf1db498242958eca0d8a148c7ab007e1de421184cb0b3e289c2c3817d28361aec36e86d90db60a4414a92d51752331c61390bf0b36339a14ac291007e132c2cf877928361b6c36c86dd0d76289c3d584230ee60a545c88c0106e608542f3896717d623bc8d885cf04ce0b74a528bb892cf1de42cf8757933e506a14ac291007e167c3bc941b0db61b6436e86bb1b12289c14a45cf908e22ec1818ca10c250a562cf84cb084632546ea8e63042a166c03785e710960ec493f84f2852300fc513829117560a445f1803f0996167c2c3877928361b6c36c86dd0d7605f43d584230b9e179c3b686db0dba1aec3d58cc918520ddc03788f10eae221433484530c120a523abc76d041e20722e7c76d18422fec660837719a50a465f1803f0522167c3bc941b0db21b745138c030eda19ec3ab429197c600fc1ba876d0996167c2c3877928361b6c36c85cf0dba1aec0be8d890f56108c753829112ce1db42118ea91d490a463bc941b0db61b6436e86bb06ea1db41488267294a2aec754c69d06ea1eac47885e7052e01bc10a866905292aee3b68dcb1576315a753cdc319ce3202669c8f10f7e22144118cd297c700fc2cf87792836267c01f859f0ef2506c36d8a2717c53a9619d8d20933f12f44cf4e83807e132c2cf8a27251a161a71cc6d90bde1a043104def8efe372a68dc7910ed133c635f86c31711339e484806f1042221c669c453035a32861d880eb09f12fee660806f18412fae5f58bd70b262fda5f5c59b0b2a36e25e8cbeb0b2616545e84beb9b62166c5f84be397c636ec2cd8bf897c7164c2ca8bd8976b2ed465f859b173d2ed62c9859517312e0e3b98df7052e319a570c69329012aee336829690a71b744294ab385da0daa554d56b1537549c45f4a858b5e4a9a53bc113037527663498ca093930dcc34e498986763522490c6cb076a2a4246ac0eb06051d5e601829717251d461da94508d3b0cec61d429786e60a5a25cc2fb247d0a8e2d384b8852f085440e4291a362370c53b8e56834f03c458a4147891e1cc201fc1a71c0a00fc36e86db0522069c0a38be8852b20f444288cd0532114434e82cb09321b9c39a4147852a0dd43d58773007e069c36c86bb084637dc14b8215028e1b6c6d141478b3601bc4788147103a20f444286e70cd2272214bc6dd18cd0a560d38cd8847b12f42ef41a7807e1b6c36e8423052208f460786db0db21b7435d8e5d052a323c6e8837501ea16640d342958b32432c9fe423d88461eac3ab898906e61d442cb88d5007e1b6436e86db0522300c3a88757131200fc36e86db05220a8c3e486bb00de03d42cb83730f561dc46c488f1156620f40be8a3b04ce537414a8297022a08f47b94751807e1b7436d82910ea21b6c5ec47518eae262401f86db0db21b743e186bb1b8603d42cc83730f561dc4490890911de227c4238750931b3a0c45f4989807e1b7436d82910eae1b744c4898d17261aec4ec49db85da52941bf878f29ba0cb24ecc3750b2e1eac3b888f1117a084478d498d8db61b7462b49898db21b746404757807e1b7436d829108461d5c4c689d91756165c3d5898893b31b6c664498d8db233e24c4c37711a9259e3c980691cf252942c18205131a00aa3abc03f0dba30a2148c7c9089a2aea0e8c78f065906a62c88bb2833f150c673403f833e16845ff819f035200fc66c85a103a20d145f3403f833e16846c4803f00d20a443ab491da842188a3abc19f0b421d5c25cc4b917891d5e211803f033e06a466c8e0518ce37dc6f6877306ea08542ca881d028e1b9c33d8e0b0f9a2a120d4c03f033e06a403485a11b120a42391c5a1031a161c3b1876724e6189c22f81b6852316841e5868f05221884314818d0baf1d9493943358f260cc2148c3cb096a1a3c235862125f21d9419a804f052114b62c1876885231ddc1e5868f0c4218a43b1875d278d06a60d4819f0b4200fc148896709721f4c2eb87570a5a1c8c48e8373042a262436687d30972108c2f389db116e230446188410d3a1b9c398873705960a6403589d895231dc4a7849f78ee227dc4844967852206a40cf85a1007e259c3ea875713132ffc60649678b4207442d0852d085a1c8c48e8373042a2ffc3b88069084626245fb87d5283616443ac8147103a161c373866903224a0c399491d97fe2e42391cbff175114b60e88bff18010a460d4819f052216840e88c0e85230a440d4819f0b4200fc29687d30eae2aa419d8bba8a5b0a440d4819f0b4200fc0e885a1123a14b41b9941b0eaa27f4391452d8b42) (ReplayFast.packedGroup 6 0x2f8c93e838129ba4ebc21682ab092a12449998e5d19f235246fb8e570f561dcc16e85912a55114e0c68c7b0ece0d941c087750fa2168c3e593f3050a0aac22985c0876f0b743c488d285c70b8c01f87d10eea0aa42d18c7b0f9613143af87630ece132c26c83b72a961c941c943b7831a2f8c00d836929ba0d941c092730eea1f442d187cb0d761dbc4ed86e524fa21bc21682ab0b6212542489333076e323c7168d4f1c0a39a410a82dd0f1249ec2c885370bca48fc5bb856f1d6d0ede4ed836507020504939876f0f56179c1db85911bc2319c7048d2f1bfe085416e87890cd61ba4464831920d90ede3d587750fa21f2c35d88ef11361e94aa581b50a6a19a407584e317050ece349949285c700fc4ed9457194e338c3c48d070bce1afc4f589e721961dbc0c68c7b098a1d9c265836917c6336413381ef0b2214dc54891b1120648fc1da83b3076e230c171949b002a11ec43d8424807f4a4c01f48dd8272237493e80aa91bb1e344c2852f0aa228ea01fc2a9007e515c640837319f11ede10787b3842230a2226c6692a990a162d794a6807f1f443ba82a9031a168c63d8c9b0f9613143b18767260a0da41b28be30702006c14286e5089a00fc9b38453813e558a142c38129ba099c0c68c9b0b46276c93e94a710de10b4155939109224ccc3d9828508a6341a3d9cd0b06e6324a142c5e70f761edc3d9828506e6322461d87870dd20b744e7949a850b1eec6148d010cd61ba414288dd293515762ae87a6a29b1e342ac928a85171f343c7953a850b179c387828505164534a4d41ab83561af436186bf18f9531e2b787a6a963179c91f54a78db62ffaa4dc5e70d3d509ea718be2889b168c0c6844d0b1131ee2d1818d284e162c63d93eea8ff21044605475aaa21c4aa37c8f10bce540aa36c5e90f0e1ba431ec22f0c794cee1e48cf29b7b12a499d48d791ae36f240ec76f10394fee8218614944f0ed4554444f813e1702154d457144e113c154818d27f6168c3bb946d0f1a405c268876905ea28eaa36c5a30fa2063463d85c1091a162c3af86910f45515e0c68c9aa89b134c922544981c604f2a23c0a909854ac621192b0a883134c1f083aea8130d245bb535f86922dea94dc2e729194a6694d8b5f13b60cf469e5151859a1c3a751c4d30ed1292e44d8a4b09c5326e173927324cd292e07583089477044c0da48e79166239a4e4c6e91b9522c62cb8db68baf1ba472245cd83ee198a180c3cb08c10aa618082a91a1911462c9859119790aa62288a27031a4d7ca048301139a4fec2d1844f0b6239e44e487bd19b2150c6858cc913d227b424e85cd116223dc8a88669036e175c3e182a89393432c1488cd90b22150c45a88ef036a06dc47a889b01d6454427380850cd20ec406193710c4111460c683011cf2326a180d35f144e50244e48e511b1250fc3b98291031a168c70585911212221c73b8dd5093a0c0429b8e33036e1344035858b084611424e4c18d1cf24d7ca048a3b1392063473c877305224fec2d18a27149616442a18ea30f5623bc44d81b5036e03ac27384e3010a0ec43a280c312ce0e4c33492989d4706347514a3b831a39e46074301916a22bc0c685a30b9a16c40db8a3b06021622a1fc7ab1ce950260c685a3281150e6246843ea8134fec36c868f184a50241e0876705e60bd4932843f0b15113e0c685a3089e1622a16c5ef2841309636c944c8baf50242eb82f305ea5552433c79118491f661f4841e87771f6443383baa84b17bc312542187d22712a0fc7931849505636c8e7c99871b643144c2587d2198a350c6a119863092742c1311d09502e3a28a90a8134fec9398622a80f1ddc2f794b0a807227caef535f831a4fec36f83cb26be189aa00cded0a922d329fec2cd052545468a8879ca7f71d942fa8be2a7ef1dfc680415782ae052263dc0a118f54fd62168460807f00fc63d93f3807e4fbe24685c0a78f487c89b85c924514f1692a8362a75f006c055533d809601240bb530580ca00845f14aef86762bba980c7830efe353296dce7906fe061409d832a944f0f3451352d98bd21ba434f52d18f061e0464c4a278b5a132ca848a27031a13cc2c58c7b091a153c2e052a7821a0c2294cc7c30c41270e1a089c296174a64585854119b54a662a4853d16114a3e19f8ca285530aa41c9528d81860b62661c6cf19850d9e1b2836700ce4952942c06500ce0d9a93fc18917c5495617982f50055459e0328063037145062fa8208a0370cec5014eeb94020ce44ac4ead873e10fa755c77705e617d43b44ea9899216b4af74ea7899257ba741c3472b590a4614886c10d861af46294e5980864b62425c84b0d861af46484dcd9b9a1b043618c549b9b32343678dce99e716b4084856509f5268e1bf89a28baf18842eb862899cf1f0c1c74c8b879a38e263dc1dd2509314636f8eea981f0cec6a04bfda4ba087a586c2ed16192ede345954c974b15bc92a4b8d8d164952587c89b11c12a3697c841a8e470eb4310444f8b46113c22686df0e45212e73886c91919207e10a926085230a446e686cf19151d5e1bf838e88a70dcc64742918d8e1b2462841ab83561b243628c7a835739643668c8a807f00fc3bc859f0eae00fc2cf84cb0b0e05f451382910ef2108c40f87cd10962a344ed8abf0d761b645c68453161e2e946748bb5184a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a8e3ca8ea2a583057c9605621843e587e0fb88dcac2f06ec0db81012c2d52ce17294b2ac3b09a41494d8d8f5a1eac6c6561b878e133427c56198de21aca67dc79119f5585e032802aac2b01940338368ac27584c6f585931b41584e2c885971b710d8636c8360a9b7536c6f685971b7557de03495f6ac2307741b2560faa1a55bab06c4870b81507665d8d011a0e30a42f4826928394b6e0c592daaadf1344ab7560ba6ce162273ec5f10db239f43789609a9a61acab03c1d30275547636c86812a393ac601c8eb0ac0b07e413e560383f6087ab00c269247157f60e980df027157e6012821eabef0e7c0155259868a4962af9c34519dd57c61b7836d185157be0688120a3ef0b4c15a447988f247da9bcc36d26f109ae34d826aabdb012c0ec80e322aa0502aefc76706115756198832d03b204eaa26c7772b5a1ddcaac944c939b1dcc4e655cfa0d252faae1c23711b94fbe9f7858aaabf557c64a55b78a0e1422ad6c2e52add569e2188460ab0b168c26c818b2b0a50e42c555858b464cc42c3843f03164992abec1870b0d5576922952b2ab955ee3c9950d0ed155c636782989187230c34f556b866255960718768aac75434196555f9cea09a46c9555d82020c22aacc79519f5543ea878622aa9309dc35b553f8c461d942f985f5061654ee080802aaa5b17c435b92c90c4554ae17482eb00555436177950caa4f076c0bc551f8a221da20b9c12902e5544e2689330aa1b0bc401555038e021cd28b2d1650a0e41baa78cefd0a0e3d52a71c1b102f5537eaad830b05d200aaa6dc5910b26368aa6cca570a6e29caa66c79509aa0bc43b454cb8b5a133c015810309e950be2d4942ea99301fca9154c582620caaa53c1070619515e3b3832ca35f1dcc8d75427a6021e72029c04700a54fce3cb8768a75f061c2c553a9a99a098c12f824d1e5145de2d49176a6c3036c06e876899ff33fc3398d08a66716bc9e753318b461612982cad10cea2ab296dc4d90b0d4b463638966a5831dfc71352a98dae4a9e2d493eca5330074024804f25170f4420c481f86e6207a93fc541169149f67038b790a7638ba62ccc590a72151c57b4c5998b2150457a445b88b61f2a93dcc6518d614ec5804eeb8a5e4ea42944e0d831a162a6ecc7610f49327625e841e98f71f5c3ab4c0f870a53125f1c7930cbd2f4e10a8c9495df15ac40649f18f161f3c2b4868b0f41278e3e7856d0f49273e3e7952c93774b044cd49b989664d624c4c5ad09e9260e5ad85411c19117e0c68e78868314f422f42a9868a32720dccd4906822db201fc2a9037200fc0c68e7928ae262467c445f8a922d42179c7811c3d0a5e29e8dd8807f0aa40dc803f1cc506e61798297007e06e4728429783720a5c1768c0e85e706e414b82e719dd06e61798345037200fc73a43b78212547a179c29703720b9c68342db867e329a0dcc45f05e60a5c17682db0ece06342d189830b1616f41db81b901d626e494b85a315de08541b98303109222f44dd83b12bdd26e617682e7252e4c521dbc5a3052e117c98582f3076e26e234ec7d517a50ede0c685a30d7e1eac17681b501d61a740c685a30ece162c17682db0ede08541b9833b060621343df85910b2627c41db8d1693730a5c17682e7194e0cfc17946618b223362179c45f139e16b414b82ed05ce0bd417982db0ece00fc0c6858b13c64a5c2d68be3137219825f1d5090bce1afc3d5876f042a0dcc2e788ef0b263bac01584311ba9278e2d689e30cc3153c998445f852e1d9c63d41b98b5a13e40dc845f0cc10a5e5f18296a0db1e443b490218bf256da78dc6db07924d8214bc9cf068a0a5a44bc89709c5324e29c8e1497c72f8c6494eb7994200aa68dc18d06c92c7e19f8349163d114e2a08b64852f346c14b8cef291a2d9422983411a81346e14b803f19da4a9c4e74c8981d63222577c34715dd0a5e5f18c93052d33a629e854318b132261d884fa97c74c140c68c8917c5324e2658c7a991f1afc4684823868a30a214bd457139e323c982818d1cf22f8c64482971a9e0cec6834297831a39e41548823139e150c2c88c93052e326e34e8c28852f1db414b820f25a22342649c67b139d208e35f8822991f273c0c68e7924e634bc19d926719b1273e01f82a91cc600fc728803f139e3252644c18d00520d941c085a3130613442de858b275e49f421f49cf939e515c01f89db1911251636d8944991316443b7943f1a1a0dcc10a87bf10820cdc6aa94a506fe099c1c582cb052523763ca92a888a70b9ca46845311b92e0e26985f91a352d3e1da898d1e3528ee93893f893cf134ca5949db8d9a1afc64649cf807e382a46ed4a506fe5374586879525b523463ce923b20411ece2a38539169d0b8e10a87b2807f00fc1548e3d007e0b8c4688ce913b60cdc69e48d185c600fc94c45d7812e22a42d94453804a49fa171c775031a168c171878d2616260c26894270b6216f42df936705ce0bb417a802f202e23721dbc43124a90b8e2d1818d0bce1afc3d5876f007e1dd415487d113b6326c3e5845318f61b9426287630ece49f4982836506d22f8c1c0826729ba006c055842d05561254248933305ba526c6a08e1519de0edc46842dd8bae393a01fd29305c6515c01f89db0fa21dd4154818d0b4631ec22987cb098a1d8c3b384cb03561b94982836506d2) (q (ReplayFast.packedGroup 6 0x2472b95c6df0c412ffe36e8bfeae5303fc095855302ed5c9e01384d711d25b06b608584ae4b2f9c2c88bf697bf16542c88bdeae470d9c13793c486cf00ac0c98366ae4310b42dc8584ae3f019c0348806ae3b0acc0618082adff5bfc933571ba9ce220c35957198f921cc2750c6c51d4151fe2e481c503d5184e366829928fe184ab8bd26f07255c5624786fe960b2d8c24e8b3a95b32c1458d80f515b148ee91d899a9d3f241c74f571387ca14bab88c0d102455c3e672820f183d4bd6108820d18dd07b698e92f503d94d3e9a796749663164c598570d84e65292039c0b52cea111c039570bac7205eab84ca3514dd5c1e24a865c968b37942a48b4496bb150c2a38b5cae0b2f9c0798ba8ae07130439d435985be09a41ac57018dae17dc35956ff84e609d4110463d8f0e18f29dfc779277d5bf611a8201060d5bee10789f8ac3b4d8401555b991d256e42c2545186de5872997d451265d5be63b4866725560c7411a56f785d20c1ab7ac6e1043a254ab79c6e10c4558f6b1e802aa8eb51d430a42ab886a0aaab08c1d72c2124feb79893f1e455bceb79824704824562b79d14904a645bab78c55f07a15bbe0e381bf0396418ab76c4c92dd71e54098852eadd31de42cf87caadcf1f2415856e58a5a0da2b71c4950df957be2fb95eeaba31c6cae856e18dbe18a2b6fc0d901ba161ab6ec5ad09f13e760d081991f395b6e21883aea8af1d7ca2b56d983ee0c8c11a41458a0605128c5c1c3017a200a8c0d18104be0964126913ca303460411f825122dd46068ac8245229140962d584faa03f40648c491f90c6e486a80cd019230218b48c550198c6218bc8fd5013a0263df272ace551ee5404e812819b20313956809819b203d394e7298e54adaf06840ce90c2adab08341078cf69ca719d433d867d1ca53956b6a8e5f0ce63952b6ac66f0cf239aab69cd51066e3422a9ad53501555b46018931cad9f053c0b081651df15b3606a8120ad9707541af9368ad9307040a6872ead8f192c11b56c5873611dc1eb56c386f20e2a76fc55f1dbd3ab62418eacad83075c0ca56bf83b604faa9bc15902ba54dab5ec32307155aee23a847f1fdd5ade0e096b6ad7307040a796b7a69a047a8b9c31922e55ad6111821f0dc21882b59c7cf0bc11ca605e8728ad6307fc11a56af81ae4c0c09c560781be581ab56c48b074a0fb2b55c88311c6189ab54c39f2871599e3699666ad4f10d447456a581ae04f2b51c1d9027d4dde2dc93770b095a869cd886f27f15a7e1658712ad3b1e441f48666ad3704c40bc569988de128ab4bd52b005603f4184569585ca587eb0f95c2ad2719dc36296918ede53bc3a1874109755a3e085856509ed5a3608692a2a4f71d8c2c3858b075a50e262ccc5924f552ce3bd94b2ad171b5455f56898ec20c1a98fc379263d5a1e2d5846aa35747147f88277050e46aab42c5f70cbd5a0e055968187060e2ab3fc43d0b0959f626a852eacf70dc445a546f8ede51ba993c6bb264e1ac472d86cb1b9d4d4605f9350807b110c01e567988fa4e0ab3bc4710a064e0a9a9c0c9009207749a9567588ee0e6c1ea420784f609dc10386b0a6e7073c9b956738d5a1bf2b33c5f10d6556ee2cf95baa5230f34370953ca0371fac98e49e9a0360d144f4501ba03627cc948501ba522050c80d80190226158c568529192ba2b442b7901bacd22a240258049203605dcb33929112ba14fc0a45291a52229bab33c04b009205dcb33893d0a920522b33c04b009205dc29e814912b9422e43892690241236e36388daa037599c4f49669203625741a3833915a24a84501501b8b3e029c05285c10996161c02680190212065484589a320362b42b38c79514e5503e2d6940eacdf1ab421f566d809a012c19549398b2624e21dbc5ad076d59a64f483452cd127fe2cf858693df27fc24e89eeacd359a44f45173862e45ca397c0b70e5d59ae1e68c24acd32b443c78337140541de18b831520ed599e0258049003205e408955c18a9e5702b16c5652c595996026804b2cc71d943ae8330acc3527431f565f8d765282b2ec559297d596e26394fba9f61e72b2cc6dd0faa0b4c39956578ade4a82b2ac7932b413a063708e810c4d4ffe36b93feaca71e4c333562d879a51c2541c3cd2a79294627e8a3514a214dc5414205840a565ab0cc65b046d3ec69518222828b05147d844798b6211e2af7c6d12c314cce03f93329c1b168c706549b8d7e526a78dc5ab1e35533e3eb9568a86f1b7ca1b4ec78daa3b1a74ac0b11d292b162c98ac4a5b7168c96d54778dc258b2a38c59f28ed4b563b992d493c71e3c4f153dd8052533a421c0431085447e3eb947094c3070c9ee446580862982231c4650f92118a7d8c1c12bdd23e60a68fb124d223e40088003223d142602e8508a85f50bc01f565187d2156c20f54ed8ede53b2b27c2d1015559361758308a5a319c4968564b8ac2176ab24c7010e61591eb238e710d8e373ab23c6bd0d82374ab22c27f05652c1e1a48345160d590e05486fcac83018c0348468ac7f04d4198563daa1a5562b1dc129066158e60608084ac6f17cc1e38620ac6b1e5429756338eca1d74197563183861fd232cc6590ed158be3c98662ac5b17d410c8622ac571bc413f5629837606dc06c8112ac4f17d41b05625805606241b3562389a60eba002c0050ff5) (ReplayFast.packedGroup 6 0x1b2c62b450f8a2a143c3b4451b8a361484955416782ce3c3c0a9906082cf059cad44f47816e4bca792c1a716992bd657a8f25170a03cc5bf4f2581de03c460d4af595ea2b5c07a8aec9a0b168cabe4b318b5e118254cd4c3208129b6536904708923e02536c44b08863dfa4ebc14d0249247e014820306c20f42002c05905861a6c23d891f000901c605a844708de275c0384a4f8926293a533c7770ef6297e0fb8222949f586432d802907d929260e08503024928f623895c893bb11d44ee48ed815e23b250fc44314161a6c506c88d10f2109a505c4432d31277605c84a5264a4c723aac7550eb60cc24ebd3070945274ea7388e30565271e0c895d693671e2c4d2c6f12d0926863fc846500220f524cac23b2d6257ba4c0c9812292098c78a498184ae096479b4979a0ee421a0d3cd05034e2eaa121c243049e3c9249fc0e5032905fe49f898102fe25e44ca49998b222cc24cac93f130205fc78b4981927e095412d82431e5125e61248f1482bb0574a9b900892e30fbc31049658b522bba036c10d00d91f1e1e5972a8cdb0f2cb70406d8b5a459a00bc0170cda01b408589b280db2604a8b89810faa0e4c336801713f64a944b2898112f24ee410589b301d6265443f94530f8e01b401082cb0442271c4eb89991342274c4b889a493af4a94a298a0b13a625c450649c7ae3e4a9452489d312e2299a4ccc06d0eda58024c0c9950cda2664aa3971f0522514c4ab801700da27ec4d993b9254a03ac4e989c712ca25c433e8a4e92e31db4263853929e616642cb897492cb514c4c0897106de25924e9c2e509a2501cb4a49c780da19f45364999804227ec54c8998932b168422687d71372005a4b5c06900ce4df24abc7ad0f56284a497c92f0a72150c52f492f946e14f451e45d1893a1742336c92f13d90d1e263853909c5005e4ab806300ca0d1c00b81b2868f24bc0368067002e287c4b590152a2e26541a389c704d22774b8f95ef13a619b44eb4a1f802e26ce95189fa933308849dc4981a8a60ddc1b88a99133125e64bc85990b36165450f89b3147925e64bc85970b2225d44d989809e77157c4064ee78d764e2454949c3879a3a9a1a3c06d00ca0d1a497c34500d924ae0108222868f39e41a3892b067624ba1a3c347138521fea75887f18ad255e036867d0692255a54cc06d2a2e551c773867d15313b9e33d806c802f542400b80630046007c01081110226168cb0b4abd8d86097ca28406d80da2b52226c0a3014201a4032960a80db01b405180230cd211348c183ec9567018c03387c305652ac64cb877128c12aae36b9388954f1b8c9204a9f80d2019cac848c38ec21d9432e4837a8a209a4461883688ab01bc22a49af80c6019ca8248cba7161ad23d3c56f0f1e1e9a156c06300ce0ab4158484faa2a40421a5cfad2162067480e42ad80c6019c01086e104460ab20bfc24f04c2096c89e406d84c605fc036866906962b54275c78f29010dae0ce8fae869719a4abf8a9e82ff01b40bf86692b9a0dac0bf806d0cd257341a582cb2e3e1ddc01080650db238e4a0a871f0762082ca8b821f2afe39e41728abd137a285c18486c328a203ac41d87cb280e226c2c784eb098a139452a434b86960daca0a95172e3e019c010821f2906514c55e8a17137a09a412f8f3a8cff1f54a35434b81324b2c0a1862b061e180c010836b0e06505433f88cb109e545c10f82f906950daeb8f80a30df901b6334806d2a3600841b5928480db26bc03380650cd2546c0368368953f553c56349af813219a44d749fba8a6546a489c913202526be965949315a901b60368761135d0dae11a80a100ce0194558953080db05fcb8f80a30e02008411c8f5706d618c403649d9a2e218c48e3417f93f62a9c4ec8a9f0cde2aac05180a1002e026403380650cd254d40bf8ab18ec257724eccab101321f34334924d0822102c4ec46099ee218247bd4ab18146028400b80992a6a2acc33493cb15612b362e0859d0b152ace3c58ab0954f27ec3348aa70f1e0264a6392ca95632ac4566866b15492a9e54f806700420194337867915562b1caf78abd0d7e2a9c1bc8e792a2e285c11089bd2772083c13489e526f2097c42b883d28a12a9e55e806500ce2acc50b8a9f00c60084a8b8221137a4ee4366951106de279416f838b059609a4a2890c71f8a20ec423830301d60674a7c898a93f727ecb968669154e55fc5554aa793f619a4337957f153d289603394a493f75cb4aa1866906d601b431889afaa962aaa036c0a30142019c032806d0e023d1c3b2817faa625cba036c021047201a4797847700c63b540328f0100ce3c9c02380a10cd23bd479c862d15562a9c35a86b90f861b5c36a87650f4226bc512953113f601bc036817f1e5527ee0328f010142007c06980d51dce3bc40b5813886d71d743b080a100ce0194a98836b13f62b0c7a3c0a300d2019ca9049fba046008411c80a300ce1a5c38089fb1dea18c45584ef59e4e1a6c79c49fb804208e40348f471dea3cbc80c831b13f54f2e05193ca83d3066c0f45731a5be0f5ab97d2852a35514e033806528a5550eaa1972d95aa019403480a3014219a43c5972caa872ac4aa1866f153d5bc6b78841aaa87019403480a3014219a4aa1972d8f461f143e7960aaa87028c01095430f1e1c0411c8f579eae18bc796491d8dbe))) (q (ReplayFast.packedGroup 6 0x492b9dd303025a4ae411d8f712acb192ca7553bb82ca3dba2dac4ff2cf216d44548870a6473e0c0b18f6ea49f05847b749df8a0e0f6a3edcecf0fb651fa3f0c1bd059211fc3f085071f0a075c7b694b500ba210a3f0c4650f82017c0068f7507ba18aca7347db8a1a3e1c76780b703ee4ae4ac788e31efa18ac3258f8908fe4f547bd861d1f6114361318ece84030a6c16c41ef8cb6193c0f78f871d9e07dc12d8f7083df008496581ef1efa0ffc1f389de83df3dbc96581ff1eea3e24161805f046607dc2fd80250c563a341e9847f03de0f6c1008f6b03b2493cba4864d08264aac7c0850d017a3e140e293228403050c7b781190382119405e93bb1f0107be01284fd2e923dac3ed850703ba3e1208ec1ff1eea017c0fb8f711ed655942838f8503ba07bc31587db04023dfc08e8f810196094c7bb4201846607fc10081dd0b0254c23edcf711ed6140c7c185071f0a07bc010801b0156121c2468f811efe0474b9d8ece823b0e6c023803125ba1f84436811d0fb555960ff8f7503ee3dc427e80290042006c1618f892aca4e447c285071efa196cba5c49307d955961618f89056e3ddcab2850eae9307640a0574383fe5ac4ba19706ae8f12347c257079ed63dbcb7080c71f0e005c187804d046e18ac3c992cb028605d4995841107fe3dec7c08f7d072e11c41eb887124d24b34092811f1eda141c0678f850056075c2fc97072b215d1605e8a49147a225440857439f0e005ca8282370652032c02683fb259604b40949591005612242fc865cae83238ca3fc2571ee102e605c816128fd5cfe2008f86ae7b3e1c2e49166a0ef220c1928e8d063a1da42068f7b072e41847b793851efe0f5c438926920ed5cee12c90c6ae730e6c1eb5737862e3daab9ac3ff1ef95cce2068f7aae5b0ffc7c1480f839a010c18d800b25c64bc4416800f0461002e004800b101d4c8e27e862b07d23df4023932298271c2460956e18382070c7b583231ef155963258f87013e027404c95651d9e564412a55658c96096c7c3533f81c2559253dc0c704ae3b3a287c0c71d9e032c7c0824b1ee6143cb7082368a1f031c767824b1ee629ec7be850f046d29ee7b780c71d9e05340e0805f0082032c7c080ad013e027447c85072da213f47c287e70fda21dc44a82c31f124dfc381933f0b81143e05680c71d9e032c7c08f6f04963dcc10082030052053404f8e8d07da143c7c196d10b961fac4158a7aadc33a34237847108e63dfc7be8f850a365ab2b63ce8d004a0394b6387692ab21e4411c56c7804a194c11b524988e64922b4ccf8101920fe4767968584c23e1a566c1dd0d5a2b32b0bc0c71eee582e200960184be3e1a406c7d30e761f2440655dd8d2e09faae4c069002e3dfc7c384131f0256a620093851ef9565e31586310dfe1c6c7c355918092031c055557d80ba023c0008f6d06f61cbcab1c34d032e0652962c0ad01365b441258f711ee607dcafb486580a205ec0a180cb1f0202b443283f11efa4b7413188751f0e1fb4b68824b1ee23dcc30e92f290cb032c7c080ad1ef64c6c3f3886514410aee0e182bb10ed14b61918f7906420ca41fb8129025a012c0a1830f1d1a01a424780ab015a3dbc42f8f7503fe1ab4ab195970ca614b242fc1c300be0b0404b92c510be065c9b7837b1eda0d340ca55638d5a562aaa7c05f05824b8a1fbd54302f6550c767813107ee3e04238846f08ea3df47bf8f892d5a196c2eac24b1ee50fde2368131025a0fdc7be847d0baa3e12aa1c16d2a854b3e15c82bf1eee4b3c7ba45d58baa1702aa1d5432a9e3e02aa1c131009611c423784751efa3dfc7c48069074a5ab4aa187930cb6558aaa7d54f019205eaaa7c17b025a012c23683fb1efa11dc7bf80690155550e034847308ea3e147c480552721544613188831f0d4f2e1d0802aa70b02f41cd804708de018402493851eee5454a88887b111e4b8c0e181c5038206fc7bc8f851ed63db406f93cb147a3e0c0b69312a797019423787030e123e249c894af0d2e10aa9c2c0bd073611bc02480c7081a530c9e58f8524de550c0e181c1037e3de47b58f6d02da01947c19391270a3e2444792df2cea0f5c27e863729560c8c7b95543a4de050c20694c3264a02f423785cb270a224441581eaaa6f076c09d53cb881a530c05e846f0b92128444792df279659d2a88d2df2cea13f4a8881c3038206fc7bc8f6b1eda52ac1919521848a3dcaa88d515008e018423780bd10ee222c20a80bd08de3e0ca889384aa2b0adc15c82bd1eea3dcc7c481ff2d8d544620694c2aa0f0f5c3188f86aa0b07dc7b894eb84b23e1aa63c4751f1152067b8825584aa3ddaa35c0c71eee1004a30c2551f0d418623e90611f09503e43a9382a79713fc992c4151f05229e453854aa5e707dc7d85167817e1c2c25250c7882a3e1a858c48f210f1ab43805077861e3dbc2c181c1029e52d408f4ead88263e0222bc4571d59418623b84711efe3e040349352a08f07147b750419ede03340e193911ef140660df8f6ea02b539c7ba501384a63dc2808c825017a49bc0a1816d1f06172c0f54fc59f8a40261268f869f8b10047be805f058e18dc23f8f6f081a3dec1cb8045082610547c08f8307ae02f496f888f25c64e140e281bf14da3ebe7c285811ed93eb632395069eaf13d4a07947c9e1f044495145158d9a) (q (ReplayFast.packedGroup 6 0x3e0a287c069001e1234ac88069091a14847c48f6f1efa3dec0078e8d1d9e16cc31586371ee6238c9a08f7129ce08ec11b8f75004a143c2be92871ed516ce238886902c24f52290c48d1efa3dec24c800f2b22106c20c8f6f0e36003c24695911d9e11c44348e8d26fe18ac9ea8143029a3dac025851326265afc01380e30c8255ea253c86310ea3dec43484a71efa11c451e839727061c0c38483d709fe3e24315937f1f09129e2e584a71f0a11cc0e2891122ce1c247c38f890c925ab427e85b2894f3dec2e584a7080241047678f890066058c38489dc894f0e9402785cb10d23a347c3870b22ce129c23a84411f12560495e857d1ee21484ba586570ca24974a9596b48a43013c74685212c1e4974a5e82491ee541062e588690932013c165840107e63b3c7bd816326361fac3f6882b112a4c8c034904103d54c8e43484991efe29b423784a0a57b518420082531d9d431e249800f2b22005cb9f5009816e058c98e4f5988fe011c161805f10e721a47b781c5257a02e2377c2d908e212342848f7f25ba21cc4558ee11eea0b0c34d86ee9dc30a6ca3f426b858609aa284c62b0a123b3c77097411ee53b86315863726fe3e22284c00f1ede57249c28f7f091a5642232c46507a907be28189a0807b003c15e95911eed003e8048f8110d214247be81ef1ee6003c2398f8503b607740eb8f6b1ef23db47b7831b007a3b3c0a68333049e49a47c387eb1dc1203e98d8f7a807b14247be972d03de3dcc8048f81001e11cc7c281dd1ef2076c7b5831b1ede075ca5a88690b960544b5b400fa0123e040de8f6f001e3de40ec81d503ba3daca5a8f85029e00f47c18501024220444318f58807b5cec76785092e69003e8048f8110d200f4b9d8ecf101e3dbc2848f7d03de3dcc02281bd058a025c415800f1ed6076c7c285c903d60ffc9dd8f82801f07bc7b9804520123e04434880f037a0b14971882d0a123df418d8231001e0ffc4218fc982a23e0a407d0091f0221a42848f7d03de3dcc02e808f1eda074c0ea81d71ed63de47c2880f0a025cb2770d31b11530fcc7bd4869817a3dba01ec62b0a123df48048f8103de3dcc05490c71d9e3dbc20083f507fe3e1c7bd8f830c5e172c7c48ee10a123df40f78f73008a06f401e96ad09fa21a404b88a90b7e16cc7c248698a123df41d281ef1ee60b1415f8f791eea07540ee8fc8807b40247c081ef1ee601140de8f7f14da0e64250888f111a222c434887910ee00f421382bf05723dc434b8f751eee493e0fc829b04f1431e86381ef045a3dca863c5091efa07bc7b990c7249e3dec1f99086a49f4c8c0f78f73008a06f498d87e7045e202443b805d00123db408f81d31ed5431e2848f7d03de3dcc1fe9087849e3e1a770c05f00c23dd48438f7e8a1340247c081ef1ee601140de80a908e214247b581d903a6076c7bc8f6d1f0a3dbc162805d017a4b8c96f90c71d9e49243818ee109fe3e0c9278f89269618ac37f534b87ae093c1cb8f8708123dea927d0091f02431c76781ef1ee601142848f6b1ede02f423881d31eda01740de81d91ef20b1497187e925be493c31b931d000e0f5a770c1ef1ee614247b581d91ef20b140de81d31eda01748048f811ede02f40ed8f85008a4924381847125c64b7c0548ee0a18f40247c084710a123dac0e98f6d00ba06f40f78f73008a3dbc05e81d91ef20b1497192df03b63e1405492490e06431c7c184ff1dc30f6c759862b0dfe3e22284d0091f0211c40f78f73008a06f47708f831ede02f428485071f0a07740eb8f791eda52d4162831b00ba4b8c42192df029a3b3c863c41508163e1c9a58f7a8a1340247c08f6f017a11c48638f7903aa3db49a6814f0a114d369a690091f023dbc8638f7903ba3e142e48471017a23e47678ee11f0607bc7b980a9058e0afc7c48f7508160f6c7bd92df111e12842528a6d0e0659ca9a6d0c71ef207547b6805d03ba3e148048f811ede11c405e81ef1ee6053c11695b6a18f40247c08f6f08e202f447c8ecf1dc23e0c0f78f73058a203c31890c69dc33dbc8048f81037a02f42e58151269a3b82804c1ef1ee65d5c8044ee182a207bc7b98a491dc25592babd73b08263b3abaac3f91ef95cee0f785d4acef02dc7b7556586363de2a75c0bb1edd3b860de81d903aa07747b594b51dc23e128c5c64f046d1f860a98ece8fb7053c7b7448180623dc20f7c1bd013a07bc7b581db1f0a3dbc3f087db231608ec95c8f71259605b47c1973b04b2171c7c48f87090210343278f7b0b6a3df28c5c7e10fb607bc7b5809d025a4b2a3f0c09d231507be0f787e11d9e054c3ed53ab902221d41ed41ef813a07bc8c5c1432596493c76741efad623dd402f82350476010c04e87db1ede53ac200865b07fe0fec0f78f871f123e0c7c08f79058611d438280bd0b964eac8c554eb846a07dc7b8823b2aca3df411a87db2d623dd402f81f71ee206f47c4847f058653ac7b7841508263e0c7c08503017a26823f0d6770c563dbcbaa864b0c9e3e247be87e102a24c923f0c40d1ef60c3c7b78ead08fe0e5c05e87e107ae3de443881d503ba49a4a5a93731f095d5611981192ea73e1cb83975184be3ddab3bc09d11c608ec7b8830f2596050cb3b94eaae9f11fc7c456779ede1054206840108263e0c7bd8f7d1f02292493596768fb71f6c7b7574da4d6) (ReplayFast.packedGroup 6 0x206496f887d1e06060440b9675085610941a783530c6a18e428246ed9eea3f1434c465983923dcc35481f11eea11b402280df1eda017400384910916124c7c28f7f1f12072c401887d0cb2243a34cc24b1d9d1416282869926911aa606f80e310d23e0424384830b1907c606f8f6d203211b40e48f73008a037c7b6805d000e025c40092e31006206445592df10fa07c47c486a9091612342418f7d1f0a3e0431b8817072e3dec40d86970dda3e1c20688731d9d206e067802504fe060e1a68182902f11b41eb46a981be3db402e800708da07247b98045012e2064401887d03e23e2497192df019e00947bf86a904fe0d3478188168d533dfc236805d000e0114401887d0d2e1aa240bcf8509223df431b97388d5311b4215865987360e647be8f7b07ea0fcc8438ece83e311b40678025092612542478f7d1f0a3dfc781839b03e118260078249049e3ddcac88ece8baf10fc2d085868853091c76742318032007c00780ad10d2089605584891f01004e00982308393037c7b6805d01c603840038e8d040a0c3c194812906461da47bc81c90bae3df40238225002a17dc7c484291d2e11fc7ba86090caf2004430936e8c1302b496595111d9d175e06f820501c2038c74683290ed204d4013865505ab5ab41f684910b1907c6215834d2bb9001e0128007046a07c47c480071d1a0bc416a84d900290b560038225804a08da0f8c1f1000e009437382c905863de47ba8225046a08dc9ef86d706fe09da112c007004a08d40f882c31eea1abc15e8f7705923de437382251efa001c04a80930116033c012830f06460c947b582370c56197416a8ecf082641dc7c042d582a64f5408f8f7b24d256fc3f596d11ee108960f880071d1a08947bf85d71f120b2416a8f788baf009c01294bd0cb61aa417885d685ab001c0128235044a3dfc0f882c31eea1abc0038e8d05e20c94160c4d90ed108960f88007004a108c16a82f105823de419182250c123e241618f7504ee1b5c9ef82368c13009c32d974b09aa5b1c07442c185e207c400380271d1a0b241608f891eea196c35585d7aab25d2a112c34d05aa0c3c0038093019e0c8c7b582251d9e3dbc0a7811f101620542eb849309223e247c282c31e063dd41af8f6c8baf006400f800f2c2e02aa112c019003e003c1128f8111fe12147bb96990155089604982d5000e0c8c7b5830f019e054c08f92690fd6512c2118025044a1206b0c8f88844b07c401286e7058622247ba82730c82089424042d5800e0816012823483e3001c0128235000e07c47c482c31eea3a5c164837f1ef1049e2eb812683e3001c067802503e2124c24a848f1efa3e147bf82d504720c3c1028f6b0a0e4dcc2ebd26b2ce90816012800705aa08e474680df01c60ca41918f79040a195a214c2f101be0c8c1b242d583e2124c7be848f1efe0e6c24a8f85000e025406780270032007c746862b07ae21b440a82d5069a4954781801501ce3db216ac1f10c56123c7bf84951f0a124c7be8007019e0094007827f1eea0b047bc838713620c3c4858f6a83e3001c00f8025001e07c413f8f75056e3ddcac88ecf046e0b1632582b984c63e1a0f8c01f0032001c01380251d1a4954048c4d9046e00563298658800f006400f8025001e3dcc16382b9057e3e247bb8f75002a001c13c82d50df9001e7b982bf1eea0b147bc809106be009c00f801924aa00541638f89004a3a3435580071f0a07c426a8d030a4a03a20f8c4d91599001e7b982bf1eea0b1c7c486ad1efe1a5c1628f7901220d7c7b6834d05723ddc007801f002a564476780191ede175c7c08095019e3c0c40b881b0fd221f42158429000e0e6ca618f7d07e240247c140919ee60ae47bb800f003e005400c80ab057e3dd4012808f85a209da00ac0191ee6175c7c082bf1eea0b147bc82c71f12022c0678025001e3a3424a8f85002a0e1c13f830f05e23dbc35585c92ad60c9cb5c8f6a802b0b1c7c4848f1efe124c7be839b092a3e1400c85d71f020afc7ba82b91eee0b147bc80950122023c0678027003e0d3492a835f1eda3c0c40b881b25be21f42158a210d2e3decae58f7103e200540188ecf081a541a2ebc2c71f12003c24492ce827f010402785c50a6a11cc434800f1d1a4b8c43b87e911164c6c9918143298201a41d2848b0bae13f41f68609027e190c26c957a8c1301042e28869001e4b8c2eb87e90a024c6c7b581430275109e23a84991efe29b4991869b07322832101c02907da5ab4ba5846d09223dfc7c48f85084e3dcc0ff82031eea1ae434d860907fa10041f98f831d9e3deca6185c507322834918460983ee3dc41018f870c12096c76746099f0e3e1424c83f507fe3dbc2ec86250c12453a213c06109223e142368869008a0b1c2138f870e0a3dbc0e29248884f0ff420083f31f063b3c7bd94c30b8a0e64918888d048221e47b8842703f21a6c7ba480988ea11fc23d8f811efa3dfc03488fe8caf0b047ba45b5839a010c434814d0b6a19043f387e910d620244eb811f09fa002400885b31f12293c7be847111e6553c31590148c8321a498e45b5839a010c4348001000e000c018811f1ee2204496988e310ea18ac4798f7d0cb63e242d9c47505924b8a290c5c9038a3df423885b30c5a14822d9c5c9038a3df41cb847107ae4b7c44789110e0a14867c384150b6a)))) (q (q (ReplayFast.packedGroup 6 0x123401e88028a0b10947be83d51f0e097c7bb80c70e0a21a423f86e7002e3dbc0078665268214147bd840b1f0628f444792df07ae0f6c1cd84ff2e8e3dfa282c4251efa1b9c1ea86651f0e005c007825f1eee031c9a0870510d23dbc1ee852125be3e14447848d0857282c7bf4425884a0f9c21283d51f0e12147c087051ede12447c285c9085639041ff85d888571b9c21283d5090a3e04b058f6f09223e142e4848b085614143e486dd0db21b6c36881bb18e238d46d98e3f17e60ddc10785e714da184a282c6e712dd10ae5e287d32e3110961ea8f872ea20f547c38017001e56421eac42b084a3ddca8a83d51ed6104c7c08f6f10d24c94214c471038205442818429001a2682214c151085110967b795c90a0a10947c4450588263e047b7800f218e129c7be93851efd10962068f7b08263e047b784011efa14849c28f850a1e3dfa1eacead07aa10947bb840d0a3614147c285230a1d146e7b795a91efd14162128f771ede572400784a71f1210042068f7b0a423dba253c48f2b210f567b78007001e050409d954302da3e0c20084131efa3e049c28f7f090210947bb840d1ef60e5c2538f8509fe0f544359010894f104c7c084011efa3dbc9c28f7f084a3ddc206850e89033dbc0e281bf1f5d1096212842b88023df2212d733082a5484a8a8f6f1f064e147bf839708e221a40b284291ed610941288f70885307042818464884b001c024806903ee00ac1d58e8d250e4ae21eec47126710df67b78471091e12547bf8f85270a5cf21a9c4911d1a0d4c1f6851b046d0d4e0148236858b058405b830f0082001c00782c51eee217c404834f9f12098c12b8f871ee2192c47142c585965b0a118cfdf1f090816b7081ea83e300c48048f6e839717c431341c98c9655da0c1cf870306192c7b984130d31060e2448f870e321bfa04bc23506463dac0a980971efa08dc315800f058a3e24404967727a9025e11a832323163e1cb83850c811b032c97d40139d9e023404b800f26aa004a04bc069002e3dfc7c384772ea9023602685d480273ddc005c25d1d9d001e0468f7d03063db4003847d08ee07c47c2400780163e140e480971ed6109404b8f6b04623dcc18c80971ed6001c06780131f12072c1a9401384623dcc0468f7d012e3dac02180070c6e081497192df105a004a118c0971ed608c41a787e0846308c4767834f83063db40738097004e006400f80251d1a08d411b957b0c8a5d4a118c0971ed6002c7c281c9000e033c0128205084a1ff2102c00b1f0a060c7b6806103e316047bf41c98032007c00780ad10d202ac2438f80801700940058f7303920c3c11a41c980163dcc0e480971ed6073c0468f7d0a0e060c7b680e701ca001c06780251d1a4dcc408887503e24bc402f8061001a3dd47bf83dd06be18ac74b82390d5e0c943b441f1804a08120e4c00b1ee600947bc81f103920816253862b046d07267bc808d1efa033c04b8f6b03e24dcc408887500163dcc0e7850703063db40728007004a4bc400683dd0c5608e4a228a74801707240468f7d040a3e2431b80971ed6073c2838007019e129c00592f0840b072c1028f6e8397060c7b6802500be01847ba81cb1efd081611880971ed6073c0468f7d0a0e001c067814f0ff1072e356819304fd060e1028f7903963ddc2408f73011a3df41a782051ef2072c7bb800f29d6025c7b581c700ba010c00380cf0ff620541be830f03060e1a1bec1cb1eee53ac1be420583963ddc2408f73012e3dac18d8204839714147c484811ee6007c0078231039614147c480971ed6071c02e808d1efa010c003846d091e12544018f7f1f0a21d41cd850707a90d3e8308428840b53ac2828f8909023dcc04b8f6b038e01740468f7d0086001c01286350ff608141a788791eea0d3413f86970d5a3dfc1cd842a8c6b02347be8019003e003c236847101563e0406484288a0b02347be84811ee618dc04b8f6b0a0a0c642534505812e3dac2408f73063202347be847f012e3dac0e3800700ba010c4018875100220c42408f730c6e004a253c08d1efa025c7b580cf0032007c00780ad10d202ac7c0848709063e144858f7e890305f404b8025046a0bc4074c4d901d10df604b8f6b038e017400380cf06a71f6c421434f812e3dac02e81c7000e010c1be4205812e3dac02e81c7000e010c32b41c9812e0c647b5408d811a025c7b581c9011a0c3c10241c986323dca046c0971ed6010c00380cf011a11b4248848b090a124c7c28f7f1f023e240e7806110d2200c97888950a023e0c1f883fd1ef63e1c3828a0a811b025c1a992690fd6129c767808d1ee60d3c7bb81c929820ff4b4241c9a9d64c6c13081c8869f0094007834f10121202046c4a71d9e0d4c93487eb048e14147bb808d069d129e1a98811112a007c1fd83f507fe3dbc7c08f7b1f06172c99184a71eee0d3c86394c68a0b025c1278f8707fa0fcca60880e86a7025c7b58353084b07047b74353812e3dac067811f0fc20ffc7e48f6e869f025c7b58007019e006400f800f015656440568ecf1ede05340e0811f108649a4000901a83e3025cb9b41c991523e1a04bc01f001e025c0e48f73048a3ddc0e5d5910d31025e0e48f73008a037c7b6805d000e033c7458e8f08da1aa40f88f750cb23df43768f89092a123c7c28f7f03960e6c04b92e31006) (q (ReplayFast.packedGroup 6 0x7340048f771ede05340008f730636093c1208f8700063dc2000c0091eee00047bc803d1d9e4ae47b88031027e002c7b58f6f029a032c7c081cd015a0104b588f752a9e1fa43204009800200f47678253048e00247b881f71ee5002601e8ecf048e08d47b940019ef2014c7b9808f00120004187800b1ed6073409f80ad007a3b3c7b7814d25864c72047c30f00163dac0e6813f015a00f4767804110ee4b8c41292d3011e002c7b581cd027e02b401e8ecf0082001c0078f8101963dbc7bb833314c23db4ab18f4682c707dc9e5408f807a3b3c0058f6b061e16d47b74003811e21dc42187e700064c72047c13f00163dac056803d1d9e017c0048f75023e56fc9348f7b0fd64c6a029c00b04520caa005c03d1d9e3dbc0b082250306014c187816310ba04fc0058f6f019600f47678e8d2e820c8c19096e11ef2023c1a6837b05923e2432d80150c96144420f408f807a3b3c09f800b1ede014c1918f79058a3dd4ba08233011d014e02981f11ee5014e00780070272060c01e81c902c621ac09f800b1ede032c7c0818309fa02b401e8ecf000e11c4759967507b63e247bf862b0c623e1cae88f75057e014c0e2823083e304fc00592b914f63dc20e4c17b0a2e3df20b1c183007a3b3c74682551ee65d043c881631f0614449558235027e002c0658f811ede060c0b18f830a263e142e482551ee62094056803d1d9e05841024163830604fc01e8ecf04aa3dccba087910fce3dbc056809b0132001c746816303e24c6c7b88f7b257207dc19093ca8017002c7bb4183807a3b3c0c1825d1eed060e003800f028200f476781831ef20c8c2ea4183827e060c7be8007001e050409d83f702860c3c04f81c91ee607cc31b95971f1107ce09f80ad007a3b3c1208f711ede070c02093d5049e3dec7c395bf06fa3dd20e4c13f1ede070c0c18f7d007a3b3c0658f81000e003c0a0813b07ee050c18780ad00825d0431593d510ca3dec7bf92c50a5a1f9c3f48f8910ba55f42d94183807a3b3c0c183fd0571060e003800f027600f40bd413f827e002e01e800a827f00f47678f7703e63e1c09f82551ee6193cba0413f844a07cc09f81831f1207d401e800f009a55dca9a934110de2a7ca52806500d23dd47b68f7f0d36284c1a88f79064605c40ae8950827f07d4007813f1eea019c101413f807a3b3c2ea8f7d027e00f47678f8104d63dfc96e886d10f207d40f98f87001e07244868f8886fb553c163c82d2b0509ae0fa800f00d2080e9a0822483eb3df410181f5044b09547b941f5844a0b4c3e481f3027e11b47c389d30c963e241358f811ede00f476780b702c24f540fa426b844a07cc7c3803d1d9e1bbc7c28f591dc23dd2112c1f31f0e0b6401e8ecf04aa3dcc112947e84ab00f434c422591c61a049ad420383e63e1c01e8ecf04064e8c16c872b0e4a50c412b824b1ee23dcc113896d11c5080e01e8ecf04060a9ca3f4203807a3b3c74687cb1ede0e2412b824b1ef23dc47b9829b25720b147ba41f5880a3dea09fc2251ee607cc7c3800f03ea1c6c3968f891f020b1c31b8f7d009e0ff41f98f831ef604fc43780ab1eea01a421385cb1edd04fe248848b1f0a3dfc030813e83eb0b641128f730c5607cc7c3803d1d9e010400782551f0221a41358f7d009e0fcc7bd803304063dd402f82bf03ea04fc7c284910156019401180691eda0fb47bf852308de0e648c78f6a827f0fcc7bd83fd1f0600f47679047027d080e0278007001e21bc1ef83e504064992135c1f3044a3dcc12a8f811f0e00f476784710a1209ac7ba829b04823dc2135cf85007a3b3c020805f057e21ca12acf8703063e2431b9754844b18ac01e97411d9d07ce286803d84aa18ac1ce803d04d63dda01ec39d007a3e241ea8f87002e01240078225073a095431581f31efa00f47c483d51f0e005c024800f08e202ac247837d1efe223c1cdc39b2e610e761ea8f87018e5d4212ac3d51f0e005c12a8f73073a027c304439d83e63df41ea8f8704aa3dcc318803d1f12005c7b78049001e0e742128f77011a129c7c080ab1efe11c424a839b1f0a0f5c9258910884b3dcc1ea82491f0d0e760f98f7d07aa3e1c12a8f730c6200f47c480170092003c1358f770e160892135c1f31efa00f47c483d51f0e005c7b78049001e02342538f8101563dfc4348471092a0e6c7c283d7038a1724438882b03d6050c965425587aa541411b41f387aa00f47c490c72c023dda01ec3d51f0e005c0248007007a18ac317862d1ee63df4a738f7507f63e0443484750e0a07cc7b881f700560e541ce83a51ef6287c7bf41f387aa3e1c01e862d1efa51ac1ea8f87007a18ac3168f7d07f63e043178f7329ce3dd400b8f6f001e0fd41ff8f7b1f06172c213848b268100f61ea8f87007a09347b9403d807a539c47181f2807b10941ea8f870dce005c02480070cca00f40fb802b0bf219743c992b8807b1b9c1ea84250cca3e1c01e8f811ee207ccba1825483e70f547c3803d1f02101c7b884251efa11fc7bd839707ae21b497580c9002e003c7ba948103e64d0424184af1efe0b64140826a807b00f47c184251efa0f547c3825f1eee1c144348f6f08163dec1ee852125be3e14447850f085500f62828aaf084a3df41ea8f870e0a21a423f8047002e3dbc51e888f112a4b7c1eb83db073613fc7bf8f850902) (ReplayFast.packedGroup 6 0x1d843ad8e989487290c1b68375178d32b61ba837119593d6607097489d331d9c74c45338a663d645cf4f6bad82162a7acc53306e232ba524c7831a7128e63c48d5481ff03fc01541e9837e07a23a8c6cb0ea120c64188a388a371e4428d49df88fa277a214c0bd085105460a88a48947b02f451e4f4d88625c9a7a5c6c328a13d1e2ce93769e7311d49a84f23804a56125dec599177923fe3eb88fe9e331f5ca4a4f1188e24e0a781c6e313e93b8614e928c86f71e441bd49b3853e56f2343c68713653b3e2ce97209d6f018c9a14eb382d249b2756c1692d5d3a3e2a996ec9d1b13fcb3c4e8b809a21ba71fc799258138d62cf94129bbf1b4c9d24dd980464f726ebc77f25a1362e178956a99431b44aa44a278d7e289a554c6bf15512f162b0911e969f165c5a742e385f20b8a5dec37528192e962d095a6970b1decad649b98b4e26e25aec59328312d5e1778ca083d302c40f44b45838e5b3259fc5a70bc21f0c2304b2183aa21ba588c1511fb92b363af95d892db1b6437a83e712d90c062d386df09660c0242ec7d110b92a9e209840d0dd529ee2c983b50a864cba53ac5ad021229862b294428ba3164c2e84a4f8bca1ff4335904307a928e6553803e946b15bc97345ed8d1655fa1ddc5e50bda0eea510c23711c617d43114a138faa0b5c36c868f2e0528463bb95248fcf1b7416987e723ed28363ea96e89417132c1db49dda9ce0d8a240c6c70901275e2f796e30cb926c6348918292a308cc10449478ee253ca487c7d70b52525ca1547518b2e1d42199c771066524363dd969f072518f62f2863c92171ddcad748ff8b4a592a12dc77904b523e60ee838e91e71a2c5d248d589964dd2468c6c927f922ae307951910c122a67378e770dd239d2451c7910a5d222e2df8d0491070ddc037859b246e0a6243ec5f70bf609fa17bc0e105ed21de1e58c2490e710d4adc84d9022121ae6f0854716b121a637f86b090cb16ac279455d8f1a1572431c67328d9218616f836d06051d4e2638753132d217e904833090bb37641834837ac7205c241ac2e5289920c636a9240905b16545c2481b86fe0bb4a1a41cb8da6072a40cd2b72a1a588240bd6952771203e0e687632d4d202629e88d0900309a45de47fd8a6e07d23fdc5ad03751fe69418a388fcf089c11186dd26211446908937c8a1f144428747e1869219ec19f8b208fb711c447c47178e3e1c5c3e547b382b61ca23a7c76505e20bbcaaa850a8e570ddc1b88c468e331dc450846ef859228d44ac401388f6004a376cf4d088e3d2a357cf91211d1aa6016803700723c6234cc02502211a5e225844923911a0608090208cb31eb4b3d46578d1e576a327c29b29a6512c964425584d20952320c8ef0e8e183231cd003243e47bc5208f628c6b03748aa46138fa650121aac69f216a0d52304c6d7157d175617294b31d6d16d61f0879509921de41fa950d2e522374955802a8b67505c10e82248a5b44ac2248fbc84c31f2413094630615148e26c84d7248914863bd952b0ed1146e2ad88348a2309344c0450f9302092c11f8f228a1b16ec68245098daa228a282c54312cd129e2ff81cc891700941104481893a1c32215c6db0fa648d212dc7d3290d090e121919f22be09047b4424384863ce412d914a884f3cd42e48f30884b3c4c2e48f6687ef04b41768d8a87e71f5436e82d30e750f561da8a5c879f1f14235439d85ca511409a802a86fb1d143a0859929e50dee2fc83eb0cb90d6601580fd1f610d4e17288dc869f0fa4ace43338b3203c4a7942c9a1460b242a385491bad0a0e5ae8b44811f023c7f48fcd05063f82164d0a30592384a18dc4b324a10b2685185451bbd0b161628b63169614dc5ab42c5858a1ecc5a042c58a862cfa15cc2b920c6054c78842b982c2053c77d428d868a2c42144c75f0ece0cba0e8c7750f1e55fc95081d1065e220ca8f960682cf5b3c0b3426b85be1afc1ba821506b209a44a3819d060509861e384f129bd095635e92d8849f1d3c2f183cf286e426c10588d484630f248124229879a13dc3b18c24844b1b8431342058faa50c2101c6d304ea55549d241f5898e0ed42cb84e083e707742e041f18dae09cc35b41cd886a4e9a0e4d7250b3216546f541838daa1b8c01f40c5818a4b920a6c6e3299104fe3b2875d0659047636486e90bd220da04bc9e92cd2573a047c08f23460a248ac408f851a0a1c8a940538f8a06ea01ed2b9006307dc951821e80270e64a5d400f8b4211aa005c6f90dfe123c35b40098f260cba003c6d527bd000601e8ecf0baa000401e8ecf000e3de4164834e800f000404a803d1d9e0024003947e8003003c7bb803d1d9e091c7b9800f1eee000401e8ecf0016404a007c001027e00f476780cb1f0217540078f7d08e611d47c28f890cb60d4a007c03d08e211f47c080131f09002e0fb803d1d9e08dc0058f7704c23e1cac7864b2e9e3df2005c13f001e032c4048f811f1211c432d8f7c800f04fc0fb82370f26026c04c803d1d9e001c746831d279609747bd80971eed000609f809b013200f476780071d1a000412a8f7300120c74192825d04ae3ddc7b881f702c6025c7bd400980163dac09f80ad007a3b3c11a823b25723dc4129825b1eee3e1c065864f1f023dbc7be811d11f1000e18792b88003002c7b5813f015a00f476780411ef2))) (q (ReplayFast.packedGroup 6 0x4b4c43a8829073648143d9819703423fc414f92f8873718ac03384710736277c1ed839f0a0655ec2be9228828b413c822847102a2030628193aa8063102c08c8023006205d49374031a572008c018840b2572046401192f30c3e03040a2439b88e2435a060c0c105610aee3c9802308160fd4ae691530cba4d6c3e486e30ec617e427a83d0828b05d4965407783ee08d420383f52402102c90f85030046412c0a2881110ea59d49098119061e05d493792f71ffe238c3f787930502411cacc94dc8047102c1fa840703ee430c95c82bb0232008c178814f00ee487c900850307361f7c11b439b81b243e406e82f103ee4bdc7ff88e30336228ca038adf0202088a03bc02301b2033c013801f21860aec0e092b9061e102c1fa81f70092047c969882900ee481487685cb0e5207a40cb8ff125f2030497b80830a620f2c1114077819e0704187811f102221d405e80dd01b20bc453381f708e208dc31583db07ae140c0069089002a1f7c916926f057a4752011c04903ee57dc15d92b9061e430c20583f5080e299c1cd92cb028634b48aa806511c618ac01180772402484c23b90fe80ef4064031805900ca4b2c0a182bb25720c3c861840b07ea02f44ce9089050201da80cc8e30c56018c03292cb02860aec95c830f2186102c1fa84070116025487f920120320a044ce50ffa1ae21c49348151259a43fa86bc3db2e72140c90b5019811601de7f891f921da111c0cd930d00ed267647180652596050c15d92b9061e430c20583f526b64c3c16c8c51020e1c0c4ce97450b9643b406a96b6933b018c0329003242e43fc2238127833625d2011c04903ee299c95c839b1a5a4554471805900ce019496581432bee430c15d81c1061e102c1fa84072032041c085945300464d6c6289165133a02f484490d7056e47548e590df0a06035409350d7a1ae468a4cec06323563fc48fc84471339435e05d90d7236e03542e596b6a2cb018c0338065208e3ffc95f90f8a113070423884291086035487f402380c6008c033821d05621b8c1e85019855a087a696d16525710e6e53381f7009202648b2915485774ae4861840b07ea299c0fb804905760e6c02b80d7065202648aa439ba032070c1bc840714ce07dc02490a5213a34b48408471017a49bc47181430c561e4cb1993612bee07ac850839b105140662038a6703ee01248c590a5213a4224696908108e208dc192831d24de4e5431581431f321f7cafb93cb21420194b9c905710e220ac0f447df81ba03f4a03822285774ae486183f5080e299c0fb804901760aec8c590a5213a42242388047046e0c9418e862b2032036406e9057280e005402e81bf26b642bc14082bd0fbd406602380bb2bee4f2c850806500ce5ce482b907d25be06fc80c518b94ce01248c542bba572299c02482bb2317015c06b8321065202640b142bb87ea427420390a521864ae42058a6703ee01240238471057645963c988e2a2b305a406b930302750aee0e18379017642ac696963326c205948aa81eb00b20aec41250c3a572102c89b83f5224e45640b490650a06050c203913308e2299c0fb8049046e0c3c315879307b621c493495870246430c067806522a945661fa9127080e44cc238840b226e299c0fb804924de4ae496592f722360c3c04c80ad1f82238c02d879322aa033c17880d701b2037483290c3002a140c0e3913b057a4bc28aad3cb2aaa0c141115153a5e657342f783f50c41453e1c987c30562019c74b887d1a6e4f7c1d2865ca2971e4cae685ef277a34da004c0c711c6015c004512ba276449c31b910aa23f33b44308d7ca2030dc41b68ba8a18f1eb46c950c59c22393471785371c0d42d68b2916ca0cf10a486e5059a16a419c0df9058a16b071c0e090c4a14709cc9744f818a7249fa5eacf8117aa16546db509b809a00ac11b823509b2501a843c6852b9941de247966e81d3064c0744f119e22418e9f293c0968b019c92d493f8a022d121aec1d506ba24fa696d0ab0b9642922e2cd2d226617149e350618632422269bc0492c3934b62e393c697af03ec0d94b25a7c616642cb8bd6963b338c29c8cd896372c6c6968b250a722c72696c53b0a8e34da58dcb1b1a4615046964c1388ea304a823d1b51ffe0a1c8e74707a4421c1c8e645459c1615147285041813a07649db40f981a6067407c5025877a2e9280dc769061203749e5501980be0adc971501580be016c7ec498d8b2e0ed44c683d4a0274b942335011a02237043678c7ea0231b343658c5493b7276c63f86c31cb540262b28230841309c42ff82089fbb1594a3c4fc98ede1b1432c4fc5893a1c4a707c55b026205d4707802509aa036c28d95c29f7b38043608d9e9f5f0f2c0e54f8987d23a3a7c3c6c70d8a370a7c2c6bd0d823312792c1a71e4a2fa40778cd89f07009c08a4e0f826204540ba4971a8ee383a1fcc3f912e1229e4538810969743743849100962732ec5e580f51ad500160cd81bf01620012574cae92e0a03c40778cd695d32d2c57480f516253e062c9859b17e93dfe5f485951bd92e7e2c88b9e9efb3df488b870722693df6385870522393dee3628cc49ef3367435e8d9e9eef1d941788e0e9eeb04ac4a54f739b4203d45eb4f719ce61afc7304b3996661b1459c4f6f8ec214ba450c4e7114221827b6c33f1a550c0e45083029d33) (q (ReplayFast.packedGroup 6 0x58c01181f7111a05bc4718e39028922361608163004607dc024888d07f6224c4a596b50a164d6c45196952bc5228e2f689c50e4226ba449c02302c60154160888d07f612bc25e84b503ee012447187df1c724d6c44992b9064a0c740f9948d2612228c390815b0cba0c8403287630b19228e36e81f7135e0ac40ad80ab07ee58aa449c1f700460b0447187df046a22463c9887c911b0b0401181f7082e58644718e3910a64d6a43ec2e5065d0b060fb8237257207dc34282230c9a0b943228a6700920b0403187b290131e0440442c18d0a4d6c16087c3104b0a9c1c942c1a57207dc34282230826058c01180490582118c190c0690d5e5a5a160c1f714ce008c0b184130802105432686850c8a192c9ad822306424ae416082e50092209403487b2904b4ae419081630826008c32787f690273a5c15847f78c964f7c0fb868504464a947d8810b27e21934172832f0c8a19a4533820b00920dfc3fb87b285830b9419780550bbe07743b4857f05820a9c2ce938e8fef25d45118a2914121fbe1b8881c85830a04160806700c65b9c15887c30bc10b062e192a50c56050c024969701560e54357846d167e571c32782c120be429c83f9097212241547cb8047007224c2160c2c1016a02f47c542c185821284447889125be20ac1eb81e9211a3e4c9ed9094859f133cb4741238e12048c16788928f671da426cc4d90f6517b628d84d320690c860fb868502c605a40a240f9806a03e20b1ca6703ee4ae4965809911c61e4c0b183210bda1a14322803d22b2279c69b45eda5720c8496588e30132008c53381f700921f7c18480d722b2279c0154163a572238c2f681628fbf088c2f796b48d5f0eaca59464f9f221abc3278f9482c74ae496588e30f26026453381f70092058c15d84010d0a1914325822305ca0c2419780d92df21ece26b802a85774ae401181f705761d9417296b485774b2c471809900920aec2f7902101b200f215dd2cb2572238c3c980990046299c0fb96b50ed20c2426b8d3682c74ae496588e30f26032404c92f70046299c0fb804902c6192c32d8653082e5ad41728015099e0c249b0863502224a242b8416382c610040ce416382c64ae447192f724de008c53381f70092421c9ad822305020b9495182bb1bb206dc394c7c50725193e225909e85831fcc3fb92df112a0f5c25090990b96417215dd2b92596238c3c980c9015a027c04c92f724de299c0fb8d370c8a17dc84990a521023e648329057215e427415d8039037e11d415e8df282c719a40ce8162857711047c8843f211e112c7ca419da5724b2c47187930132008c53381f7009219541f196b52a1a34dc18441638cd24ae44718793210e230c9ad803d065e4ae4471879325ee49bc53381f706fe453a039c6e3063500c601a81a100e5008e01892b911c610340118017009207dc0ce82bb02c617bc01e4163881a238c011804903ee005c95c819d0f26299c1608162873704640e096ef039e430215dd2b911c61e4c97b926f002e299c0fb804902c64d8406c85ef26b6088c082935d0dc60ac473c887c833b0bc41729555044500c60fb8237009207dc95c840d0046005c0ce83c12a1a5554018840b0fbe05d2060c0c1023d07a68e0911321b23f8c2e581e8833b012420683f50046005c95c815b0ca61e4c53381f704463ec4182901a82b71e4c0fb95cd0cba088c2fc9696829711c423a846f23f501c621491c680631034011801703ee01240b48031257100f60fb939880633ec409495548047102c20381f70092008c01880712096487c852913302b600f487c806501be55540a2c22300ef4a8c11a403d880e44ccb6c91dd0386412c0fb819900ee3ffc0a28813104a079c05d91cf054a00f20a2c19901a6070c0c040778332034c0588035100a4dac3fa407180464ae497992b903ee01241e0861f00e2019c0a2407183ee08dc315807100ee0fd4205802300621ca423882bb00ca018c0a5900f2142420483e90571f325ce405f8035050e0674769886c8577187c95c81f700923ddc1e0909a80ef07dc03b82bb046902461cf8090857707dc15d823681230f2cb33843e80ef0e7c02481f72bee01a453392b92a1a0242038c02303ee012495c803d1f620a9c1e0839b0c9e4ae401181f71f6200f414088e30576194c1528a6700e21c0c3d94071809240a47e0912d00ee00d4b6b80708c9f4ae401181f724de3ec41e583c1007a0a0447182bb0c560a9432783f5081600c43948471076202f43d987030dea57bc21f87ef147a129448890ab2452170c098812d0b811fbe447888d25be1fc4b9c90491d2a3fda3d9d2b903ee49bc7d883c1007a0a9c3278049265604a4afb926527151ca62039201240a411484e96d9224e476c05e815b0b96070c0f588270fe2052c01e82a505023a547f8414bad7a4ae2091c4750e121292018c1f7006208d2068c47f275500c6011840b07ea101c53381f700920c3c018904b243e48040a585032e223ec4408861f10ea59d490980692bee3ddc04895cd046d00c60fb82370062102c315872908e2034440888750f660f6a068c30f0062008c2059029226e03440a5850302451ece28191368e5300c41fa9126873701a40a2cf77213501de1e080652aaa039cabd40318046102c1fa8a670092070403b92b9061e00c4a73862b0576194c0a289011022) (ReplayFast.packedGroup 6 0x88c18286450c9a299c16241ef83de3eec162c0690ed20eac69b41ef888e110c7db414b8296448489887690afa14b20a5c1c102963fbcb5d8ffd1ff6140c090876901aa15fc7d3414b8382016c058814b23d2478423f81ee8297016c22482c523fe47d42be876880eb002422081230802104c01c801500ee00140118a6703ee238c32686850c8a192c1118107060a571c03a922523da40043b484490afa485203ac075029610a48f8844b2009052e8f1844b1fe501d6891844b1f8500260918401082600e400a8005004607dc024800900ea4ae40a58237038f050c0fb86850c96088c9109203226a47448f683210a06070405d8397242a11dc232414b801201d4091840100ee00e400a800503ee012411b8071861e050c08c8a6703ee18ac32686850c8a192c111830506420e6c0a5905900e202fc0e3921923f610a4897407180e2475a0e3c0610086200c421887501aa5b14877411f8d62204a03ac123082600e402a80050232008c53381f70092238c95c86850d120b6411182a5054e2244190938f08c616743fb40098246100403b8039002a00140118a6703ee082c02486e711c61934342864526b6088c0858107060a047c03a9701038e4ae4004837f08221eca0e3c30514ce07dc11a815188ea18ac0a1830f06420e6c0a881c707b65b141ee850323c9071e0e390e721c20e6423a82bb219e439c8708709017e287a0e3c475008601740e380d51826210c1c2c0bd222501d623a807703ee048c34282230072041c07e935b05021914344864d0c56100420980550286005400281190086008c533804900ce0804b5882a1136634dc18788910642118c1ca94d50fee170c0a883d700ea01740e380d51826210c05a8fe280eb0aec87390e11f4602fc03a415190e24b7c934888f259a3ce415d411f80ee07dc09188e30d0a088c1828039020e03f49ad82810c8a1a24326862b0dce100420980550286005400281190046299c024811f00ce0804b5882a1136634dc187889106421ac41ca94d51d2e0e14745846d08f60f5c4389269259a43d40a890bc88f711ec8f043d9a1c6436c7d393d921e1047e31581f7023e0e6e03287b2823f0e6c1ec81c7023d0f6687a90d321d2438c281847f0ed20f6c2be886d07b243c208fc0d5094a469c8f087690afa47d4009887b25a6000c08f44a588fe048428191e923661da41cb857d07ae483c43683d990f2004a090d3ab02410e6e8ff921d23d643dc1cd850307b2035484542bba1b2419c85b412383ee08dc091935b141e048c9ad803900ee07dc01187df020e03f4085801500aa001408c820b00924ae43c9889106fe0e0c15d8aab0823264400b8aa514b62b0c50d85990fdd0aee01582bb01560f8cac642bba04200ac1f184170cba067624486fc824707dc01187df2a7a38e410e80738f864ad41c94039a5724b2c4718793013201dc53381f7009200e4342864504460c143d94039a596032400a8023033a105a00ac0770046299c0fb8049082a10440b7926f25724b2c04c88e30fbe0c14461935b00721cd427586dd153a194c00a82c109d215c201cc1f714ce008c03b816f25724b2c47184150fbe0c141ff926f0f260014461935b050218ac056809f01320c3c97b8411009224442e18073057624c401c86e70cba17e48108681087e033c34b812312ea07042528811029e047a252c47510ea22542528705238a5b148e54975a22a3ecc03a911082470af409146978d2e5ae412f91328d2f445c86d91bd1fce053c34b819b15b924c63c980490bee1eca01cc00500ee07dc011841502de4b2c47187df25721e4c48882bb14ce0c141ff926f11864d6c97b80730b860a0404f8099061e104402486fd0c56046432e90590bf2408421f80cf126225d487791e3225200e47f9497588ee5b1443892df24d2223c08f814f226a44748b3913a9263046482c91e7225e3fe48798039829e00e40cd87f4922307dc533802300ee05bc95c92cb11c610543ef830524de1e4c0028119065e230c9ad809925ee012448882b112621e4c2fb82c10ed213a4abf857092630dfc74b447b808646fc7f791f5224a0af423d81c127b1244603b816f120349bc9b848c381321054a9e914b1c721b4ca5748a38f2a14bc4a58767058101de0fb8077046d224e3b787711be922363c08a4880eb00e4237844709424c1c03a465b80be016c0308fda859302d405e8fbe858b0e5c02342c19d4658f20a2c2c9058901c6038911c80ef07dc03b86850289058e0b18503218a14048e191ff0e12482a0b1c0430582141c90e90fd2456058c8e942c1a3fa43ac90391c102c70174609415b8a063c4203bc02303ee01da002c02303ee058c160800502d2238c03bc0770fbd00160fb8005046d049e44892b8808f011c23f92e0800b196c0fb802305821f7c0b1804925724a9400283fb07c65a5c032806300d2005c231864f1f3241940939056800b421c0ad935b00ca019c0318069002e2a7c14090af1f324194850907d000a415a32dc89303ee008c16087df111a058c02a80490cb6105c95c8489114654f46288ddf0f861f2426196e30bb5228e32d8417091207dc9ad88a304020a9c190938a9147105c244968305020194033806300d2005c5559057212642047cc909d214241f4b7196ef008e11dc15b93d8912707dc01182c10fbe058c0b78076911b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ec192801902224a8c1c24325809a012c566832488f70064167831d022214b21cdc33f09490b3e00c839b059e11ec089852d93e60f5a23cc01b08f2087a23dc25b072e0b3e167839b094a0cf423d442b8dae1aca102c6db04090f6e025804902ce0f5e1ed89588737096c025804907364a9495195a10f2a0f5c214c16712b90e6e12d83970032044c1c2c9f309d1096e3eb842907360b4c12d81ef08f2094a12dc4bd07e61a2434786dd04b6214c1698385014e029404d80190b52169c08880830fce4a8c5df838721461c021edc33f12590e6e2ce8429070a0f6c4e084290fae006c3bd943108562844110839b0e4a094a1cdc4bd009e012400e96f107350f6e3eb801b07b611dc9dc43db809a012400d821f07b6143c1c28019021e006c10f804d00921a3c4c98127135213ae772824b20550f6e1c28019024e044c2f583da88f3006c9f095b0885311e4296809b0852127c2f580190b964fb42d285a90222248c95184ea8b970134024801b0dc2172c12993a90446595434a45eb809a012c3aa45cbacca029c027804d00921b5c15386fd0a1e594c34a452d8852257402584790852065c024801909d63c3c2af816689d7012c0248019021e057223cc42908f21292274c959068a24a2252ca01069224b224fc2d908ff1f5c1c9425384a6092cacd4479867a11e42b5847b867e256223cc33f2b6a0cf44ac447794220882232c569254110a62b595b4856f097415b42cf8096012416744118ada56d21eec20b2aa50f6e04d93d7253a10ac04243d98b3e513a1ebc571021a27a21ddc76709f10e6e027804919390e1609387d313720e121ccc07f0dc60ad21cbd669009e012c4f4855b20d257a21c2c56b097a0e121cac6cb14f50e160278049083e1a3c94c434b8aca042c99e4325809e012c2ad9634863b012c024855b02f10b3e083817085930b9c68d42c5821a577cb6e42bd8ab215a44f442bb803245dc08842b7848a3cc2129c0492b3608fc114c2451e2d07be36e943083d30c5c18a9078839f41848bc41c7a2e6420c18a907282c71af4374870c82b717ac1dd415184a63cca0a5c5e50cd61832093c5a51e75049655d8c2106ee2e82090c36f06e22e4208fd16104963cf208cc7650ec21d9cac48662817f159405ac10b25464a5499e951b016a02fa068d4ab106d03066158377175902feb4b83bf059d02d61749488812b039c0da40938d220f342b187a10f861f14a3d408b8eba1d7c2b1942280ef1ddc7558d0280eb159411440718bea07dc311404799d231a429c8c5a807338dc1348d7480474bd4b8740138026213a00ac7050e16475a009c34b034206647cd401190823d2a006c7d70bb5001689c85cb2445000e53381f70092008c0028077002a00e40a180550246104c20080030126025447192b90c56193434286890c8a192c187935b0446041c18280110736003403182a5053e571c2988441072a1abc00980470a065d341eb4047808e471c16191a0808f0adc15e91ac802702540458013008e470415b91a8802721c496f9269111e4b345a584a2801b01240fb8a6700ee00e409184010006238c95c864d0c8a192c3428223060a00141cd801502860154209868900224d6c140830f0c5602540498023001a004c038920723e24014831804680e301c406a92cd0182202c8f18ff30fe24f02038d0ef21ca056c7d54013812a024c16182bd00e201d405a8503002502d686c8201219d01d606a92cd0182202c96987f1105207a41008fd927824692038c071259a204496988751052011c0f48201235101c686e820121a9011e1ee96c523c9004e068812480230c3c31580950126299c0fb839b008e0b0c15e8013040246fc8e6801121b5011e87d92210022480a009d1b321a6469c008c0d50181003601c88e3257207dc0918685044601241904003824600e40fb8049257208dc34282230642001401c8143000601d495c830f03ee08dc315804300ee048c342822301fa02fc00694a5020e0e0c0ca935b054e0a9420985b10bbe073c2008119004611e423187f70026004405a80bd1f71010e0e785072e9a277a009cfef23ea11248f0400d817e00e403b81f7024601d411b86850446041c085935b0c96191434488f30c564ae4187831d064a104c00185b10bbe100400281192bd2073c0a180150046299c02482c50736047c29883950086571c2208163024a202c408887910ea277c00691f5038e478400991a6808707dc34282230216192c322868911e618ac18785b10bbe0464af481cf0286299c32d804300e200340a88047093e4314164404388f21a149ad82810c56073c0a18043038e0f6423d80d50a0e048208fc0632dce162205fc07703ee048c03a82370d0a4d6c32586450d124ae418e8325000616c420084130072015453380491366080415082c5023e125c60740758246001408c81f711c61a140938222801b003405f8384801b11cc0e78043073243bc15d90bb219e1c2402f9248800707dc00182368013268400684648007048c03b8a6703ee012432686850c8a088c182839b0012110403a8a670046001403b80150072050c0918413080218ac326864503ee1a141118107060a571c0a5847503de07041cb80bd00060046021839907b6200c421887500220f5c87384471f450f6e02d80611f490e6602e8e58872f01dc0fb81230d0a) (q (ReplayFast.packedGroup 6 0x3b62461c1d5036923060618086801300245a248a38012228a3d9c0090f65136600484d885830024160432180120c822f6c0090bd901de0048076912f002494f40ff801203fa448c00912e1223e0048f769033002440c487b80122c8243cc009121d144600485108b6b00242da42038012080a3a7c0090e9d148e00485228b6700242d9435980120d621cec009073918d6004863490eb0024810486f801241b2340c0090d01098600482608a43002429045d5801217523fcc0090ff121b600492d690a700249e5408d80120232427c0092e45210e004957a86cf00241b348378012505a41ac009278920a6004964e8de70024379481380125a82405c0092d2d200e00496248fef0024a9f47f1801257da3f3c0092c1d1f7e004955c8f83002441a47a180124e6a3c2c00929951d56004952a8e730024a6f470b80125432382c0091b791a76004869c8ddf002492a46ed8012247234bc0092aa9196e0048dd88ca70024437464d80122f12325c00927d118ae00493908bd700249cb45cb80124d52298c009250514b6004853089e3002492244ed8012491a055c009015512b600484ac8057002401544cf8012133a274c0092465129646788c488f7581c19744798dc650c223bc25b27fd10a62638539149510462f2878513750f6e9b4858887af1b8c55f43958b2e0ed41ca87430e8a2a6c52e43bb8b5e5a2a008c01113f10e6e4238860872f1b8c03f82b280230044460435f81d6225a14ac4c71551064e00496a7032610d41af851084e709cc14a81f086970d2c1af96a6870b12549b3434b8daa10d40e686b50bee4dfa18ed42905561d8c15fc5a1086a0734b658588857b002426c967f00550aee12d8768821f0bd4173810e84b70024908425387aa410c0fa422d91ce12020ccc3c310c9056606980bb037e06640ac880482930024a9d409784662f8a025c0d70275012699f813a805f1bb476b400980120124017804b0ad22172025c02f0012104404b402f8012012401785b12cba1f441164049809200240258097857a094a025c049001256ac501833d12b901260048411202e27a4004856f00121044544804904161f4492b8b8d267a02d433480eb012e012c52b8aad1542265c2f2898d113a28c445e965f13e9025e34880088097002480b8a728093002429a8149151200bc2d894bf012e012405a94d8809314d402580490851052629a814884a74a844e0414980121f443d287612b6a4a844e080090fa20c240a487c90b4a0aea0b0cefd02c241920a7c153029e3c4a0f2d267070d029e3a0874929f50296263894681370874370950e809f1b7c00e404d8daa00762d3943280371d9c7b740198886112c7fb40098032006c4ac8009009d0066004801b0735002600d8019009a012c5669665170a002453783491279002656880192caa4a8c004825b151214f40758aad260a55cc47a8899132e295c27684f128e1006e00c825b15120d2cada8535070a4a8cad0965501d62b44b388a57155a4c14a0189968033096cb3480190036050c4f495c1022627ca00dc25b13d20c74274400984b6002400d96692b8227a200dc25300120d2c00d801d07ae00241a5801b04a60074027c33d094900769dc9655057e1a5200dc0090696094c3bc825b014e026c027804d0096012400e801b2752143c11081e5054e4e3c19580a50792130c39c852c814b013402493a900121de4287801b04a60884153938f05364fe412d80a7014a006475382c50b820654add425380120f3412987d50d1e330c36c943108f1094e12d8009079a270c1cb8a8901360134024801b05b2094c9d4861b043e0d2c16292e528e2103c235895d1e1a2b2424e834914590e5ead289e8864b0eec18542cf821a50443b396dc857f1a3c0f2c7d5003611e40f782208013002412d8325059e00644f481e502920afc088857125460f6a15fc0a504b6029c2e08a89009a012cada825d04960afc1c4832b070b280c19f8ad0857f013402493a9220e45b420785c922d1052604d801b029108b605289e92772499ca9441e5814e029400c85c103ca27a2021c2570496451a004c325059e096c05380a50032010c2b880090b820e5c0f2d267060e06543b385868013026c00d800908f20526a188393054e11dc16c4009864a096c02180a5014e17043ea87c300364f841678a890292002400d93e1009a012c02484990b923bec79a8319048a09347a18425271e0204204832b08d627ba0a4c04d009601247778f09063209145018f0b271e59b2021c25b064a010c16780a7014a013c02580491df23d440a485070b823d820a4c0430096012400c95b50222052449e404394a25c22004c32504b6029c05285c1064a0b3c12d804b009211ec0b882cf04b60c9423d95b502862a24027804d0092006408a877b0bd6172c537897b03ca18ac0048f2d1e620cfc20783850085002631585cb1236071402680490012103c15f93a90cfa1c9c5344009809e01247a7847d067e00241168042857f026c027804d0092103c9d4850f1eaa1c9c100833f023e11f415f87c08c57013402580490c55172e026804b0092172c315cef11dee09342078efc8bd701340248f351eba09342078f668b97013c026804b0092141c7a78f2d081e0934a78447b809e012c024801902221bbc2b881491df23d447a28f60870b19d479b4325859e) (ReplayFast.packedGroup 6 0x2fc61a48b6e97c719f45d0c675190929a6370889092f7027416c465f8eba1d943b1877710be035c09d81d91689055e0ab8add0cfa19d47364625868a33f2146c67d06920a321fcce650d8632120abcadd024a19a43c985ef07f2055c1e68ddf0c4a25ec674812515ba0fe40ab86690bde0f346ef879308360f9c53486fd0cbd29a609286690bde055c1e6801707f2106c1f1823314d125ee1e68669193a159421041578f262b740928669185625ec0ab92cb07ea2b0c04f8d2d2b99055e0928add07f22e844bd801718560f0438585ef0f261ddc4ae8793024a17bc3bb8c2b002e0f04119802b26c24a8c0928add07f22e843cc897b0ae21e4c2f787771856005c1e08233108600ac0719361068a055c58a497b824a005c61583c10e1617bc3c987770cd225ec1fa8be32b3925ee00b812518560f0456e87930cd22fc469b8d5d12f651dc68d4d5d935213c24bdc1250bde19a43c98bf10cbe25ec6158add002e0f043858d370c3e1ddcace86512a5a15dc09285ef0cd21e4c5f8865f18562b7400b83c10e1634dc30f87772b3a1944a2b8669271e4ea24bdc12515ba2fc433487932b3a17bc4bd4d378cd21e4cace85ef0cbe0f9c696d5db0df92fc609287930bde1ddc615801707822fc268dc793024a17bc3bb8c2b0782005c01593611a0704a49954c2b824a2b741fc8ba10bde1e4c3cc86691bbe18946158571084233a69658003295e197a615cadd024a30ac64ec6690bde18946ef8793000656744bdc97b0cbd30ae09286690bde377c56e898d07f219a420d81250bde18843708625002e0f8c119880b261d2e862f78793002e19a41f4959d0466048c34b8ba113ae32d2091c1230c49304e1f889d6911f223c3d943f98cd204942428add18a20fe43e18c0e890b121424495cc981f53841c943f98bde1e4c3bb80170cd218841fc83c12b3a2fc63858be384661eca5e7c4bd07e52f162aa87d895bb2b7409286d925464ee410d8b5301fa2f145e74bdd907a22725e7c67506922dc25e2d2a30db24ee410d8b5301ae284c3c9896d15360e0c43e4bad8b3e3a9a5d0c7770be253325cfc5430a7236925a9c0170cd21a5c41b862096972924ba58730826b04d442f4b458bea2cfe11b813e9643156cb894a518706294256ecadd162719d456fc3451a012b763c98669024a005c3a787770bde505456e821b0f652b76334812512da005c3a78a1315360e0c56e965907220fca56ec6d9282a1e4c10f807106592b466ae853d1abd2b2607d817295870fd4001959c957737b429e8de082ef04a4198800326c205da48bc91717b92aa604182b094f71d943ae8a7a9513086c4054a7b94420cc2539c5f501fd299e001841c94b716442c98d9a94af0dd407a89469497152429e8b52935f1594a2e89af28e128c6227901293bb0bb44ee4a2d8b3a1f2a4eec9dd1d0928a601482209407581c19543918faa1c841c848d3ab761234550488b8b2e378a092c1250cbb19ec33a8e56830f168c0c3956086af13444454207840e1ad2092c12512e20d5c390968115110d5e4b88125002e29cc4b88125140619a43c9801714c604b452b412592e21f54501866915760e0c55486f50e621f245778abb12e219a4501838315521bd43ea87310db61f2435d837f14520de453d83f30f26005c1f389f3143e19749ad85e3277249ec0be8a67024a4fc45258a311b1a1db452d8a2d098e240c47788d329e6214458982fb06ae341c1348c28824b19ec0924abba76a25c2514c9710faa28a4556c383071d28a633489710faa280c3c98aa90dea28a2554c7d5002e14c41c94a298e621f2400b86690aca0f9c514865c953b0b949dc935b0659280e54e838312e249645df8a029543132c2cf8a9f9ed603642c54a9d92e22a244b8866907e64964501c793002e19a49dc848b26b6088443a941f14052a6e00b80aa9513005c53984af0faa005c2988390889f02742274a7b8da21bc439841338f2604ca539c38314c504ce19781332af129be3bc84cb0ed129a63bc84cf1085295eb198a570cb9299e2fc8f2310e9048e091841a94c712bc26080aa94bb0d1467c4a5b8cf637da525ca4b0cf60a5e14b8de294af0fec9964a51825a0caa525c67b0f352926965841e947b0b9409d80d7061128c63c08a2d8cf6387a2e9c7d30f92174c39844f58b56133c27a84f3078603fa514c5fb0ec617e407f84f494471f4c36d8bce90d721ac29c85411699287e37a83e70cc9286e9d8817888a7114c70a854916b1114e29e845294131bd49d84a03804a0bbcaea4a018b322e7a4f9c13109a2146a4f7c4ad0bc111ee176837f08f639e24b8c67b12e11fee08487fa93d304d445149df8d9e220a4e2c10500550cce2638332938316744ddc5e10bb616ec25649b38ec6197a4d7c3bf01fd26a6178963a934315ac43c499d8b72161476794cf086e10ec92f49938b2616446cc49918f5639724c6c7930cbe58bc4bdc3e70df925d6094802a92e319f4730495d9b1657524acc38301550c0e26380f50606138a49ecbdf0b322fc2498c2e5254624b629683069253134c437492381b2044248ec43d03e1246e0f185d0854716a4a158a0f070e07740ea94cf054651940db4911820e0c3450793c2921f01fc2d781b688f3169c23c4879a9fa21e478c46f78dee02aa479c4c910dd239e3278153005f00bc53184430896))) (q (ReplayFast.packedGroup 6 0x26e25cbcf811bba151c5aa4b7f97662dfc1b78b96909f1684371846b08c201f421687a1109d2aee5f98abb1a492fce2a1853d1a4519de06893f117e62f94628867712792fce5f2867117c32f842c8859917e52f866f2859517c132f665e8b9b0b2e2e6265ec5990b3632f264dc67d19353416165956699b70674a164cd181ea0d1a65fccb118520ddc5d54cb186ea0dcc5c94ca38a8614e466d4c9f868a328a64ec6751809324e0928c92993703440928c99868a4a3a5fac1250cf6351a5f2cbf517ca16546f44bf58b2216645fa4c938cea352a624cdab0d8238a2621c17b01ae05e25e1c3cd19852e2e2a1853d1bb52aee29c8d30951b2aec2a18c9294a710b476d458b8cd2026a0c8c1910b1616243b396108b1706442c546dd8dba2aa2496c2e7125a512a068ca0f01a11d6e3ad81189227130416b80cd80aa033247cc9130c620dae72a8f9d06d642ca3cdc21b16a50a5e3cd82968fef1dfc69942f581e62c9a068c8f905ea1b6400b866901a21fdc10d8b53004e1f7a068c0d11625288e3b282e905d6264e34b8c249117264c4458db091f3034432e448f8db612d49c385ab07923c6c23596ad15190cee19d8b8b06e2310a19dc37706de2f0a0cfc19f19a10bd606882f50cba23e458942f58faa19a436d84b514a65924398865d091e0cea074c2f501d125961bb8c4891f31b643ea80170cd2543c10d8b53004e0bac18480d901ba23e43989649092a123c2c648f98faa12bc92f858d11f21a7248fc345193d1f861ae81d50deb51f4184433b8cda0f2c0408462858b0434162830905530efc3aa42a3abe2523a068c33b0546322c37a812501a21f82151c2a90b1e0a8c3bb86d927da25923e9c6d921a111462288ccd0b2e32fa151c9650fa60cec0928c9905451f4e092833b12ca089c48f87d3024a288a4d9c9b31a32165c6924a1f9a7a164469449b38b26164468b49658dea536c15449458cca26144d946f5802e0cec3ea86690db6251452992430dea14c41c781dd1a090aa619d82a90b5225943bb86d927d925964b282a9024a287c64cd267193a11fa50fc2a906760494151496586760aa409282271936247e4b284bd002e19a423f8c9907ce287c11a926f123d326e092833b0fa6288e00b86691446294c37a8c99a8560a8c16b87a099071d9c1758eea986735042a18d2e95371d54183491182920c2a3fcc1dd03b214aa154c1251222005c19d803f0ff225b454d82a9030d247e48f841a936716143af89b29843320c658836f1841244619d89111b651fe604e809f070e1fe2488c91117d304943f049378eaa052418442a98db60cec3ea893706761f544a286e718a200fc19f8d8d024a366c6de8c9b1b3e30cc1b7946f05512ebe5d785950b3634625eccc9917d2165c5ec4c998b32166c6d141a9835234942ca8bb0982f0cfc64c433b982e38e41e0833b282a049410d8017101630d619f8349164d2c66aba8b189867351461986bf1869351636186cd1a89367e64d8d9b04d236f2678c3070612122c0884a7d99e229f264ec0170cd24ae49388a1f193a14c22e6c5cd09d1344e3ea8392982f0cfc60b4c9d87024fe264dc1250cf6344a60bc1250cf635225d9c37706e2305a5d7cbaf0b262eca5efc7ab1a9d0cee3348db31916314471c94150762087c0fb834f17be049464c8c9b193a0cec5cd4c9d8b360cec65e4c9b8b32165c19d8b989933326468b859b176132662cc8597175d2f7e0928c9b067e04946cf8345192e2e5464c86a1219614e464e434f8f220d3a49ecbdf127a378a6dec1250cf630ca6d9c33f024a19ec1544d9f86e60ddc5ca4d9b824a19ec6a24d338f021e0c6994b35831206d22f0c59b16690a3614685e09abb086c2674d3795425172068c5ad252e04240dd80d1036923ce3bc88f29a5b271418449f58dbe27d268dd643070d33f62cc8a5699d31d242704c9d95221c6426380f519312fe62cc859117f10c0e1ba830294770e0451d41a98b3206a2642c4d9031e23a2641c36d06e63102611c3810d392fc63bd80170cd204641f5875496c30f14b954b4994ce567257fd36102212b7603e846687f319d41fc4ac39f0a341a500cf790d8e3ef24ebca011736165466643f993ae0fe2544c6750bb9296e3b2885e8bbb177473286c11b8d0e6e1cd88ee93af1af43648c82931b2d842c88b4891632dcc3618afe8bc3308c1b78377196600fc5d145dd8d7a1b1c6e2448594b636cc2cb8de4851b0dcc1b68375188600fc5c5417782ee37a42c98d9e82ef164445841738f5639ca0abc6d3150504960928add02e62fc2092c157002e15ac2f08177024a4ee410d801716a6009c54441738cfa2b749af81250f2605dc172815715ba005c33493b9043605cc3e187c90da6501c40583a72b9a275c37e84850bb905ce0bb81250cd217bc9dc821b0f26055c310856b16a62b0c07e817282ef2b7433e86750c4a2b741468157002e05dc2b585e082ef0494334817712a517863e487c3137515f61c785db0bd617820bbc1570ad6005c092953d07821c2c2f7879315ba1ddc334857d02ee22422bec0172a7a0f0438585ef0f261ddc334821f00e2025c4c6959d2a5a0fbc328857d0bbd304ea128c850806254c3e487c3284a576c2f08c130bb932164a987c90f865094aed85e10bb60fbc4eb498d846626325f8c67d0cea2fc2615c1691599) (q (ReplayFast.packedGroup 6 0x198e9f7858687430f8c1d08a670cc515162a28b7c98fb1f140db4c538f5a360a627cc530d921b1c3628c4e98a7314c63e86cf1b7d314e36586cd18a5376636486cd1cbd2b6e1bb836f15b528e6183830d277228e42a7938c9b8f4dc43134aff8daa366a494ca9b042e24da395d38912510486090872b17911956172877b15fe345c32a4bd59b8e095c125914286832f541a089668937126c125836a9b8f3c7411f8f30900b027c16c40d381a6201267dc377153301bcab849298bee24a2536c6d10e7524a667d8929005511ce23e84731e9d12ce5368a99207d098613084b29b7b13cc3e4862683cb4ee40f2465f8bde197a473cb7511ce373a6dac081072534b63aa8d2c9b6700545444db18b5611a26d5cf670496466a6cfd5bd0d69367611f8f349b37002c3594d998d6a1bfc00585fd24c91ad635986b500d2096a6cbc7d10725091eb44954a82a3054489f8f1f048e455a0a8d16b02a245126cac76119e11bb628386ec9abb5d2485c482f816220ba6abc45924bd2dce5b9824504963d025b9cf3304ba45aa0b0c16106320c548424161a0ea45d20a7c14f02c11fde3fb896695fb2dcc3648afc9a9710a41c74d45804e044269fd38d061917ae2f585da95e30dc45784d3d8ef6514c17387b29a6722a437c922c9a63131c1bb89468d371a6c698824d1a651a6e131824b023e467c34d91889a77092c8cf4d3584ba095c125913c9a673bd47974d319eb63cf434d8f688b9b1d8c3af85cc802b005491691d50e12487a695c09f2a6534a63b283ae9a4f1d942fc85fb1a5934961348c649a33086c30b87b29a2f494c18446558caa0cc2666c5990f5a0dc44a34caf87260e3c4bd83869217168c485437d86fa259a225c7810a7a259a221c44308963fd2618cd2f0b322eea617cc2f0b2230c25edcbdb0b2e16446da464191ea23dc45c86409947019c03182b28deb4f2437a43c5843a0f12636cc670a7231b239ccdf70a72387a1e2c6df060e1d9417582e90c4e0f1401544b3ac361ce218dcd970a7a3652180c6df0ad631441e5830109660c6cb5692f9083131362cb8c4c993f164c6ab4c9d9946332c29e8ccc993732ac2c88cae99270874aa395a5060e0f043aa4c83ad5a1062167cba109e20b3a62ec69704493116347866c8b6708741e685b29883366424e8de297eb0f1c3aa4103820620da5f1c6eb0fe205325edcd9d0b26379a51cc76119060f843aa4445935a11140b145b3aab616ca1cac54307291f6e3c08a388ddb02dc3ed42cf97421bb2036c06d059d2f1e342942c97871a3c5e1434f8d0a0d3a4d7d509135d025e2fd809682971b140a5408b8d22022a5e2c5a11e992e862f98b6091271db4449435b86b63a6253ec31f1eb121ce3d5950086b30d6411146418ede190239ec5a110e50df639e837c8a0b164428245d58ef61752409d45310251c5653e871491ab1de446a420380ce080a5c7c4cb1ead0d9e942836697130b94ae14b818da654b2513c597144d1d3e347874e8b67551c2d94835a50a20d23efc7df1535245e48b85430a7a2f6a59bd6a52c9a04f2595c37117012b9e59b859b15cd234e550843f015251f44694a2f87420f42068c0d1145d15363bd84c90a9a04144374b239a7e16446954b13a6162bee268886e9477392c2c88e048e0f37dc2c88e3c8cef349c2c88d3a8b1731bc2c88c5c87f3259c3a28783060e0c2410580eb2d26251c69342c580da0b12068c3bf138a133c76f40b597ea02d4068858b1625039e66a836d1acd03463348bf5016a5bd464d40b599362fd405a80d1024a039c5f18377193a0fe433e8a8881cf2fd405a80d1024a005c33485ef18a2046433e87070cee0fe418380e706811c1e33e8b2281cf0c2410d9273147603f45a986970056039c3e183e3075e10dc607881300aa106a00ac0150e0d02563e4876926c202524c1c1090b5a06d21dbc4cf076d220e4418bc106ee3102441c36f06e22e2233acafb06de2caa1a0c341178e0dbc5c7434186e20ddc62240b58cfa02d211ac3411305061e2fc83e3077a135cb6d4173813a061a05ac12501a20cfc64f812501a20cfc5918c930cea02d40b982348ceb0464a4643f98cd2041ca46809b05d20bac5a987c30f920e4c94681ba82e72c8c05f8c9a816b326c05a8b2302e6042c2a64173964615ac06887990fae50ac5d98879072605cc5e28e530596034409286690eda026c1fc8675193a2e8416c8883013a082c0f240b599362c8c68b856b016a346268bc12501a22c8c33487d71a2d34662b580d10f3221e45e28e529a2f15aca1583930852026c95a42cf821a0b3c6ae96dc89d307741c343a7854a52a2073c0e709e200a41d384e88ceb19d46e34b2381a20494544c33f06922c8a1fcc0d10cd2345c54483f9043a19b268bcc512dea0a425f8c55f28e251e42658f471a6e0efc21f4bc5824a034464d82350cef15ac00b8669285619dc0bc8429025e12b45e2467788fe005c334811906120c1c001867700aa0f8c29682d88cef1994b71819d0bbd10a65d381d902f108d633e823482331dec00b8669023108d65fa8c9b0cd20494214834f17e208d410d8306885304940688c9b17ea314433496f5052219dc3b6817311de345c7b686690ef6049400b81190851345e19f8d3497eb19f4068833f17e9046608c83e30ea9327633e8c9c97e715aca2d4bb38fae) (ReplayFast.packedGroup 6 0x506a357c413147519760dc92588a930de49bc45478f323a0c98a44f999d222d2192c5430a8d06e6649926703710bae342942485531a1466d87d883730aa466193b9037227ec17587650be617d448842eb9df60aa69dc89fb03720f043ef41b9a772499c0dc427d8fae28b20dcc9fb0f32030436f83cb2b4503060608afd03720cfc2f5867b186a34846978325072a35020dcc0bf1471046e08d8965179504f633495db0169046e1b783711725030606090c702420c1c17582e90eca30546ea8c951c4a01bc08d8e6312761dbc09e8e0b03720ed4186832501d602243fe8b4f1f8e1fc444f8ca126ca39da09ec0bf027a02244a1411b8182375464a86cf1c4a38cc090811b1c1606e4863830d064a03ac5588e508373355419e8b7c8237030418382e90ece379c5fa827d0b3e13e4044810b2d4a046a060c30705d206e457e82a9061a03ac6f5854101810c96a15865d09d208f2060c0c1064a25243d68d6b0a920f8c3ad86890cba2a34691465d8fae32ba2f5c33f1a9115266b5876d11e2242469188bd113e1ce463686af2bce0d1c71345418b1e4fc45f987d708fe50ac2b585ea864b046432e42a983720c1c3b382a883732bf4192888d03722c5c06087ad0a82305c3b688b511ea0cfc58d948a8a831b2c3668ed6864b2bf4446876d060e0ba43b380d1064a1fdc0dc8b1f175e03041868515116a1efc4e288f510820f8c08c879d0eb6112c2a08af70a921a245aa833f059a2c6414c47f7860e2bf4192876705d203440dc8b1f0a2a2ebc0608be90eda23bc3fb88bb15ee52845254325864a363257ecafd060d3bee31387c3195d2bf63b282eb05d21a5c31387c3144632ba08dcc151baa325408d955f00de3e3a357cdff0d5e37da4a4c33f1a29030619f80c0928730546ea8c95023624ec0378f8c9277398c1078c948d5f579c633414982020b943bd82170292214c3579332916322c435e8afc926b250c49d8935072a252263ac09d288d318e63a859118c53a1626c85d4946f3784742894712ce1e0451b446b8e0a11aa395c6d70e55190e321894a99871a3c6614ef98e7e237a20fc705083d3bde2e494689deb1dec9ba4eef8cf2304276fc4b5083139ce73986731ba601bc6484e739b9201bc6434deb81fa00aa6b8cd7d1ad214dc6b84295ac2637ac71d8e491c2639cc14a4e719c8619cc7264c4b8b2616446254e678cf239c2703cdf50cf2381a72dce671cb51cfe46788b50ee21cfc7018d250d3d351e083830d07260e9caca4b2b8f0e08bc33796612bcd0306060836f1655347676f8d46986f30dc3678d1c96f30cf45bc4d8f9b1e19e46c04d238eda23bc4b3889b0e8a1e043c184e31a450efea849471077e51725d7c33f175d26b610784ba894b26b42528862944f131c29b8a269dd708e4af196f6962f0cfc1a48b16845b078c1164db99c5200a41748aa09b5b36b46dc435f84161f741af830c9dbf1b2c3628d1c85530aa4b474aa1860e085c69648d5a7a24322192c2e90ec223542cf8aa1064938ae29a93349bcf5c7c5fa81ca922b24546f34c699c56392429b8e0295770cfc55d4af98436264a57bc235041e15062a085490a7a2bda2a0caf90a8231a24c9c837132536b629b8dac97db2fdc5f3853717d9367e2458d9e9db316841024e678cde399a62ac6691bbe02d2501ca0318aa1b1c648422d845a174276bc34915e539ce6f583b51b711c4647887190fc6381c7398710952b2a5435f8fe49da7410c4cb4ecf8b5e136421888e926624ebc0d8960d2a453a165388a551bc20292712cdd50b363052710c76f262d385e6b6802a9bf338946fe85371c8536866328da100de2f9a6e2c3712361280e36786c91ba507d63ce88f5113222e464794a11c4237140fa8df886cb280c1b24d7b8de61aca6b6c4d91d0935ae28a8ece9ab712d48094aa1954227123a4c7ad0e92356c1ea8d6a99071e043bf8e1682c7058c958932097f31254434446197f23dfa062c0c508c12b4664184608a732b4429c85431ad92a7e207840924f10436265859f021a2a7a6bac5911ae9359e6bd85911acd357e2cb8d5e96eb09a45ba46f18de217dca104ecf9b861b3c6404eab8db612d4753c3c92d0d3a8e9e9843510d10f561da904d07a93a5659e8b4d072a2d92490c59712413a2e28680aa864b0aa419243bf877e27125cbcb9724f9046e7198b7d023635526eccdd919221b1463f4e37adbe50e454f4ba78aaa50f2352c5ff0d4928eea938ba69463583451846a584b61a9403386b48c77179431d949d0c1d0b764bb859105ba28ea692ce031a4a35a2694c7671a51376e71b8e5d1cbd1aae04f86fe8d4b1be435586a51bb525de70489771c09395672a89669d0b10f41d74e739bd6381c24e8da09ccb0e941ef88689cbb1b143658dd29cb35c7415747fd9ca238cc6ea87fd1c153956a778e549aaf1dbc3b88b42828f161c2c687c91aae051c2eb4e55814e37da71bc6c70d8a3702714c4cf01a137ce4b586f30d692ce659c86c70d962da225dc76f097537a6013859f087a3daa550c43d15412d3e7198e511c1614dc5a74de584f20d8a6f1cbc50b4211340154de1925e2954543853714e1377613b8d9a86771e744b388f511720cea5a7ce751baa382c5a78e629bb717f435a92650dfd36fe21993a68677220c4cd833a9b070f8420e45478a8e2d92533c6e91cad)))) (q (q (ReplayFast.packedGroup 6 0x562a1adc75d135220da194d639036509eea9b85da82ff1ddc264855302620f341128dbc82a31e043bf8a64827b1db409e88f50f3a1d04a05413d913213e2081c34519c5039e3ae8765245e0cb204ac93b02a205fc07385ef05d61a144be87932de61f24081803f04f60bbc04a806527cd02561e087770e16025434b41038f261a14a0a8c1281cf05fc0a880e7079a040c37084ef1292008403196448207039c1e6817f1d5229d45e18151127606e409e832906fe0e0c71f83f106b61e7408188f5100a132c2e0933108460d14467941c820705fc07383cd2a12040c6e343f18b5a1f5ca7e855f13dd0ca60738bc3065205fc1e694f70206339c313435b868a2c2a194c0e7079a05fca848a5702071d8c08196dc827f02ac25685b9299d039e32e817f07e2039c09f82a98712242a09fc93b01ce0dfc1f886e102fe26840a8873b055e0d6c74b903d11ba10342048a8d16e5039e49d817f13422dfc546893b07e21b840bf838b160e0e3c559813f16fe38fc09e879d11ea23ec44c87e3027a0544165893b02fe0aa44d094db1b1a38fc55981b90eee0ec41e0870b0bba259c07384e709c203ac262805326560a74094812d149620dc8a083290ed1039e4bb870f01cd17763dd8a010bba42a46248dd70d7a36a209fc6e1294a39e413794e703121e1409f894f11210fc6154893b02fe26840a881b9027a0fc43bb855b0f2a04c4b4d822500aa2426488874585b24dc21f8ce3f151a00fc6c6829129b62c5c4b342a982fe1ddc36c87d5293105fe0a8893b03721e643a283f106fe36340bf85ef282a0bac342897d07620f34b7986bb27e228b4484853512ca0aa40a24965927605443a2817f05d60f349f8897d0d760ec41f8837f1b1a06e42f786852de628b44849415151a04c45e383e92dc657a20bfc1b924b258b432e893b07e205fc0dc8e0f1c7e0e24165874502a20dfc1c1813d12ca2a349f88d8d0f3a23ec3f18ac31392259a4b2c6d90d1e0d84b13823714721d8c3ae85f313524f4493285c1028d05fe0bf865c8e771b845a782ae82ff24ec3a2817f0372383c54642258ec6296a0bfc1b924b224ec1f8817f06fe1d140a881b9027a259437082af04fe17d439d822492cb4fc41bf8d8d052228b44b38e0f1c7d1cee49d83f10e8a4fc41bf8151037204f41d8873b0dc20abc4468af68e7736341488b8e82ff1b643ea868f1986589c39d8237080e05fa4a7cafd0c4d0fc60dc92592c5a0fc4673897c87e3197449d874507e22dfc5464909827a06e448443f183720fc492c49118c4e103431143f19276054452189110bde5054175897d12ca0fc4ab39087100a1bf2488ca4312761d149f8891112761d140a881b9027a0e2c165894f16122d144b2494f8716156ca5294e714a2515c09f8965100a0b641c785c1129e1f142c24a4392761d149f88151037204f452185ef05d61a144be87932de60ec476586bb161a2e3e516890894871d1449d891127e205440dc813d0eda0e2c1658b931b1a2dfc71f879d11ea23ec3f18ac3116a27264ea853314863f144e4870e961336343b68291145a2e3c4b388df16112e4e51294a529ce294409f832b02522e4c1378c5c97272014ac8811502f52e3e1488a2d11692dfea6292af046d1d160a8893b0fae50ac1bf8bf10372496449d87450372383c1a28b1c96ab53dc4e04b3f967e189a3a2c745079a157ca384a57aace189a4b2c22508125bca3a2c7450dc225f423f82d30596054449d81b9027a50ac1bf89651c7e383c92c496597b23634561879d12ce23ec4ea8a430fc61c3c374933706e2361a3a2c1b90e8a15ac92c491186c2589c59f474582a224ec0dc813d28560dfc5168d8d12220a445ec89670e8a1df43bf89651bfe340452b8c08969f08942fa827e85532f1c15494af2595234e69b945d28e20e7c4694b358b5a5a040848b8f03692c6e084970b0ff52c6674789851a6d2b0e1a28ac2962f00fc1514b098efe37bc7228fc51cd92c1e313862915fb5aac09f49098eda24244b3889f0e8a13844a8c34519b10bbe177895095ef51dc13f4ab1868a2ed253dc37f04fd28e653d8622945b32c45bf415183960f340a841db83b656ea1b3c34508a1054649d8a3902a2072c2f8971f0eee0f043f38a8c82a305441b386d30396576c347897d145a1b4c2f8971f1216366c138829d0d2e062c63e415186ce072caed840d0da625f420482af29ce0542516c1cb2e3e24ec1e0870b0eee17c41b386d31cb209c41608a3927e2576c1d881b9027a1ecc3be879d11ea22641a28349111a2c1c8548b0886cf0d9caed868f0da617c416c80c31276072c51683c112fa28e41d8971f037204f43bb87e72b2a38fc075879d11ea22641a2845109ce3362524c6d31bb90d9e0e583c12bb61034369897d08121a3c2f8893b06ce2922525c5a30d2e13640c5866286cf0dfca52827506cd29260a8923d1b3528e60e583cd0da61ddc9538a2d8396576c0dc888d24b113be37085ad0eee13ba3fec7fd186d25963428c128f0b0f0440144efa77e2acc4a483c709de09bc157938f106913be2d68785005613bc59a49498b5a08940818e8092870f34175493b867e06e41a28ca69223505436c87d5097a1a3c50987310e0212f42498495047a2922446c40d081205ec62181148ffb1b243638c2c8fef32b45ce47d99736196465547398b3e) (q (ReplayFast.packedGroup 6 0x211445c876f0c2228fc17d84df11d5271e7118c0519a237ea4b8c1250f3a23d445c94a129da323c5d183711a0e5c3465946b18a7a35ca2f5c5a926b106262d7818885572fe4358419185561d8c0c84189831217aa461cc35138e0b6c0d48603294e230c4b849c785b6180c0d4896b186926b636a85af2c824ccc2198928904b1f5c3bd882504f924565c5891491870b6c0d481072536351c02987c5054a0e2c4618386857b168c96d82bc92e3041c9e14325864a500225bc4b7150925ae08394a729464f0a3ecc8ef1d4a12ea27cc4f90b760dcc3ec4189831203ec0da49658daa10bc2448b3092931b54751493b87c63992486c69507ce1062448c5af085a119a427d643011a3a1c0a648038812103c375467b9d3e3a222ffc0ab0e0a4fd22f5d4b9296e09d4015407b80f61bda297c345193901ee21a86d500f612dc76d43858eca58542ff85fd10050aae21a8e0c832316bc21a8509055606340c883848a0b00a411143f9893a24321eec7ad06da22d20c9c19310050e564488dd086fb0e546e541a98cf606a2139d23b2ae506a62f58c35176606a419f884e83530cfc16d8273289603ac1738c35017e17ac5d98603035234bc053837d1aa61b141fc852f0bf60ef40f8437d85b63b642f54273867e0b6c61a80bf0bd62ecc5dd8d15035234bc1b887ad04e6283c6a986c52d260f741be427385b630d405f8d2f0bd62ecc6a08c3b04e61b34282484f9a8230cc29e93871a711e0e36689ac8e871f5c23c8bb319e11d067ea86371fe109c63b786cd042a48e20c9c2751069001e2fb86d50b42064c21a8bc5000e0734138802b12921bdc3828adc8d970c1c18682e91bd509ce3a187410f0630ec6a08bbb0a5e1b342ca89ac83271684226819283e3514c37181f128a612a425b87a1138e02aa0f8d025109d064e21a81f104e61d8c0c945eb92ca19ec16d85eb0d960cfc49d8d40872b39141ca8dfe92cb0cfc690494fabea277a365c33f0fae281c4e08c348afb16742be45eb817e30d2297cbbb06ee30ea272c3b509c90b8e3bc84cb16ae26ba068c5f71085030604a80d12772030452e40d1818202542f540c181824ee406883451991034629780c1024a4ee417187bb01a20d141a48cbf129e1b2c1bf82ed2e1a341c6858b15286a338c3c0853d0d7e1e7412888fb0fc63f12365c0c105c64ee41a290cd01824ee41a28baa8a5f03049dc82e3141e32fa171c0c127720d1466480d101824ee4558852f068a0b8c365812512ca112c92c896b1f12338a4b5c12508960e547078cca92cb0344060894fa77257ca365c7930f5a1eac68385f7024a16ec65d82ed14dd14be06093b9012a23fc1a28a0f0d95030604a82db0182283c4b882db0a5e0cfc61a8d21017e24ee1ca8d2e8a5f034419f8d4085c7034404a82e30a5e4ee4507890b91fe2ac4af99259068a242c3d690cb2e1a32ea485c125089616ec2da8ce29177179445d88c720a2528247fc3450ac114be0688baf05c602543cc82db061a3bac5078e530d2a23fc2978ebb047e3b12297d2672a360c1c17487610ece4c044b38535186a02fc2978dea91ff1b144e4452f95760f8429795c50a1d0b8e06888ff05c6253c9dc8ab1068a4ee404a8c4f0f321a547298cef12161edc75d490b8e7214f42a1876d11de22ec49d8cd90b6b2eb4a8485b48e731edcb4842e391fe03444a793b9068a2ac4092876d0d960b8c677853d0e7223bc45d893b12160dfc4ee490b824a1ce4171853d024a0b8c29a86cb0eda23bc45d890b127624464888b1892773074af38cde92231de43ca81310b7208944b5490b833e579c48542e38d964fdc17189670e731ce42dd48ff93da03042a347398ef2432c36887388fb35a4410a84f88b7733bc66c839519911586488896481a328043eb80d111fe15842d295090b7627ba3a8cab91a162eac65d8fc911e9034651c8a0101a24ee404a83450ea10b8e17196908ea333e4320ce0f0fae1d5c09289110c821fdc3c08b1d197a1db43ce88f50fb21d4449d46419c1e1f5c3ab8125163a190251cca010e93167457746418eda2ae43208d0a8e8f259cb48874705fe1d22516cad70b362bca500c0d113db4ee492c46cb8d9a1b2c60c477f8efe443a068c7d705b6499ca8d80d1138315ac4e049c9867e3472068c3070ece499ca8d82e901a234fa320c8f5197a1b1432087d9076a24ea4b2ccf50d8e33022f0c5e115c9253e16d80c18f3227ec93380c085b70d1416d492d868a27b225fc12f097d20262f28b2a8c7b19bc31e46f1899637a22fdd45312590c760ec831c814f1ec405342ef8bf60bba36ec6890de106662fe8dbe812713340cc408b8116024a099c2f1026516d62da8e8e8a771a145a443338a760cca208c76f08211afe35f880885a70b4c36e4949814232121a5d45318450c7651e96a28607166418142bd87e20af20c9c19306960c722e2c5b10b89197632e8cc492772e6432c8ca892231b2c7bd490b983e30641ca8c1a91830b344ef48919c960e54702485fa9fa16a44ce8e8a8f0b0dfc5df477f86ea0db45e0473b8d2a106a39ad4e70d2a460232ecceb072a335208cc119060d17762b28b1a8b731de4264879502623a3c42f85ad87c21c2a27ccc7918ae0e5463344ef859a3f12270c7d528e512fe2df95e8819b12fc06643f180ca01a42c440879182574c043873514da) (ReplayFast.packedGroup 6 0x2a4c09287ae80f7001c50792a301fa042c95293b9042e082c03d8093053652940a48de3029b4a9409286030a8253a40cc83948293096c6cc83210d6d024eb40800725464ee410b807b254a0e4c3e284d90cc61bd41bf838a80f703f4172877b2d2a18d44374007800e496201bc06700c60ac2003c007006e01ec4d080c080f72ecc0034037800e1f5c23f82d1141e180c49582a70c9a2ecc01b85a90f961d6442f4037868a1902003c09313e601ec0038093029214bc0fa82d10c1600f40cb879302860a0409281ff0dc616bc1cb807f294600dc0b58273029a0cbc1f183bd1a520bb4acc8e9884e70e0c329870514a500de89b915b1d92400c9c780372c62477a0ffc14909bd07d6049800700f605241cc84de8293182c3fd8149053a0bbc1db41498aca24d203dc6030126001c495803d141e07d40a48223012e08cc4278a5100f5052630181490f7507d63018093000e052411181f92aae1eea0a4c77902123ec42658b56800f024c4f98093141e052400383f70181001e0a48093141e001c3a3414d8f261c2c196832f046625d20a4c2e30127024c01e8603029a1e54098855b0292383cb4d8b7f070607d41c4860b2b222c8428e855b02621e541f28b21220a1d643b38487145e105a0fac1310ab65a6c5bf838300aa1e54156839301561f0c1578b2129ce2b320a4c92b029105360498a0f024a180c29781f503fe38fc3ce88f5117209cc17d86250bca0bf437185af072e01fc65194e714a220a4382846b029a0ec421786bf0c190bf61a2865c85f709cc16581251c7e024c297879d11f61f8c362871309321d1c3718397029a328ca738a51085a20a2139c0930a5e283c092860307160e641bf836711fe0bf42dd41ff8126283c0ff82cb04e60a261a28d0a84e7049471f852f0f3a23ec3f18a0f1d422b7c37486112e1a19ea0ffc1f501821b8c50787990c061cd415741f5812614bc50781250c06082caf28505125638fc64781ff03ea0a9c471829b14a220a493281fd1b3618420fac6031c7e283c105812507261f0c11181fd03f2366caab86bf03e907fe0928e3f012614bc3ce88f51172283c10581ff0c4a528471f8e0905f6342a0ffc12504e62192049c5b5007a14cc0ff809314160302049c2d10aca1de437190090b564ab41e48093266a4e3c02b828883ff1594156893501821b8c2d583c909ea024c157933503fe13ea299c03d141e180c1058505125638fc49788ff0d620a6c15294a50ff62ac44858533068a25c429e87f68d6300f43018505125624bc5078565126a2ac447f8e3f04161ac41a28970926b0e2c1bf8b34925f15942d583c909ea4cd40fb84fa8d63180c01e86b114be4ea2358cab10c06082c09295c7044607e4a5292e90d6121965f096931cf6340227dc865185613ea2bec9a9005500f62be93b9104a00f2486c34912c11d463c992a305ca1dec3a84701941e1a522bec57d24b1191659080aa8afb00f42be86138ef64ee423f82a704f9177e30986950f2650ac1c1856b0fae26e423f92a301fa042c9dc82e50ef624c443a8829095a0f8c2ef8a2f092a243400186668afb00f430187d708fe2ecc4d0856b018224ac2be44698f2a0b941838d1711c60cc20a4c5050e16587a01eca0f024a180c01e814908d24ee410b83bf0c8a007c0348f0f0e024ccc202814c8e030d2449a46458c061e6434a803d029211a495193b9042e0efc172877b0e0219142d787ef82022c4a322d3b9042e4a8c31a82e50ef61cac1f487931e1e351468b8cb5073a0cd4b7186452df11c069dc8217125e0efe2a783be829305249dc8468829300f430187990d2a1e4c234821725461c043f78101125e16bc5f181490dc61014b20492f824a22461a48e948fdf0b943bd87930ea3345c787833501ba19143b4470188d24a8c1728799007a180c34a8793020a57543228a6e88d3496401ec6030f321a544f9803d2772180c3cc803d08d23f74371869507ee01fc1cc8803154e328c0bc812d0e0a224441443f78dc61e4c3808a2505da0fdca52837f04de0cbc3828129204a00aa380c1250cf723ac29783450ea1182e032806700c653fc1594469807a030495284690e8d14e67e589071e3d137e3dd80c088d31594380403d8c061e6434a860b007a4a9410b92a301fa11a4a298de288d34a8c0c3852c833314e448b87ef122903fe2198199053e0a6c39493ce807b182c37181430c061e6434a879305025794282892b01fe14bc00381970b5e01fc4018aa7036e19ec44b8583029a101423440078c0624acaf2820b0f26049408a800705da00f44d1400791d614bc30180070d7e137a475c34513ad1afe1a2903881ff24ac28286950aca40241e492ad01fe1d9c0fc8233295a294419a915901561c14486460b8d7e1eec3054845a49e0e2a3ddd2a50e8d182e35f820b0c061e6434a812527e21d1c305945315563b9c3d7c92f0729182e35f8747254603f43cc821705ca1dec30186950f2621d43d94395ad22182c1ca4747824a0d142dd47018ff633cc20694e313051afe301879905c61a52358c611103a1ac42994611868a341a305cc8f0f0235ca26fd6910a66275435f8cad17dd02a60548700878716ac0cc83c308660a7c234437d8862510217ece3f0f3a23d445c874705fa52841be42fb91321b143dc87af0f76271c2f282fb0c160bfc27342fb9132))) (q (ReplayFast.packedGroup 6 0x13bc4ef8bf683ff3aec1cb81ff07b303ac1d883d8863710bc64a8bd30c06376411386951d76159418d860b9fba2faa18dc4bb29da0c6c2f288df0b56390c73584ef1b9117b601185428bbb1e4caf7923d134916ee5ba8b2c8b6b09a416f83730ede539498f82708a87001c686453d800e008c28d43dd87ba57aa28dcd0d06862df223dc2ed08f652941bf879329ce0d92011c78f139e008a17fc2e50a364a8c17882172771069e17f92a28047069c011858f0a1a0f5ca6d41a7acae008c0d392a32772085c17fc2e50f1e1f44abf952f0d160bc20d3c50d00460bfc677878f15c20bfc95085350fa254bc0e88bb72afe33646808ce31a1632ec2638a4f0d8a332440181a7199a2eaa17fd2a10a6a55fc33487d12a5e07445db878f15c20d0c5a68b5916f62cbc5b884c70d8a1eb41b685e505fd01f603e80aa8a6733ac2c88cd48a3b06ac2538c4e86cf0d9c62d8599170d146e17284f909620c2c245851591c6575227cc2e527724a8c080935b2ba912c634c82f1846e32dcaea4023a54215bc011404983560eec62740238fa21e3c301802305ca4ee4245935b2a5e5752011d57f0d26008c950850d0ab21f441c982d9018655fc556878f0eea13ac345822509f21e3c3ba8025046e362a011d57f0d26365cabf92a1082a0bc430182270fa21e3c3ba880512f6143408b80230d1654bc20783fd00921704792900b203a40cc77290310dda40ba011c1170c06008c96384b1041e095c0f18af51dc514362b192a089f740b412e8ee485e355fc34982f0826f0e0c09b832a89bf094412b8ee88973010c7904229897208a2178cbb7254255fc17887d1155a1e3c3ba952f0ac6365c40286ff09be0b6406184eb2cc6362c27cc1132b2913d6881824b1e0d13ae025959489bf3adcb8d82370f92009453b42299a6a08a478a44b984a208fc12b8f288963083c25842f1976e0bc2258c21115d90bc6950957f0ac6045c20484150fa254bc0e88d9712f60bc40ca813b02ba0b640618f250c06089c0008b030d52083c772901d00265b2480542f1a542180cabf8563022e10543e8952f03a21e3c3ba802505e208dc16c895d2cc6030c9e88f250937089c24d92c709d5126663d842e890f001c6c4446b99ae21846b4446785e258fa024c049250204ea0e8c2ed06fe074473c42b585620ad40fc8a7a831739442c88e0a80131b54233818b001111a636a893b08660eba233c6d51292062eb53818b0d49076e5a3859116bd075eb0381db03ad11768808cb906ea2f22217c42f184e0dbc65c442f86e60db4623441f81ea21821fbc4c70972029217fc4bb05fe251a1f8cced19c2335a1e1ce330a6e382a1dbcdd5076a382a197cc4b189a316a0ebc59f05f503162d580c51b610026a148509039a5a9c22781d700110bee265866282131b54a1484350555001e00381090c06008411093b912590426003860305f60cbc084827ba77208840fe935b2b7a122c51487d72e2e0b943bd81250f321674ab7895d0ebe1e4c13d855f19e211fca15850d133a14c437f831d07da1a54256814f08360f4422e804d07331a6c5bb427b8b3a1f5c13d832b070627ba1acc76f25d90cbe0038109065e1b34959432f85f64ee43018007044207f4514810906b20cba1cacadb15e22b5a1acc77b0fce114a197c2fb2772180c00395bd294a082c0848007024a0cbcb46834916ca2c0c5978b4d06de1644b48432f82360d245b28aeb0b2a5a4218dc21503fe32240c142fba4b204260a48109000e180c9dc95bd14520d6417d85151db2129c0d542fb82124a94003860327724d6cade94a506a6082c05f8125151a046c230969083272e7c18d4109800e180c0848193044e2ecc0604193800e0bec19781930729067e28d819e872b042419788eb07290e5e10a8182872b001c0928cbf0e710cbe30180070212089c19743678b2220b2197cfdd018104264d081088643032c05584b105b10426003810905f71b3441142318262146c2f682331599060e3b787d88213060c29a80070212064e1a28cef0a8633620c2c35709a21912084c10904622c6a0c1c2fb000e049417e84f90e7216bc151837f294a39e43ab803f030a060c1c2838b03261f540c48ee10866023423342fd868a07d217dc00705df4cec2ee42ad99de338c65d87ad08950a7663c859118cd09ce19a80d72ba907fe366881e83eb1984677403d8daa10d493c84a910d21d8cb53942903ae5832003c03d0c26001a0a6d3b90fae238c50782e50ef61b5c9548d172cc637c46cd41498fae270203dd3b9042e38a201ec07b121a001c9dc821703ea00f449b85af00fe0ef421893ce807b001c03d81f5029207fc9dc821725463c3c4918d451cf200f4234839d04fe0fa41c194ad196a16f4055403d80f6052400382e51a2e00f40fa81ff2772082c9518799024a15c40a68793066a195419780030706107a0ffd3b9042e5c340ff893704b70ef44d641ff8e7a4a8a0fac07b024a052444841998f260e820a4c00700f64ee410b820b25460b943bd81252d1a34b41df865b0292053671f8453191e50220a4d70d0de1024e10b83c31a5901ee00393b904164a8c952810b141e052403d86e30dae0a84a528093029901ee00393b90292283c95180fd02164a94105807b00ce01a405080a328a64e2c35a85c1012616841f8414993e65a52049d3f10c06) (q (ReplayFast.packedGroup 6 0x85c1df847b04e2024c1358de317d5024e30186bb1cba024c54a42718046001c138829386e23052138c023000e364a135d3b9042e133c9518397020a082c17284bb0bc6060c2ea823683ff01fc951810500464ee410582e5000e180c110935b2b7a37640fe94a5218e04842f681838976179475a95d50f2639ba03fc023000e180c03f8065003e018c4f2892b0422060ca7e898b0026542408a4183804601fc00389e50686256c1359517137a1b344f280651cf2285c1b687ad0422005c05180a100c6060c0ff426b800e008c03f89e50686256c0328e79142e0db43d68211158e09ac3628017014602840318065030753e43fd80eb0c96584c0c1426b804601fc0038a87158e1b144f280651cf2285c1b687ad0422005c4c585950c22060c1ec926283ff2a1ca8b89e500ca39e400b81ff08d501fe011800700fe3432093d3450c2901fe03f853d134214f403f87d7024e19345078023000e1d5c863876f0c0611745d98e5d164a1efc426821104d6363c777841f1c0d09ae5928e5d076e4982093c07f0a7a268429e807f0046001c13581270cd20612093cbd309321f5c3ab90c70c06049c5778bb3030a163c8088689030612ec2f282c684d701fc3eb853d0ad609665aa847e847b25ecb4041858fae15ac25e8aef047a20342e9838f05ae18aa03fc0230a86096422f8259004601fc29e860304d61e5409882710faa0e4c16b818484d714f412c80070046196c03f860304d6283c6c78a0b1c0e0db410886791c9a38bc8628591098e24846e994a301d6228430280a484d7001c011853d00fe096432d86690cf209ac3ea8487192a364c103818b0bba16d473a42758da21bcc398426b800e008c73b425980fe14f401180070ede180c12c881b294a09ac3c283972e1a09bc7778a95135e0dd40e48e070f7e23bc07a82110cf2213444d90c5147d09ae12c853d00fe008c003864504d627f43c9820684d70dfc40d93b5000e008c5e994a504ce1dbc3018e531bb20bb40e486410f7e19e412f88410526324212cc07f0a7a008c301825904e2283c00380230a7a01fc12c860304e21174863876f05c6276c21681c90f7e2104426885b0cde27cc72d8275190e09ac6c2442d8046180c13886690aa63e24247891085c719a42ee85b91c1d09c64f98e5284b3001c011845d00fe14f412c8271141e0c0c3018a951dde394c863876f0b2a1efc477884d11360b8c7038211085909c612c800700461174863807f0a7a09c430189db17a61dbc0e487bf11de2104426885b113612ac5c88bc9157a3032255c42d1ad231941358e02885b03d451f88611ae109c67ee856511a5096603f853d0046001c1388a0f04b20c0e33c8e4c84b3008c03f8603000e14f41388a0f1b1e0b7c777845d218e1dbc2ca842d1c0e03d418187bf109a096443043038d8a181c71790c5060510b63018a0f05c6394a138c45d0cd209c433c866f1c9a177472142718cd209c42ee820684eb19bc603427197a6431c3b786031ca6363c6ec8eef0b2a1efc426886101ea0b8c70342078cde39ba03fc023000e343403f87d50a7a008c003860304e20e4c5568a0f0eae0b5c298822717a610bc243820704ea584c36d9243095610b4a4c88e91662548c75c8409081a538a103c6d10de610ec1034487941e0bba138c07f0a7a008c0038a0f04e109d640e8e7484e339443228bd30faa09d40e4846b103652941bf864104ce0e341658271192911ae0e4864517a6431c23584870c4b1b3464a4487903a060c25d85e5058e1b7460680f51c0511ae5e9846b0d9a2e446238c6b18ca0b7c312446b839219145e9818309761a2c2f282c70d121772163cdfd01ea301a13ac7d50eae07fe863864517a6180c113860b192a1b340ff84bb0d121794737407f800e008c68682c708be008c00384870a7a09d41638a0b0046001c330961300fe528c10880eb08d616446be911f115621242f388bd0d4a3922235cd6908d622ac42485e7117a380c352c61507623b1a330c53d04ea0b1c5058007004619841b68d928cc3001c011865b042249840c180eb29460eda163c023000e121c1638007004609d41cb853d0cc2206cb8682111d3a1a2e0e484bb103a1d346068c6919fa380a33dc0f5014919860118007058e09d41cb8c150c23008c00381c908ba08440c180f51c150b1e003802304ea0e5c29e84870c160b1a2f6ce510b2a3052243c6c51ced0e5e863970d287d0b1e011800704223a740c183d924c109d62f682750a7a008c1cb8487000e008c32d8bd30c0637640a1830f0c22062c163465d9c061644724465b88be431a163d4ed032e1dbc47884bb24c220f42f28e7711be20cc16688d10e260a647588a410fe60b1c13246118046001c64a439784ea14f400380230c8a07245e983971036529432082670c21191685f8cd28c232f4c3018dd90c223252320c74b1ca238cc7058c150c4b14dc18146118ede060c478894d107a23421cbc1c917a6180c6ec876f085e431c0c1881d11e212ec41e85e30c2225344688397181634921cbc1c911e21f8c41e88d1059a0e5c133870f0dce52dc7b9461198ca03d45c84275800e008c13a8d0c863720142e04275800e008c5e98603044e14f418d827513fa1e4c34a86f91152457a13ad4a504ea26ba176c2ed0f2617dc537431b8a7a0bbc00380230a7a0b8c18d4397859a) (ReplayFast.packedGroup 6 0x9cc73742c78be2366a15cc5a1086a3daa139c5e910e505fe40c817e83a30d0c663415d99ee0d0c5b5415b8dce057416e40f7886209ca076c3f7014a2a44a3480ed01ee12740ad415d8be214220a9c6910f4d053636494f522a104de105811c80132edc004957f0d22089a004c78f15c20022009c013047e0daa004d2a10ade0022011c0231c110026abf8691001101262d7936c801314340e887d1029a2ab495085352afe19a43c78775000e012409b8c2118a61564204840f082a365c16588050b820b6406184eb02a6002432584630b0648245ea85c909ea08fc12b8f088013002444582b90012222c45a905b115e39842e88c411666369c4fb8cc0829b55fc34892a12afe1f44003856f0ac610540e88d2b022e2b8ca9c83830156053406182c702ba2db2163c32327a2126a15ccef71cc1066670d8a671c31054e15c8b6c808712e40218d9c829b137c27d413799ca0d0c5ad402392ee368c2408dec80131dc43b98cce800f0024011800715a901fe49885f927720b943bd85df0ad6066203dd1590655002603d8149001101ee004807f05ca1dec09b814d00f64a8c2d487ee80f7053409b800900fe0b940a992a32772085c31a807b1a2e2e9a0a9c14d026e002403f82e50c0633c4172854c829b04dc3c9800900fe180c0a6861309f1053609b8793001201fc172860327724a8c3eb9717040e08cc9ad8e290ea2345c43e8383095a35143c984790caa0f4420d4137801201fc0a6879505ca4ee43eb88e30aaa04dc19888791a2e16944f7414d801201fc3bd8023000e180c9dc92a30fae5c5c471838f06fe0e0c18e84ad0582053423f8825254e55a4a698a292766054c163841b07a20b8c36d8e5285c7053c08f85bb16010b1e392869482a7013436893cd0e75053603f82e50fae0e3c18e97170046001c3018cf10e022f3c0a68e5316fa1be44548f6902a642ba160c7d7071e0e0c25685a52bfd09ce26b8ba50b4258342c242718bfa247212dc10511e503fe37c80fe840f1e4c13940ff91524762004c07f0c0600240c1860300fe4ee400481ff0faa008c00380ff071e19a45078383044207f4103962f07ce1a720ffca0f26b5060e50793b90ef6088451481fd0fcd04ee3ea86d107260b5c6bd40ff80121f5403f93b905ca180c07f92a502761e4c3448a0f012f2a74110935b1b6a025c19a8913141104ee0048a0f01fe00243ea807f2772238c52892a50046001c30182212b7a36d40fe891302761aec6bd89da827701fc07f92a5000e008c9dc92a3017e03ac0ff40ff801201fc9dc82e50046001c301813b0d12283c12d935b04e203fa09dc0090faa01fc9dc97172546008c3bd80070c06060c0cb968d02022ab42b8814505fe04ec3af8a630b463b64a4c86630362059c1c9872503de4f3431c4183a7720b943018183141e09c63ea8cf11b6a3aac8084183a772238c50780ff8faa4ee410582e50c060884ade848b19e236d40fe94a51d56431c0908beb0305024e3ea86d12dd1002603f92a32772008c0038603001202fc07e823101fe024c3348e531c0e21d413f8793254a02fc0e492a301d64ee4172877b0ede180c110935b2b7a08f404b89a32c5e1bd4863812107ce194447786fd098a226c4a3880f09ca36b207fd3b90c06376472e8a9512620ef407f42318462205a049c00700fe002495180fd00464ee4049827104ff085c74242718f264a9405f81c92772082c301935b2b7a08f44d186f5218e048440e92611cea203c1db4093804601fc00492a5000e02fc0e492a301d64ee410581ff072e024c13f8271294a0dfc422427f80fe0024952970d04e1024e3b7809283ff0724105876f0c0656f4a5290c70242024e25d88ef0e9a179444d8dfd1bf2138a004c07f25460b94011877b000e180c04981ff001219a472986812ade096e95186810f265a349dc82e50ef615c427c83a1125107fe3018dd91cba2a5412d892880130b0403f82e50ef6024c9518023000e5a3432d8603001207fc13f86812add09fe3ca807f25460404b4693b905ca008c3bd80070c061a5413f8217125218d415d86f91152214c3f291f326660eda13fc07f2772008c003860326b6268c17140098f2a4a8c080968d27720b943bd858f2c26117c268835727a62c4c0048ef524ba20a413f955683ff4a8c07593b9041612ec3a6854503fd0b0603f92a301260404b4680232772001c3018145058e0b04176821712523a14b4681450ae21a5417f875d1a660f6636b843d05560af2176c07f00464ee400386032b7a5294171cd9306de3252163d68d028a15c495193b92c260b1c10b89290dc63b3a163d3b909f20884ade8793094e1a5469942c1a546196cb4680eb2772082c25d874d03fd024e011807f2772082c95182e50ef6001c30180930cd23bbc7298793058207247878cf11a2e1a646a2892301ba0e5c19a887d01a239e4001838314f6399c54a8d8f0bce0dc471083b1058e0fa465a841b0b961c14984937105610b1e9dc82e51a2e0cd40018793254615c432a841c8583180c729826b8f260b946938a6e812701fc9518023000e180c04989231cf20b041358e5d0e7a2a52160c07f2546024c4918e7904e10a4e1498d9284d7180c1728cf1072e4a8c34c81c901d64ee4105877b0976178c3a682c1039205140ffc9471c15024e011807f25464ee4003810503fe))))) (q (q (q (ReplayFast.packedGroup 6 0x35c2177c2190c3a238c015945707be0bb621b83ae8483040c01e80e71592050c00486e1032e0ab41e083cb0d2e1c2c04a82411dc20b1c00588a91eca095c8ae42418502274c29c82090df222a48cc82411ec90abe3708409055a5aac152832b02d606ea146c15d0311057e11286e1055e072c53d415d84ea040e0038185000e4a842b7815c80eb1b8431085f3020500f60048a0f007a057c707803d00ea26c40c441358b5a228a094c7770ec617cc09a403d801201d4370803d025208644be412980ea00f42f7879300121b843bb8685111d00f60af800900ea1b843bb828d007a00a41e085f31f061884313838502520a6c0ca838a82530a340af803d1f06002403a86e1078217cc310838500521ddc0948195864e0c7c3d94129851a00f4014823714a2009ca52819528ae0dcc1c7403d82be0a3403a800905fa08dc1778a510642040c334803d14f6072c14d802b072604a43e28acd070a39fc33141038dc218843ae857c807b01d400486e1051a00f40af815305da0bf417782c706420dfc11b89cd05e600ac09496630c42040c0758385a74205c2081c52f1c7e1e7447d87e311ea2264011834702050bce6c6815308ba22a4b2388b511be0e1416582f2870b29443708aa90726027c22787c5087e0f6a190c00900ea0a3401e815f05fa0bbc11b8a510d2e04a4b318acd0642223499596f31cfe0a6c1c983738f8a198a190c6e102a60bb417e823713521df4094966307620dfc6cd8e591b1a082c99580eb1cfe0c84165839706e604941c2439785da273429783f11ae21174b23839a870b0bb41b9879d11ea2264273895086e736344e6845d1152591c388432182522b345548393089e1f142c342fda8ee223411242f38e1e39da177c23712ea0caa01ec07500121b841e5822505de0e0c01e85a114f652b42ff42ef801201d41e58225051a0ab4015812911c60caa176c8eb03910ab611286e1167d0a8ea3b802a851b01d40c482758d2255fa09ac7950e1604d40154255846e03020afc0752c5a057a03ed681071601f415a42258dc217d410c862682bf057c0c4d2590a35057e0458075800e06141458075000e057c0c2ca5d1cc5057e003901702bb33e41a18b6c80eb001c52e83350012001c95085350ac615bc49e8ae300ea11ec3bf8c5301da0574052856106862ce20aeccdd06862d42076c5a107ad03063ca846680130574076800913422ecc060822702be03364d08bb301121f5c066417f85e6259a0aed25901d904f651685e115ce09542228b2881db00243eb80ed08fe2ab419085eb027903b600487d701da057409e856b085a09620aec0ed027a05743ca817f1c1d057609e80ed001205740afc68f0309057600487d7027a057404480cd893e15ac5aa80cc82bb00240768301027b146c232800881db00243eb800701da27c496a8cf718fe057410689a117661d5c6008dc118a6230472f8689030903b60048227000e119467b8c7f02ba08344d08bb3180202246e0806f0e921a547298fcc80eb333c1a18b42801301d4004822524b2057c40c809480eb0024076813d00ea0bf400480ed027a01d42978125000e062455c88f5119e29741d0842d1c7e09d41fb90cb0d42341c3738967051a17a434f8267294a0a8a0c4c345001101d63ea84870aca01d411380c10db612d41e48eab0b564be45fd8edf08422b443248736827b0024af9813d05da03b4004962d05f904f6004813d068a30a43648288827b0024177852f05da03b4092813d068a2ae447d87e318520a2465f82a322a213bc01f837f0dce33241c28188827b14bc092828910460d141568ab919c63364a5288f5089604f4133883921960ec4468820b03950bbe176962d01d90bb60048225800e2972076d259001300240768795072e04c440c83730eee10b4112836080130024076833505da0e5c098855b1032383cb4d817500aa03ec41b890885db0024076833513861f2454185b90a35057e1e58c510dbe1ddc3ca8131044a206431340ed8012001c076841f05da04740cb82ef2c260e8471d859102bd0bb620f80ed0012001c0ae874f07420bb4b09441f81da00241cb83731ca210b41fb86e7074209d46e68075139a107c01f842f04e5107e68683a1085a09d46e68645083d10b6509896d282a38e4afc8697015608cc528441f80ea09d4a1f8e33182a382c29b867a87ef1b6434787d50e6228845288a6284eb284c34787d50cae238c5288a6304e90e863bb8c4510ee1d8c3ae8bfc80eb1b64347966b00ea58dc539437380120cd60038e6285db322c5e1966b2bf21d7428a411d8c160722076c0ed072e002400382ed1c7633b463b8e4d2c5a0b3410681c92c26117c62883cb007a35f4721811d1c910bb63da87bd0b2a16440af962d0392584c22f8c51079600f4176415f800e30041778df481db0024728800901da39dc3648c9481db00241cb80071cc603b43428c5102be273473b8d0d192a38cc7058dd506e608341668537098e0e844ef9239152230541d8845f1bbe557a0afcc510d0a17bc3c983cd14ea15944a18a8324ee14ec3e187c90ece0f9c5308c0f261e1084759833481db001c00483971cc658b44e68e771a1a2b4c64a8acf1c6639bc7058d89041a0b340af86730a6e131c07683a18cb619021cbc0090a350d5e5e88fdd12790bb60c582e39152212c139ce752abe) (q (ReplayFast.packedGroup 6 0x1d74b46877b254e37742b886f911525814aaf91b8808f1b7c0278ece807b4a949dc82e52546040428a878f06690076044812500f600240a9803d043604b400e86d914261f543478af911c603f406b838f0cbe03dcb8b838304ee35ec0a78b2f25662ddc134811e803b00240448e3f024a1db400e807b02a600f410d820b01d604b405e80c50f861b4c30d861f04f22f64a528d8d01ce033402340e79b1a38fc6a297171c56057a062c0bd0012022471f81250eda007403d8153007a086c10580eb025a031407e85410d2e039c066810d1b1a011e0678e110326011c4608916821b0b940e840cf8522046c3ce88fb0fc6259c0538022818b38fc092821b025a197c07b8ddd1b1a2f64435815e817b0224092801d00f600240a9803d043604b40858e29079a03dc05e86d301cd02f671f8d8d08a60a443ce834102be23d447d88cf0fc60d2409e40898012054c01e812d017a022429a80c50f861f241c7838306fe1f840c281d6818b02f40448535003a002401e812d021a031403d815304360b9406780e702e203f45a9818503a204840d841858fae09620b8d43f115204b45018b250436197c07b8c59172e188409086691df24542073c21b025a17c407380f71bb9033e05e8089018a01ec0048153007a086c086877b078237ac13e8144817b031403d800902a600f4086830f0db2284c3ea868f15f2238c1c78027019e03f406b83832e2e298c5a585710b8605c412682631e123bc479880bd2d7105c60a78b7c8113007408680c5001200f40968153011201ec10d82e5032a05c43e187c90da6186c471838f0df209e41c1837f0fc2075c2568bf31a2e5c5c0c2841a83af148c3314171843604b4172817102420dfc07b80e71bc905c63bd827d025a280c592821b05ca05c407e8b5301ce06c40e8c37f1bc906c65928a03115250fc39f88df1ca239dc64a84ef1ba9039e07e88370c42086c0738e1682e3086c096865f01ee15c46ee86f902e1065600e8009007a04b408680c502a6022403d821b01d61dec1d883c10c32187c6f580f71bba431c09086f9115209f45018b250ae21c646d09004818b00f41e680c50a6a51c2062c009007a054c03d810515f20074086821b1c520f34085812d011203143e186d30c36238cb8b8d2b04f2303c1c786f908360c740c2d6ad02050316004803d02a6086c03d810516a6031207bc2e506fe08dc1b240c5801200f40a9821b00f62714b1b810d003a38a40828af90216197c1e6947107fa385c4548e511cee30545be822d1ba9007603d800902a600f410d810d025a1b7c1e580c5030a03dc36f821b025a197c49188771c7e049400e8e79028a37743ce8d8d11f6057c3f187b917ca0b748a88366830b031401e83cb0dbe01ec004815304360434096818501ef03f41808deb15f208f407b41858cbe248c43b86df043604b400e8e790ae205140e482931bba1be4425817191523b3413940c5807a0f2c36f807b0012054c10d812d138a10c4062415f869222c41ca896682a74ee40044149906e1daa09ad467053104b610e93b8821b00f4004807b0f1e022c1728153096101ee9518008807b00f40a48009007a02fcb2b92a301d6001c03d8a0f1ca6398c64182970f3a23d444c8e3d1c3e265c6fb407b800e595c1ab92a301fa02fc07593b9041608849ad95bd03fa2944a52888300f61f546da89131cc6049464182971caa1aec6f98ed911ad01ee4418e531cc6320c14b851d1ca900f600492a327720b9401e87d708ca238c1c79717063a0e0c1bf8acd0dea12b403d8cf11a8a1d0c38083d105aa106a081c69b11cd01ee160803d80124a8c07593b905ca001c01e8217034e0bc43be807b141e24f40a28e531c3e37dcb2d8e6281270d245a1407b801200f41728aa125464ee410b82f10ebe11ec08681d7086e08dc19587e103e627fa01ed3b904160b940038cf1091656f42868515294a1d7c3be888318a601ec5e8803d0126235c7318125046a259a01ecbd1189e00f203dcc530b564ab410285351ca6320471e8c031cc2398c2ca86c9067500f67298e63046a05fa004c03d001201ec3bb86e104f901ee01e807b13c6001c0c24075822e01d203dc07b0079039e34296ad0d1e24ecba5888880eb01d457484b280f711940c4403d8012040c01e828d01ce27cc03d40e7807a0a34098800902061ddc342855b01ce089409a95c281cf156c206969a80f751dc370807b0252188203dc2550d2d01d60e88b3a807b002408186e1007a0a3403a85ef2a7a1a140738a6880eb00f41468103001201eca3b823700ea1a5c073c0fb1a0501ee01e828d0012040c3bb80e7081a089403d823706b60654004810301ce0a342068225007a01ec11b835b00aa0e0c0558401070a2b3407d82ed005501ee112838f07160ab43e28237054a01ec0dd40e7801200f408180e7055200f4146800901ce040c3bb812d159205e441b832706460c7c11482190f6504b6004803d051a0e4c3e280e70706040c370877708120ff4112815f046e185c096819502e22b340d88662825b06ec15a80fb1c2d039e334815d001200f41468a0f020629d44e686e1071e0e2c3e282cb055e2b240bc812d01ce20a417782ad04820f041e586970a5e43141f8870b2c260824a718ee11cf20b1c6b888a92c8e0f72104d613036e274c159817d0412099c1379647235e) (ReplayFast.packedGroup 6 0x576003833d1a71054e05b81ec824f03d4093414f89fe053a01ac02d006a3bb20a8cb3d16f612745b2414f9d1a21c4452854a829b017c9ce414583d2073a09fc8372e5504f6413881501aa060209dc169065104ce09996d517a6309a099d6d518fd04b632290bf17510496364915082471f443ab411b843a06e2072ccc7066e347a06ec0dd01ca19fa086d119226e09248844103843200aa07bc91717d90396072871f071d03a612682631e55039e19e8d2081cb1b644b780dd800e1b640738ddf08060fbc06e80f7139601a436c80e70be2576c6ef839f01ee040c0728403080e1ddc07480d7112e15dc3e940e9abb617c407441038a461482074c1030dde03a2081c7770ed205eca2440e983f60bda072c6d901ce377c07b95db01ba130408185f1080e0e7c0348777021a046c3f884d90f6603a429080e50b0e1f1409196670e420ac4b014123a0ee047ea6987328237576c0fb81f92cce1c849d4410d873e17c403486d90eee4d84015889703f2160c0ef8d7a820702140418219057903de36c80e70be2377caed80dd01ee07e41c8966681ef1d7c03487f101ee161c4cf93630e42582207bc18f14c503963b4925d01ca1fc2073d25f08ae1c8a06ec57301ba039c38e8a1081cf1b643ea873281bb1ddc39340d18f860f3a067ca6d2a0503161f1875a817b001c46140a78bca19bc25d409784d23d2ca1d949a81275344403408986ee053203fc3cb039617c443b8c510dbe21a44038889013e12a44b28ed108c501de26483c700ed01f610a82df0bce0dbc0be84cb1002173c42a404f8cde179431f404b8a6a0c94006c5b70b3a0032023c45908b500f626784f6803b122437f4009892a1ffa003c01d008e00f40048007154a551c3a480cc808f007402389f3008e00f495180eb003a02fcb2b92a50012514c1728017000e2a94b8f9547280e31444ab84c510fe4fc408d8a36808f00f495180eb003a02fcb2b92a50012514c00b80a301420264034802100ca001c5c495771bc21704552971f2a8e011c347858d159a45640b58f630496465a023c9571bc2005c00f8021136e011c0a8844d1bc6163c06740479bc229c452a81c90242029201ec00902ba00e64968ad4803b0a340048021034e243456a400980720074004803d0bde1f049dc403d803a0024118803d001200e400e82e52546096c9dc877b13ce1e5410b8929073a1cac31a8d1707060dfc97f85bd10524ee410b802b12524a8c1c993710f8a01f471b403d801200749dc879509a23bd201cc009007200749dc821b02521f0201cc039003a060c0044039803a1e5400482e50ef64ee494982310d2a238c0608331065a00e478784d1170a497415d8897074618041d4803d201a105c9a9841c807b144ca8940398f2a1dec264925d077d008e7be913322761c2488d401d803a1e4c00482e527724a8c01192a501fa00e43448a0f0faa2be404b403980120074951802301fa21d49dc87930072086c342869709e2377c1f1959d210e0674091403980124a8c01180fd017e4a9400e8bb727721e4c00380391cc624f414b804704fe001c4c88125035627f401e4047800e002400e8bb72546008c05f80391cc60a5c952893d01fa4ee43c982e50ef60aec02384d71261011e09282212b7a529428e8c53007b220c0bf4039976e01fc066402380124a8c9dc801d05ca081c01181ff15f2284c4b689590265008e00e879300120b94951820704661dec01186810f65008e00e800905ca4a8c10382330f261dec011865f0f65008e003802306922db2011c009000e0074951847b18a62edc3bd8c0116d638746c0837104d604446a28df501ba0ccc0688a94803b008c01e81250012007495293b905ca4a8c08085150f1e1df43ae80eb2d1a001c3ea8af9155a0e3c1bf8039008e283c049804b11ae013c4458088808f16bc10240398faa2ab495193b902022be450795bd0275008e004801d254a4ee417292a30202145401e81250f1e1df43ae80eb2d1a1dec025879d11f61f8c01c87df025a086c07b80471492581414880a700460cbc0bb82dd22a1008e3ce88fb0fc623d444c8022814f1be409287d70b5211fc95388e32e2e2ab41d381b709d6186c0a784ad299e16041cc402380460d1c1a48b58807300f4004801d254a4ee417292a3020214543be81252d1a1e3c025879d11ea22643ae80eb000e024c34a80391252085c309857107b21be491682dd068e066201cc007001200f400e92a52d1a024c9dc82e52546040428a878f009604943be80eb2b7a529401c8c4f011209ec4454039801200749dc92a32b7a5294075803d254a0b9408085150efa0494b46878f0096001c04986950eba2bfc0d580890b2209ec2b88c6f007246da044c0a712ce0d2433a407b849a45c201ec009003a4a949dc82e52546040428a878f000e00f46498e62807b007400492a52d1a4ee417292a3020214543c7804b000e00f457c8e62809f11fc16b813e809714d443c8144807b002400e92a52d1a4a8c9dc82e5020214543c7803d0fbe086c02380f70d2e013c3348b531bbe1f0c3e486f9115258144719717155a012c03d847f095a0e9ca6781b70b02040a03dc5712332092c7b2404fa77200f495282e52546040428a878f009e1f0c369861b11c65c5c37c88a91a763da2027d2a5277200f410d80f705ca4a8c08085150f1e))) (q (ReplayFast.packedGroup 6 0x9a011d43f115239bc4e683b109fa00c480f96a90bb2565409680231ca100c601881770306111c7f986311fad01ee0d9818b032200c43a084471ba61ba46e740239cee236c6ea400b802a008434b80030c3e18641a781f9001500860068003069e377c01086f9004501d62498489082d0086001802100960874b5a876511ba5854a8d404b8042087ca2983532a35008e0068015106e04fc5348621004601542ad87c90f86012c4dd84c2809720149b840238eee460c001834f001a377c00a813f106e29a4b1c855b082e0f844c284f100461e5402582db115203fa011c02b130a497428f802300972b7c7374023805607ecb1c8003004622a419880fe804f030490d4023805607ec001833105b5003600a92cb013220dc00689010c41003600a92cb0132032404f926f25ee000c1a7918307ea0f2c1e683c10d2e102c30f84f103f2044c35582c70122008c0068e6e80474b2c35580c925ee13f480f80070a8e02aa00ac77700ea0fd420580fb00f6186430f83cd0796101c001834f2306009c965926f0d56008c737872927da0a0c6d9400d801a012caca80151c8230145b781e30219008e3bb92cb0d5649bc07d8003001a008c544804b0029008e0ca8023002a19cc0b28b05032106565bc8d50831723e43398c1081f7007c01289e8815722a401881770306276422382491fad00c68958191241a414c0189006804f102c1fa840709aa009c00f8025000604ac02a96eb2bd259f43b0818b01b203ec6f5808301565aa437c8195203e0b6c45480c1031a50ac23f95cb09d106560ca8e6e81570aac24685bf015506560cc847f0329066605a95cb09d2051448f41958df2326400a8345033d06468c892270c6e48020c6ce7102ee060c24e8447123235420c5c12b2655060e8c98631240503068cf90af244e401c18c84471a3d01ee03a8407004e007c0128a1307e64b2c40595f880eb01d409580250ab6000c0608ddf069e460c0c095f92d6a1b844a583fb05b60604afc8a0f0df2000c0608e6f115201ec007898501ff03fc33996d281ff467c8f99007243608bc2248d1e80f70604afc8a0f11521be4152807b01fe09148cf407b84be01ea0c0c027003e009440541778ce6374a03ac0030182377c013918325ee4b2c937809f019205dcafc86e1001e10fc39489c32c52151c03a4177813a377c013801f004a56943aa827906120e2c06c953082e3188c9658099106d056e2388eff0a0e503c408414989e20452057d39f015e4eb209bc483096a05543908170812f4d3c9cf40938ede1b14481404982121d6498c403f807e576a008d4db000e004201fc4350125004600888c3007e3144383403f802200fc003833f118619da01fc58f0fa600fc008833f000e2c8a01fc58f0fa6056c00881490cfa049447088f7067e001c61994268023062c01f80110292163c55f804908a22edc24280970fa61b4c348817717b6091c1668136812f2edc242929308c205243e88d470f621ed4445815f0bca579c4d988b705c21e1c3ee80970302165c2638da483030cf40ce4097867a2662024c58f08c22afc36f8049012e25ac0af409788c2163c55f86df050a0eec01f80110292341c29981810b22025a0c0c18119c9025e0c08cce809300fc024801103e901262c78461157e1b7c1dd896b0092287c19e81da809311842c78abf0dbe25ac142804916460cf44c64049829206042c78abf0dbe1c1a01fc01108c20524140858f00922afc01f819107760a1436f8c9b1ace06dc4b5818302be073c5db81952df622dc4568863039500fe2c78461157e05241408173034e1144003803f031a0b2417386d32dfe54c2024c14905021184b09819103550046008818b08c21ddc3e8804929b5004638380110b1e2afc0c54011802206c4a6d8149042a0a0423087b90f7a064436a86db039e0b7c0cc85e704d2025c1bc937906aa072442a40978db61b546828096833319e40cc41cf8cf2359a0e5cd630b2235da04bc149042a1ee42f380971e9620ec0e4ca470f160b720d8c0112c261b6c0d840118292085414084610392584c0c886d50356004432e41c9839211841dd8007066e26ca0e4c149042a0a04230803f03922f6c0d3801193f209a400888b7059621442a49566839311840a48281007e1b6c00381c9066e2c8c0a48215066e0b34008819483930cdc50f41b788c20524140803f1aca16446bc41999c02164472341959a1e16446884193800e0b6a0c0c2cd041e19e40084149800e1184a6d829d0292060438388c30315060e6ba8d60830306dc5db819529b61f443ba84610092162c0cc8c63106206041dd819303061ba433585e70f621ee43da82e1094a1e1c11788631192231446388b911c227e4306870d042613741dc41b781da536a0d8ce070b220c0a0d5cd690b2235f20c8c191007d069e0d38d5f1ab1069e2c88c9e833b26645a0419988c24e4c197419598e2164462f419398e616446304183800e30ba0c0cc3d0b2230fa0a4c1490306187499981932946243c06c85830302200cac941818292060448781830c3a4ccc375841309061b8440184b7032a20a40e98178832b243caab887b071505260c086e12946243c06c8148832706041e2418383060606034818083072e8415194a301b2243a0c0c3cb266505fe26582b882e31acc21f415f8f1e4a4c5db850d05fd) (q (ReplayFast.packedGroup 6 0x2eec6188d2f024e57ec1da8b2717663482026c04d171a4a8419b8d4c809b2e3468087d10f4a1d84184804d171a4a846a68dff02160cf45b8404d8fa22e34a2f8e2701ea1f445c6924d0cd20054349869110ba082c3d2875f0eba05d402640fd8fa21e943b08309249a1a4c9508b8d13f650ac07e8185016a4dfc23b84e8827f0ed49fd813e809b131c7368e571c8a1b1443c8c090b32013445f889f2a1604fc5b889b91b95013630a89f9076a39a40268dca82eb265c44e88bd1cda395c362861513f20ed473481091b9503d65c68d00816b1f44926945f254217642098d4a802b1f443d28761171a03ac1848015016a340200ac01501ea1f443d2876101d60c2407887d10f4a1d7c07584f701ea1d84184924d066e0cf458a840d02f503c619b8cd8802b005405ac33701e9005607a87d10f4a1d840758309249a1a4c0788bab002a02d2078c7d1249a1a443e887a50ec203ac1848d0b01e2136c0cb8f2528be338c677853719f2293c664817b02ea1f44a2f92a12956065c7a980ed25f103c63e887a50ec203ac184945f09b603d45c692a110f22eac792817b02ea52ac11780f10b4e571c11d836a802b2a3c00a40f58fa2493434987d10f4a1d8407583092542329c0bb8bbb01ea517469741778fa21e943b080eb06124a84653875f1312005417a8d2e802b1f443d2876128be4a84a9c8429072605d400a80c7295607645eb82d9121e535ca9840158fa24a8400a838e82e3028c43a800882d305a4122824b1de505a6778825d20dd0596a6996ff249d058e2f284c706be10420afc5e504a5049e1ba8126817b0a949e140498f9a1a3405e403f8be200fc3418048824b19acaf3955102490576aa58157941e36520a6c69124ad05260a48a9a828709d400640af805a02ba060d615018104fe2cb84e4821b166c086413b81ae3572094c2891a11047e02d882e805300a46b641138d8e13ba087c6c71f89043636784548207165c1ea40f18f9e155c074c7a90ada278cb5986af0bb5036e0748f49049645e205ec0f12bb502d619e8b1480ef0b9c06d87650ec21d9c3e2811500ee13cc2a9810e8117524c03d406d932a1a1a035c741200d00ce01680331fd5009e01385630aca2df2013c565004e4d7c05e856516da1b6450640278abe158c2b2808b0aca043429a856502062dc481388fb0fc623d441c8671016a158c1e680270da617c4310820b081e06241e6856500da16cc5758b030d9213bc1bb82cd05322cf40358ea6820702d42b28157021902d62a7856516b2159429a87810206047c0898535016a1e7447d87e3016a159429a8b3d0b3e2ddc5b881250792058c3718b02822715940818112823f02d43c0879d11f61f8c240811396ee1ba45b841038a6a02d43c0879d11fa22cc47d87e311ea22042b281030d8e164c7e289390b622ddc08987ab1c6a4a444b3842316060a3c5ae41138aca0432081c5650206043605e8b6c820715946288b3c81ff18f4a4e892481f715ac51d40f18da2047cb3340ef9cfa5472064c7b71902083467c40c18f420d8a059c37700de2a640d68821107d02ae0a1833d011d02669f582b08117001c58f8b6280f701c45b2833d00e701c40038d41013201ec0398007011e3524aa6954b24ae091c9498d4d0ec2158c105815d061234bc0758997113a22f44cd95e71aa6283c61d407b800e022c03d400b8016086c00186971b0613c2045c099000e026c4fd80732a9a552c0459183048e1d843ae821b061203ac3e380ab1326309408083b1000e34840ae8c3b1a5e2eec26381e3035d02ae07580070ffa34840ae8d53187635346978673132e2c3c277409980e602560038343194d0246690849d1aa501ce0038b2680e301cc03888e516f9023e003807b9aaa01ce0038c3480e3001c61a88e5067a015e0038d54809703c40778c96807302c4059911a806311d40a640279f5e0252011c23b27510086346954b0eba21da00fcd531a9a1ba46a74015ae9205d2009c91518d10036b2b815e8017000c0058361282a48bc287400ba30619b404a80130eee002c3c882eb0bde0d3c1e084d110865622005c66d012a000c8c195db0eee134400586f9048608ec3ca92088017576c4544003a306000c336809500160034009c06700c6004c37082b28027005c031806729ee023c4de400d8016000c00686292b3e01ca006c00b001a1b84039400d88160f341fa84070762002c001866d012a576c8c184fd0c46254c0068765106e40344a58e6f01ae037cb54812b06164bdc96581b3013e2ba40c586fb00f64122006c62312a601c409482388017000c661836107ea102c4a5800b106e04ac50992ca8017000c661840b06c20fd44a586d9282a19b404a918300ca019c00f806301320acc0b8922f00ae04ec009898a8007000c005800d0042002c36c801500060d3c10591830eee20dc534899315f2142c43b966b03f20fd450992cb1032008c25f8df280471f54054838f070e50bc4e682db287e343419b8c391a3e253c5dc40058b8a00149e3402180161b6400a8021106e142c203896e8043002c001800d81324b2ca8b804a8017000c8c1800d0016012c10e80388017008430f861907820f341e5800d002a000c1a791830eee1a5c08184f1001607e42ad8055080e0fd40c986b3010a22a47378003004605a408a88190a565aa4953901f031a) (ReplayFast.packedGroup 6 0x24c2d080ed007e1b244d5400d951627ac52c88d910ae221456288cd10aa211c1b6806100be132c5608a330d7a5164351824f154500060068acb002a1f443ba86d1293201240008ae12dd215bc0ab40018fa21dd43689499002a45342b1856f0d260a2c03680470002168407684351ab50006557823b022e018402d8059010600047e9822f00950166b568059010e0b4c356965880b32abc02d805f00b201f47e78fd1216218b47eb4059955e016402d805f1fc242c4035407d80b618bc3188ff30d5a405202cc06100b63fb47e940498fa21dd43689499124e03bc03e868d0be2142c4938049002a016402e805b00be0084509840301061bcc1f98b8129a203740ea8f9e80fb1a343e8805900ba016c02f8ed91446087457c80870612534406c8f9e801b00543e8805d00b6017c006807d01d22edc5708ed90ac615bc3498a0f0ec2021c12383092c0a248c7cf40e99516286407480f101e61ef42c7859517fe1c544b440f380c2017c07989691a0e37144e840f380ba017c8d740f1802a017402d948313d6263c50288d9067221644af88210ace2ef452c40e995821b0c36089bf01da28ca03ec00d1b1a0174030805f1502261c50a8ab50b2a0dc48d88a9700fa27848d786c30d8226d40768a2a80fb00543e8929313ea158c2b78c9314d629344aa82910665003656587d10eea52642d180150fa60a145ff8173001a01e44f5807d0d4e164c53f400d850a168c5ff81730fa61f44006952880fb1aec03c89eb00221a9c2a8859305f635fc53c807d134d039e4b980ed12c5033e2b78014819302544a040a38ad2005204ac33d012901a603380690146232a04cc38b26e2026205ac5f32c4502962f2866f0f0502463ed8e32809f013c337867316d1013e5b3867916dd01368bd84432319012e56c804b176203cc5ca4047813e130416b80ce802b1f449268693009a1f443d2877d0eba2e34926945f254203a404889fb10ba1a441058047002a21e405a8db9166e5c5c07a899b117e227c0278d3917762c9caa08d2e809f082c07a899b116e22b402788630c7a0cf40b28b770dce10aa00ac0470122217410587d1249a1a443d2876106124a844fd80e9009a0054334875d0ebe517c0528e3d1c2a35042f2899b067a22dc5b288ad017e14b46f68863098e392c08180c91b75029602387d1249a02443488b8d25423bac074804d002a19a4a2f80e71c3e352407a822f017e00446fb89970a6e227475e8f030fc63e1c6e183f90149039e023809110ba082c3e887a50ec20c2495089fb01d2013400a924d0cd21d743af945f133622dc45f88b9115a227c46f80e7067a218c07d80fd2ada04244cb8b5901e238b2084cb4d01e2381207ecb3d1b5e02fc4cb8da281f7043c1658d9681cf22cc44f8d39132e34bc05f92ad058a2c9c0738bbb0a7e246a023c0910fa21e9442e820b249a1a44074804d0cd21d745c692a12b7a03ec0238d49187635044cd88b9024a237c373801f022652dc69040479b2e03ec04887d10f4a217492686912b7a28a41058b8d254203a4026875d28be201437f83ed01fa042402380f5133622dc456810b181e4a2a085d4b710c60cf45bb4047a5421f44048885d0f4a1d8408480fb01fa2e34a2f924d0d2228a440283ed0dfe25ec2e095bd0eba1d7c3ba948d08520d8c37a804708320f44a5b85d70b19011ea7080470b190426402897b24de01544098cae81fb2e343e8945f01224934348885d145220141f687a50ec20c24950897b270203ec10580e9009a1d7c05f92ad058a5c5c07a8c0f133610640b388bf07622c0c5758b3d02a2221c08640fb81221f443d28761249a1a4495089fb10f202d467885a51375013e775822f067a2dcc0278b590a0605a207acd49067a2db2078c52d01930ef42344091812203249508ca681930134048822f25421f44074924d0d2233e4362876f28be0cf458a86690f4a1df407a86e70dd2341c07d883301e222f407e8c2901920b3413280511a9503f63ae93ff0c1235bc65d858f0f5a23c2078c091009a1f443d2877d249a19a407a86e91a0e1b9c36285e50ede517c671875d2bce052c61483b127fe18246b78cbb0b1e1eb4170923f098e51c407840fb8ede1d7445c95e718524ffc3048d6f1976163c55b40f58d8a18f445d88c511c222e43878251133503a695080e91aa60cf45bd40e981d2013400a87d1249a19a407a810b10ba02fc07e86910416179407d8f711c123b4c30740f581fa03d4074804d002a1f4492686690f4a1d743af8b8d0c061794085885d017e02d4b7f820b0212366c35d860f117e227c0938ded098e040c6db4127932e3822085c0911a1503d607a80fd8fa249343488e6081eb024407a80bf1a1503d602685e50fa21e9407480150efa4a8407a80fb8122342c05a8e4e81eb1dbc6a98d911c121eb4170875281d31f44a2f8e30816b1f443d2876110ba517c95080b5285611fc07e80e903ba0e1c2ba95ca81230cdc0488a8f2542354a048c3370fa2493434892a11a9201342f280f507621f4492686692bc2517c9508d3905f200545c6840d080a08ec0488d41012a2c9c07d80b4812322e446f88bf113e1c0c4cb8d2f0792348404882b7021d03d602680150fa2493433487a50ebe517c95083371a7205346a485e50d8a084479f88bf113e03d46a0899728e234ba07ac879290a)))) (q (q (ReplayFast.packedGroup 6 0x53840f98426800b007c19e80070042008c3ea8005076624143498eeb008e4b2c5b8822f001e3cdc33780f4801f003c00f8005004600542b1833d120a0ecc3498b71045e001c77582470faa011c0108a0f1452057414283d1010a065c131803300f1003e00f800500464a4c19e890507661a4c5b8822f0faa011c9658007166e3bac778826320f10016011800700ae017485c8005000e546c977800f03b21a72007c02300421f5400f833f067a2df403f8005000e546c9778a0f02421f8402e90c70e92047402586cb0416202cade81fd1a2613a4036800f0dce1c6c00c802f2bde39bc02686251cc501363c3822f1cc619bc07f804d219241e48cd919101aa056a026c66f0c7500be76c843e8033008c76c8023003e0cfc01087d5067a2df403f8007000a546c95d8a0f00961b2c02e80bf0e92202c0fe8d1309d2047486387e1024201b4007871b070e56f40c085110152219c731809113b64b9444983d1028e13142e6801907fe3754327831906260134a5880128033007c19f8dd5003e193c017831904c6464400c917c801f00140118007257600843ea801f067e0cf45be807f2a364bbc507805d0d964b943e48d9f0e6201f4007843f00a501f6204840d02f1014e00f833f004601743e487d50e621a2473787870cd2008419e8b7d00fe001c002951b2576283c3658d9f13b64b9410587e1218e02fc1e88dd50b1a193c26280531cc501b6ade820b0f9212d43968721026e4c9c6cf81470ebe01b473180a71cdd012e01180210faa007c19f833d16fa01fc0038005141e1f840258a29060e1d9c274858c809700140118021003e0cfc19e8b7d00ba1d241d283ad218e1f5403f811d017e3b642b9843d2bd2283c51483070ec2398c9a38e6f00fa32340258c0c80fb19bc6ea80759ca2382c5138e3280bb001c00280210046007c19f833d16fa1f5403f838f09d24bbc3f0943100ba05541d5858680bb008c01087d5003e0cfc19e8b7d00fe001c002838f09d21f842c44057a5725bf2029c31306b100163ea83930046499c010801f067e0cf45be87d500e6014c0f7822103fa1dec27082e724e650c41a5800725721c9438b80050b7a12442bf866527e500160118021003e0cfc19e8b7d0faa01cc029877b0e2e50c43929267289607bc11081fd040a02fc51483d109c201741a584af000e4ae41738749128a39bc002816f00ae398c20d96e507a61a6c4048c8c800b105c1e98e630cde20240028c7680e703641c64053941e0d2c3e4944b24ce0b9c05f87d50ef6001c514822124ea07f42bc85750af63b643b483d100ae014c1c94057895e156c0b787970d120f9c20d4053895e1f540038057092e014c1f28d4a80af1c6c03a40538e62100424b40238046007c049833f0d263432011c023120a00fe00f833f01263432011c01f067a024c58a8021067e001c51a8cf71cde283c337822f044e04cc11d91488043007c19f833d0126001c3ea805316fa2c5401089050d1a00fc5708c9313f601ec57c97170ec20c2401180eb02020b2c575801515c21d7461283b10ac6266429a820b16062d3459e84e717ba33ea029c01f067e024c0678d0d0d1e1b64003818113f62be4a87401f800e029403e8057003e014c4fd81b90d1e2be40c0807280a701f402b800700a501fe4b58d46803f01f402b8007003e014e4618d48803f01fc052807d00ae06e408d808f003e041c6a38053074e0214030838a803f001c00f8bba80ff01f402b80a50372086c00389fb003e023c1e5818110160b3c41b8bbb0302001c08385af070a06d40e9837d0281007e047807d00ae029400380bf0302032406e89fb0372046c278820b0782315400f87fd1a42354c61d8d41022601bc16683770269007e1e08c5500221db4628807f17be354c61d801f011101fe219807e81bb01f40038057032e06a46a440c9814a001c03e8057032e06a40478d490ad6046c0c2408f811e01f6003807d019e01cc3498d5280fb01f43818007019e2edc00a80731a42032454f801e8193001c0678bb700e61a446a68d4900fa348409280ed187501f6003807d25262edc00a80c90a6a158c6978d4d1a92057c69c40d9a4ce05949fc40c98cf219cc6a140ab8126025604a8087810e2c52052c093000e028c0c98ca48147024c006c0950019024e1a28093066e0d0c00380cf164d024e19b8056810f033c0c98d0c80fb033c3488072807f1f34346803e80f35b24885406d8ec62912035c3a5075a199a033c791025604c401595ed07d60dec315852880c34a8ca2592ba80bf019c50d405d854256f202dc6950c3a106202cc00701c900f619f833719fd009ea848027020a016426684f11535009e1e68261043600f4055802680b30f34b4780ab16f9012e1bb80a4809304b49fc81208003001c000833f140900feb4487a2800300040518ad280030004569400d802a15bc58a40018002048c00680150ade257a000c0150002050c2b7895f001b0cf45024001943200043e88775001a136c0088079293227ac26d801100ba016c02f88d910ae21644428821177a25fc56291af0d92039a006c015001a37b42b380c8801b0004006801513d6236442b8885158a00fc2b38049012a24ca024c59f0c12132c00a855107761b5421a817f28525a9c0c78a30807f2364428836d0f5a000438187d100ba017c0088a1d235e) (q (ReplayFast.packedGroup 6 0x2c0078319048a001c00c93a921023ab49ab8001049a091400f8319003242040ec80050016003c9d4822f067e001c09c97490aba39bc0018fb5002d00660028001049a007c0058319045e092c19f800712f62014a7b82d92b2202b406180cb1dfa3b7400e932902d64e0400a8018803b0004125824d1e26007c19e80931dda00d40d0801d1e0a06fc069401d800209341258f5f1e26007c18c8efd0456011419e80072956037cafe8fdf02f636ac2128517038a11cc08f400fa3024ad4287400b803e000418c823f049a0cfc19e8093000e002c287906b1d5a0c3458a816d002a3432005c281003e000418c8315048a093419e8093000e002c14d829f275246ec8408fe91d5a00e481d80f927d6437a005c01f00020c541178245049a0cfc00380ab042e002c0a280db23764fe4756800f24de408c1848e6f018a202a005c217003e0004117833f067a001c005801d27523ab4007937100c20c245be8e6f006e29f40b68066803b002c0ec801f000208bc19f8007054e0e241c394312896514c756813b2652157400cc0211cdd002e10b801f00020c641258245049a001c8408efd24de0a941688f9900160284a2983868017007c000822f067e093412583191dfa003c73790650456011419e800710160f8c84e875b0cca0c24315816f215a42ac0e2847d0b8e047a000c00b04c6442c00580510002036c00f8263028a4ea44c0833f067a070c00c80c305a23f54016801d00464fe4397819703362352011c01f067a0cfc005805113024ea4000801905a2027413181450126001c58a95f902821574686401da49e53441c787d116fa4b2406c81810405006600580512752260413180050402007414082a500323f5200ec0050016014416c93a88033002c01680510002036c0e1801f04c605144c0833d000e3ea43fa9037032e066c864806529564f449fc8363106a0e3c03b85048003002c02893a91302098c002801f067a001c88580192a96022c015919101960b641408001054a3f540168022800300040058263000a01449d480192a9a001c4c0954b011600ac8c8801d1a76032c100916105860b6414085c30f1a1d8488580b707120104a94960d10da0d34b0a87a123361a6c23681c504d900ae3c68761221600ac2e4809f25de20148cd8201054e0da42ba8abe8057170c2e481f323350066005826300a24ea488580b70712001400f833f067a001c5be803f003232bc16c929b0186032c7ea9191273e1fac3f6882b112a02e48cd8c95005630440cd806f2192128c2c0846f231100ae00f833d067e0014005826300a24ea4885801905b2030c7ea80cb23224e7c64a87ed112a1fa405b8ec11d8a095c12e8041005600b40a9849d015d00ae36481a5034601bc044923908ea00c40f084a0803300fc00f833f067a2df405f800b04c601449d4910b016e0e247618ec11d8a260412e80050126001c14082d1054e0a9414d821d271e3f5403f858f005a23b4483939f0032008c220819b0342068c3f583052a52376c864882b018217ec2ba857b07be466c8c4918511de071405c8097113607aca348126804706f40ea87f503364322005c00b1e6e007c19f833d000e02ac0078b7d2216008c186830724ce529c756816f028a41e48cb835d09d243248cd85010b8e229c49f40238156002c79b801f067e0cf40078b7d00aa001c011802b020e0c14756814520f20e24017806301064be414f852d077a00cc1b48bc4806707c43f0402fa21645bc05d801f067e0cf40038fd5005e432404c93eb22c20a1c64a402f8382066c09e81e68057008c3e2800b2216007c19f8f37001e40dc0158fd50376068460a402b81560c2417487650046002c79b801f067e0cf40078b7d0302018c015802f07160e9c5b080bc805f02ac00f833f067a002c79b800f16fa060418482e900c600aca2587c50126001c1c4916f25fa40dc88590c9036a0564ae3803b077a45f2011c0ab00163cdc00f833f067a003c5be805503023b0c0028093000e442c1c7839304024e5416c95451faa0a0410b82a700fe02c4a188019060a3ab40b79079232e008c03281d50b3a15d4015882923360f7c28085c70a56384a011c0b1219254c406a819b03ba2c448cd4019861240dc1ae80f92191005e2ad886707d23dd443a400b8016003c01f800f003e0cfc0028e77003e0cfc19e800f16fa015400280070cf219cc7378119002e0874731401783021d143cd8e62801f1f4406797168017007c003800f01b60c5c778800b2a961e3405180cf166d002e00f833f067a2df400780db062e3bc49d48981002e001401f81810032156c09780210016394a010d65107d202343324019803e0c5c7788005067e001ca5581412bae3c0482094d319263c9c1a88d8e801f4ea400b8005003e0cfc19e8093000e003c5be8019025200f4a4885ef10ce314421480590ad633bc24e8f3118ea02347484019a752001c00f833f1302003c7848389067a2df40028019195e0e1c64982a503aa01fc76a8f0103363bbc7314019800e007c19f89812752003c19e8b7d0302005c002929b01023b5400c887510ce10a42b58e770cf2398c04d821b18a22d4c40282d90f921b4c0f994af1289006600b8e531cde026c16786731ce63042007c0cf2a961e343ae93a91e125534002801f067a024c58a807100f6013c04d87c7100a) (ReplayFast.packedGroup 6 0x4002801f067e0cf49498b7d0d2a39bc0c0855b192613b4117800d0016499c17386170c3a13c43b483e1016a5c5400784390f42015402d81791d3612b42928b731ca200842e38e77192a0b34883400f915249cc8cc917f230e16048ce814f0b8e4432005c0010006007c19f833d25262df40048e6f045e001434a8c93000e4aec97786ff0016599c454955f22c500362ad81d90ff210040bc400b8ab6194c02f84010ff10026001801f067e0cf40038bb716fa002c0068003000e007c19f833d176e2df40c080012e920e1400180070016000400f833f067a2edc5be8013000a0604ba48017001e17dc05f86850cd203ac73b80190002006c20483fd003e0cfc19e8bb716fa105400280030016004c73b800725de07cc0c09749001e17dc0b49371063201a400e802900110086ad98f348037007c19f8003067a2edc5be80070852006c00f833f000a0004001833d176e2df40058013017e03ac73b86851cc61b1400392ef03e60604ba480170fc2003c2fb866908021034394937100d200a415f85870d963754262820b027e382a00dc01f067e00140008003067a2edc5be800b002602fc0758e770d0a001c0c09749002e003c2fb866900330b2c00c4013800e15ac21484e908261762007c00b000e000c00f833f067a2edc5be800d000e0014001801f067e0cf45db8b7d0016004c68d92ef017e060400086852e9207cc00b87e100360c24075800e80371d9c3b0858d00d6175a009c7d70b3a13a4a4f400f952a382c7288e33182a364c2638537199900361f484bf070d002e00f833f067a2edc5be81810ef6514c1738afb003e0cfc19e8bb716fa4a6c00086850016006c3bd80050cd20b9c933820b289603ac00986e504fa02fc007800c80272a54a1f80bf03021dec5d985a1023a2c4c73180131c1638cc60a8d31192900767198c95059a42d2009c0f7002620741bb8c948037007c19f833d176e2df4a298009030e2edc00f833f0ef60b9ca29833d16fa00245c1800b24ce082c0018381017e00043428005001e00343eb859d13dd003600f833f000219a40028e771cc63754006807500250036002801f067e2a5410580010cd20a5424e800d059609145b984132319003e54a86690a6a10542b5840f052a39dc7318dd5093a0adc006c3b728e9002e00f833f067a2edc5be9453001609c4004400b803e0cfc19e8bb716fa000ca29818124ce512c43a80010d0a5bfc94d800b013e00140e68ddb017e2c94173836902fa03ac105877b0cd200343238fad2dca13149c593711cc63754165813f192a02cc5f3400d803e0cfc19e8bb716fa514c0c09267289621d400086852dfe4a6c0e680bf164a0b9c1b4817d01d6082c6cf93710596375464a80b31829002e1c087a10dee10ec35c40038006000400f833f067a024c0068b7d0016005c686400b8016007c19f833d001a2df40018001000a024c1c5800f0f22156ca1e838507d205e432184c909aa134cb4e852b018e05c408a93a30dfa2aac004400fa1720b2c33486951cde270c117855b02f20144063840d08261004a2d852b003604749bf8d0d060e324c1c7820b01020804024826501a20d8cb3388331b9a431c454873e8017007c19f833d001a2df40018001001e005c005838a802f041c1c2400b803e000c19f80050002003419e8b7d000e0244007942b001625e405f801719261a144028e6f0dfe007c1178011000a0cfc00380910006000473b8e0b1ca230547198c950ee2131c29b86c906ee05841fe81c70a0e41c4757907b062218cc91f4017a85602fc008889301b2431c73b8e0b1cc6394460a8d931c66131c29b86c506e20b8491f81611242179c204840f1baa49e473a400b859650ac0058c9301b2005c05f8c930d2a50ac0c0866921720e1422680eb10ea006473b4017820e529c05e9594801f003401f400b80160c6a006d2930126000400680150a6a1f4400f833d176e033c34885630ad201cc0088b2f003e0b843d68005003e0cf45bd801f067a355c5ac8b7116da2d343c48162800754e400140099536085c40540038156000c000800f0012001434a801f067e009c6498e6f067a2df43bd80072e5e002c0a084ed002e041c1c78149106e1da43e183c1060a568a00bc007000a007c19f800b02820c3430e861709e2086c73b944107c2108c2528e171ce9002600f833f000a39dc00f833f067a2df40558003000219a4003801728561a1400480eb020e0e2c16580d9204621d400cd0c7112600447058e631b26394460a86c50cb20dc446f88ef0e1e226c37389972d3a38ca004c0ab061a000434293c3071602ac18487650ece001ca259023003e0cfc19e8b7d061a003c15280092b2a52ac60a836b062a3e82004c12f0ab620a40048bcc802f007c19f833d017e2df2007c01f067e0cf45be80ab000600043b0800f0f22191c05f801f067e001ca5595d70cd20c24183942b07160e3c34280eb0416534c3e186b51cea398c4fc88bf1c66382c7498e50801f02ac00280010d2a001c3cb85190a4e324c3b08309060e3ab430e84191d360e2a005c97b0715000e070801f067a024c06b80030616021a001c0d701c603840128001003e0cf404993e106122c54111812b26f6001c00186850f2d000e3cf80148003001400f8001049a091418a800b0006036c95a91ba80070014000824d003e))) (q (ReplayFast.packedGroup 3 0x60434a8e6f0f2e5d24649822f019a394400685b11cee003c1fe801d12f60e140f283051a31003e00f833f000a033c000800b017e002473786951926001c00180cd1ca239dc64a82cd1c1638cc29b822f13f645ac214880512f65642006c01f067e00140008003001600240678e6f0d2a324c003800d045e1e5c4fd800f082a004493384e90085004600f80070006002c0c09749000200244fd8005019e1a543cb833f1cde08bc6498017001a170c007840907fa02fc008821b0c2e1e5c69e8e17024213a475f82e2801f1dec003919509d2499c1738d18801b02fc0678535030a0f0c728400b800e00244fd877b0006) (q (ReplayFast.packedGroup 2 0xc0048005001a007c19f833d16fa0004348800b002a15a42b18b7101da2dec5b28b5916da2d345278b3c8007007c19f833d001a2df46cb801f000e0034000833f067a2df400a85630d221f44001800512f60b6465781e500c2122c0b29455022100360058007001227ec3bd80030002001400f833f019e) (ReplayFast.packedGroup 0 0x558001000e015a000c093012a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40252 : (runProg 6 (evenMask 217) (s40252,get4 s40252 0) p40252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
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
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h66 h80 h84 h87 h94 h96 h100 h109 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s40252 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3388,Z7030,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z4362,Z7825,(R u65 Z851 65)⟩,⟨(R u100 Z1854 100),Z5045,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2556,Z5783,Z2556,Z2556⟩⟩,⟨⟨(R Z294 u66 66),Z3672,Z7246,(R Z294 u66 66)⟩,⟨Z1076,Z4663,Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R (R Z5302 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2693,Z5977,Z2693,Z2693⟩⟩,⟨⟨Z472,Z3868,Z7394,Z472⟩,⟨Z1305,Z4782,Z1305,Z1305⟩,⟨Z2196,(R (R Z5411 u63 63) u127 127),Z2196,Z2196⟩,⟨(R (R Z2877 u87 87) u127 127),Z6766,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R Z621 u45 45),Z4096,Z7612,(R Z621 u45 45)⟩,⟨(R u96 Z1582 96),Z4922,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u109 Z2336 109),Z5575,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u57 Z3021 57),Z6896,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3456,(R Z7070 u80 80),(R u65 Z29 65)⟩,⟨(R (R Z913 u66 66) u84 84),Z4531,Z7845,(R (R Z913 u66 66) u84 84)⟩,⟨(R u100 Z1870 100),Z5202,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2607,Z5807,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z324 71),Z3715,Z7281,(R u71 Z324 71)⟩,⟨Z1109,(R (R Z4690 u63 63) u127 127),Z1109,Z1109⟩,⟨(R Z2052 u36 36),Z5323,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2743,Z6090,Z2743,Z2743⟩⟩,⟨⟨Z515,Z3959,(R Z7463 u80 80),Z515⟩,⟨Z1381,Z4807,Z1381,Z1381⟩,⟨Z2232,(R (R Z5463 u63 63) u127 127),Z2232,Z2232⟩,⟨Z2914,Z6803,Z2914,Z2914⟩⟩,⟨⟨Z663,Z4216,Z7636,Z663⟩,⟨(R u65 Z1694 65),Z4946,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5715,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3118,Z6923,Z3118,Z3118⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3534,Z7147,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z973 20),Z4567,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1924,Z5229,Z1924,Z1924⟩,⟨Z2640,Z5844,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z361 71),Z3783,(R Z7304 u80 80),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R (R Z4719 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2075 100),Z5367,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u62 Z2780 62),Z6441,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z545,Z4023,Z7495,Z545⟩,⟨(R u28 Z1404 28),Z4861,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2252,(R (R Z5493 u63 63) u127 127),Z2252,Z2252⟩,⟨(R u57 Z2938 57),Z6835,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4254,Z7714,(R u7 Z710 7)⟩,⟨(R u100 Z1741 100),Z4973,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2452 u127 127),Z5741,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨(R u126 Z3200 126),(R Z6944 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3611,(R Z7198 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z989 20),Z4598,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1971,Z5273,Z1971,Z1971⟩,⟨Z2662,(R (R Z5861 u63 63) u127 127),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z427 65),Z3828,Z7370,(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z4744,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2157,Z5388,Z2157,Z2157⟩,⟨(R u126 Z2816 126),Z6732,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4048 u63 63) u127 127),Z7576,(R u28 Z563 28)⟩,⟨Z1490,Z4886,Z1490,Z1490⟩,⟨Z2281,Z5545,Z2281,Z2281⟩,⟨(R u121 Z2957 121),Z6878,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z762,Z4303,Z7798,Z762⟩,⟨(R u100 Z1793 100),Z5016,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2506 u80 80),(R (R Z5760 u63 63) u127 127),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3328,Z6980,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3422,(R Z7038 u80 80),(R u1 Z12 1)⟩,⟨Z859,Z4380,Z7830,Z859⟩,⟨(R u100 Z1858 100),(R (R Z5050 u63 63) u127 127),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2576,(R (R Z5787 u63 63) u127 127),Z2576,Z2576⟩⟩,⟨⟨(R Z298 u66 66),Z3679,Z7263,(R Z298 u66 66)⟩,⟨Z1082,(R (R Z4670 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R (R Z5306 u63 63) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u100 Z2698 100),Z6014,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z479,Z3876,(R Z7419 u80 80),Z479⟩,⟨(R (R Z1337 u92 92) u94 94),Z4790,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2210,Z5415,Z2210,Z2210⟩,⟨Z2888,(R Z6780 u80 80),Z2888,Z2888⟩⟩,⟨⟨Z631,Z4114,Z7621,Z631⟩,⟨(R u96 Z1641 96),Z4931,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R (R u109 Z2345 109) u125 125),Z5581,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R u57 Z3034 57),Z6900,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3471,(R Z7080 u80 80),(R u65 Z33 65)⟩,⟨Z917,Z4540,Z7849,Z917⟩,⟨(R Z1895 u45 45),(R (R Z5207 u63 63) u127 127),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2612,Z5811,Z2612,Z2612⟩⟩,⟨⟨(R u71 Z331 71),Z3754,Z7287,(R u71 Z331 71)⟩,⟨Z1118,Z4698,Z1118,Z1118⟩,⟨(R u100 Z2057 100),Z5329,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2757,Z6142,Z2757,Z2757⟩⟩,⟨⟨Z522,Z3986,(R Z7473 u80 80),Z522⟩,⟨Z1387,Z4815,Z1387,Z1387⟩,⟨Z2236,Z5469,Z2236,Z2236⟩,⟨Z2921,Z6807,Z2921,Z2921⟩⟩,⟨⟨Z675,Z4230,Z7669,Z675⟩,⟨(R u65 Z1701 65),Z4950,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2390 126),Z5721,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R Z3123 u92 92),Z6928,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3568,Z7161,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z977 20),Z4576,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1931,(R (R Z5234 u63 63) u127 127),Z1931,Z1931⟩,⟨Z2645,Z5848,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z367 71),Z3789,Z7330,(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),(R (R Z4726 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),(R (R Z5372 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z2787 62),Z6694,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u28 Z549 28),Z4028,Z7499,(R u28 Z549 28)⟩,⟨(R u28 (R u20 Z1414 20) 28),Z4865,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2261,(R (R Z5498 u63 63) u127 127),Z2261,Z2261⟩,⟨(R u57 Z2943 57),Z6854,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4274,Z7718,(R u7 Z719 7)⟩,⟨(R u100 Z1749 100),Z4977,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2463,Z5745,Z2463,Z2463⟩,⟨(R u126 Z3207 126),Z6953,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3635,Z7202,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,Z4610,Z1032,Z1032⟩,⟨Z1975,Z5278,Z1975,Z1975⟩,⟨Z2666,(R (R Z5865 u63 63) u127 127),Z2666,Z2666⟩⟩,⟨⟨Z436,Z3833,Z7378,Z436⟩,⟨(R u121 Z1270 121),Z4749,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2166,Z5399,Z2166,Z2166⟩,⟨Z2826,Z6737,Z2826,Z2826⟩⟩,⟨⟨Z574,Z4059,Z7583,Z574⟩,⟨(R (R Z1498 u94 94) u125 125),Z4891,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u100 Z2285 100),Z5549,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6883,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z780,(R (R Z4310 u63 63) u127 127),Z7808,Z780⟩,⟨(R u100 Z1799 100),(R (R Z5020 u63 63) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 Z2518 57),Z5771,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3353,Z6990,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3430,Z7054,(R u1 Z16 1)⟩,⟨(R u20 Z879 20),Z4407,Z7834,(R u20 Z879 20)⟩,⟨(R u100 Z1862 100),Z5054,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2584,Z5799,Z2584,Z2584⟩⟩,⟨⟨(R u7 Z312 7),Z3692,Z7267,(R u7 Z312 7)⟩,⟨Z1093,Z4679,Z1093,Z1093⟩,⟨(R u71 Z2021 71),Z5310,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u100 Z2706 100),Z6034,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R Z488 u66 66),Z3881,(R Z7436 u80 80),(R Z488 u66 66)⟩,⟨(R u28 Z1342 28),Z4796,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2219,Z5424,Z2219,Z2219⟩,⟨(R Z2902 u64 64),(R Z6790 u80 80),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4120 u63 63) u127 127),Z7625,(R u109 Z641 109)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z4935,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R u62 Z2360 62),(R (R Z5585 u63 63) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u121 Z3058 121),Z6909,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,Z7090,(R u1 Z38 1)⟩,⟨Z943,(R (R Z4550 u63 63) u127 127),Z943,Z943⟩,⟨(R u109 Z1902 109),Z5215,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2623,(R (R Z5815 u63 63) u127 127),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z336 7),Z3760,(R Z7293 u80 80),(R u7 Z336 7)⟩,⟨(R Z1126 u94 94),(R (R Z4708 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2064,Z5334,Z2064,Z2064⟩,⟨(R Z2766 u125 125),Z6247,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z529,Z4006,(R Z7480 u80 80),Z529⟩,⟨(R Z1391 u92 92),Z4849,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2240,Z5474,Z2240,Z2240⟩,⟨Z2925,Z6813,Z2925,Z2925⟩⟩,⟨⟨Z683,Z4239,Z7675,Z683⟩,⟨Z1712,Z4956,Z1712,Z1712⟩,⟨Z2401,Z5732,Z2401,Z2401⟩,⟨(R u62 Z3182 62),(R Z6934 u80 80),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨Z141,Z3589,Z7169,Z141⟩,⟨(R u28 (R u20 Z981 20) 28),Z4582,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z1948,Z5264,Z1948,Z1948⟩,⟨Z2651,(R (R Z5852 u63 63) u127 127),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z389 1),Z3805,Z7337,(R u1 Z389 1)⟩,⟨(R u96 Z1222 96),(R (R Z4730 u63 63) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5377,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u126 Z2800 126),Z6715,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z553,Z4036,Z7509,Z553⟩,⟨Z1461,Z4870,Z1461,Z1461⟩,⟨Z2271,Z5506,Z2271,Z2271⟩,⟨(R u57 Z2947 57),Z6865,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4291,Z7726,(R u7 Z725 7)⟩,⟨(R Z1763 u66 66),Z5006,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2480 u64 64),(R (R Z5749 u63 63) u127 127),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z6964,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩,⟨⟨⟨Z268,Z3647,Z7218,Z268⟩,⟨Z1056,Z4616,Z1056,Z1056⟩,⟨(R u7 Z1984 7),Z5293,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2671,Z5869,Z2671,Z2671⟩⟩,⟨⟨Z453,Z3840,Z7383,Z453⟩,⟨(R u121 Z1277 121),Z4770,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2180,Z5403,Z2180,Z2180⟩,⟨Z2852,Z6751,Z2852,Z2852⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4068,Z7587,(R (R Z593 u80 80) u92 92)⟩,⟨(R u62 Z1510 62),(R (R Z4897 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2291,Z5557,Z2291,Z2291⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6887,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z814 1),Z4330,Z7814,(R u1 Z814 1)⟩,⟨(R u100 Z1846 100),Z5036,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2538 121),Z5775,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3373,Z7020,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3446,Z7061,(R u65 Z25 65)⟩,⟨Z897,(R (R Z4419 u63 63) u127 127),Z7839,Z897⟩,⟨(R u100 Z1866 100),Z5197,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2596,Z5803,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z318 71),Z3708,Z7274,(R u71 Z318 71)⟩,⟨Z1102,Z4684,Z1102,Z1102⟩,⟨Z2030,Z5318,Z2030,Z2030⟩,⟨Z2729,Z6074,Z2729,Z2729⟩⟩,⟨⟨Z493,Z3935,(R Z7440 u80 80),Z493⟩,⟨(R u28 Z1349 28),Z4802,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2225,Z5457,Z2225,Z2225⟩,⟨Z2910,Z6798,Z2910,Z2910⟩⟩,⟨⟨Z653,Z4200,Z7629,Z653⟩,⟨(R u1 Z1666 1),Z4941,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2367 62),Z5711,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3071,Z6915,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3528,Z7112,(R u1 Z42 1)⟩,⟨(R Z967 u84 84),Z4562,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1909,Z5220,Z1909,Z1909⟩,⟨Z2633,Z5840,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z341 7),Z3776,(R Z7298 u80 80),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),Z4714,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2070,Z5338,Z2070,Z2070⟩,⟨(R Z2771 u125 125),Z6394,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z540,Z4011,(R Z7486 u80 80),Z540⟩,⟨(R u28 Z1397 28),Z4856,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2245,(R (R Z5480 u63 63) u127 127),Z2245,Z2245⟩,⟨Z2929,Z6817,Z2929,Z2929⟩⟩,⟨⟨(R Z703 u94 94),Z4246,Z7684,(R Z703 u94 94)⟩,⟨(R Z1734 u36 36),Z4964,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u109 Z2429 109),Z5736,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨(R u62 Z3191 62),(R Z6939 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨Z194,Z3595,Z7187,Z194⟩,⟨(R u28 (R u20 Z985 20) 28),(R (R Z4587 u63 63) u127 127),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z1952,Z5268,Z1952,Z1952⟩,⟨Z2657,Z5857,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z418 65),Z3823,Z7346,(R u65 Z418 65)⟩,⟨(R (R Z1231 u84 84) u87 87),Z4736,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5381 u63 63) u127 127),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u126 Z2809 126),Z6725,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u28 Z558 28),Z4042,Z7520,(R u28 Z558 28)⟩,⟨Z1472,(R (R Z4875 u63 63) u127 127),Z1472,Z1472⟩,⟨(R u100 Z2276 100),Z5535,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u121 Z2952 121),Z6869,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4298,Z7732,(R u71 Z748 71)⟩,⟨(R Z1789 u36 36),(R (R Z5011 u63 63) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2502 u80 80),Z5755,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3317,Z6975,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z287,Z3663,Z7225,Z287⟩,⟨(R Z1072 u87 87),Z4651,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u7 Z1992 7),(R (R Z5297 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u20 Z2679 20),Z5883,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z461,Z3861,Z7390,Z461⟩,⟨Z1288,Z4777,Z1288,Z1288⟩,⟨Z2187,(R (R Z5407 u63 63) u127 127),Z2187,Z2187⟩,⟨(R (R Z2873 u87 87) u127 127),Z6760,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4084,Z7603,(R (R Z597 u80 80) u92 92)⟩,⟨Z1553,Z4901,Z1553,Z1553⟩,⟨(R u109 Z2328 109),Z5568,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6892,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4350,Z7821,(R u65 Z843 65)⟩,⟨(R u100 Z1850 100),(R (R Z5041 u63 63) u127 127),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u121 Z2547 121),Z5779,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3382,Z7026,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,Z7032,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R Z4366 u63 63) u127 127),Z7826,(R u65 Z853 65)⟩,⟨(R u100 Z1855 100),(R (R Z5046 u63 63) u127 127),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2560,Z5784,Z2560,Z2560⟩⟩,⟨⟨(R Z295 u66 66),Z3674,Z7258,(R Z295 u66 66)⟩,⟨Z1077,Z4666,Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z5303,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2694,Z5978,Z2694,Z2694⟩⟩,⟨⟨Z473,Z3873,(R Z7398 u80 80),Z473⟩,⟨Z1313,(R (R Z4783 u63 63) u127 127),Z1313,Z1313⟩,⟨Z2198,Z5412,Z2198,Z2198⟩,⟨Z2878,Z6767,Z2878,Z2878⟩⟩,⟨⟨(R Z625 u45 45),Z4099,Z7615,(R Z625 u45 45)⟩,⟨(R u96 Z1585 96),Z4926,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u109 Z2339 109),(R (R Z5576 u63 63) u127 127),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u57 Z3022 57),Z6897,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3458,(R Z7073 u80 80),(R u65 Z30 65)⟩,⟨(R (R Z914 u66 66) u84 84),Z4532,Z7846,(R (R Z914 u66 66) u84 84)⟩,⟨Z1871,Z5203,Z1871,Z1871⟩,⟨Z2608,Z5808,Z2608,Z2608⟩⟩,⟨⟨(R u71 Z326 71),Z3716,Z7284,(R u71 Z326 71)⟩,⟨Z1112,(R (R Z4691 u63 63) u127 127),Z1112,Z1112⟩,⟨(R Z2053 u36 36),Z5324,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2744,Z6118,Z2744,Z2744⟩⟩,⟨⟨Z517,Z3974,(R Z7467 u80 80),Z517⟩,⟨Z1384,Z4810,Z1384,Z1384⟩,⟨Z2233,Z5464,Z2233,Z2233⟩,⟨Z2916,Z6804,Z2916,Z2916⟩⟩,⟨⟨Z666,Z4219,Z7641,Z666⟩,⟨(R u65 Z1695 65),Z4947,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R (R Z5716 u63 63) u127 127),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨(R Z3119 u92 92),Z6925,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3550,Z7154,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z974 20),Z4570,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1925,Z5230,Z1925,Z1925⟩,⟨Z2642,Z5845,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z363 71),Z3784,(R Z7305 u80 80),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R (R Z4720 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2080,Z5369,Z2080,Z2080⟩,⟨(R u62 Z2781 62),Z6442,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z546,Z4024,Z7496,Z546⟩,⟨(R u28 (R u20 Z1408 20) 28),Z4862,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2254,Z5494,Z2254,Z2254⟩,⟨(R u57 Z2939 57),Z6836,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4256,Z7715,(R u7 Z713 7)⟩,⟨Z1743,Z4974,Z1743,Z1743⟩,⟨Z2454,(R (R Z5742 u63 63) u127 127),Z2454,Z2454⟩,⟨(R u126 Z3201 126),(R Z6945 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3613,(R Z7199 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 (R u20 Z990 20) 28),Z4602,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1972,Z5274,Z1972,Z1972⟩,⟨Z2663,(R (R Z5862 u63 63) u127 127),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z428 65),Z3829,Z7372,(R u65 Z428 65)⟩,⟨(R u57 Z1251 57),Z4745,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2159,(R (R Z5389 u63 63) u127 127),Z2159,Z2159⟩,⟨(R u126 Z2818 126),(R Z6733 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z564,Z4055,Z7577,Z564⟩,⟨(R (R Z1495 u94 94) u125 125),Z4887,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u100 Z2282 100),Z5546,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u121 Z2961 121),Z6879,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z771,Z4306,Z7802,Z771⟩,⟨(R u100 Z1794 100),Z5017,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2507,Z5768,Z2507,Z2507⟩,⟨Z3335,Z6985,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3424,Z7039,(R u1 Z13 1)⟩,⟨Z864,Z4384,Z7831,Z864⟩,⟨(R u100 Z1859 100),Z5051,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2579,(R (R Z5788 u63 63) u127 127),Z2579,Z2579⟩⟩,⟨⟨(R u7 Z305 7),Z3689,Z7264,(R u7 Z305 7)⟩,⟨Z1087,(R (R Z4671 u63 63) u127 127),Z1087,Z1087⟩,⟨(R u71 Z2016 71),Z5307,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u100 Z2700 100),Z6029,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z482,Z3877,(R Z7421 u80 80),Z482⟩,⟨(R Z1339 u94 94),Z4792,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2212,(R (R Z5416 u63 63) u127 127),Z2212,Z2212⟩,⟨Z2897,(R Z6782 u80 80),Z2897,Z2897⟩⟩,⟨⟨(R u109 Z632 109),Z4116,Z7622,(R u109 Z632 109)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z4932,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5582,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R u121 Z3046 121),(R Z6902 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3472,Z7082,(R (R u65 Z34 65) u66 66)⟩,⟨(R u20 Z922 20),Z4543,Z7850,(R u20 Z922 20)⟩,⟨(R Z1897 u45 45),Z5208,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2613,Z5812,Z2613,Z2613⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z3756,Z7288,(R (R u71 Z333 71) u87 87)⟩,⟨Z1121,Z4704,Z1121,Z1121⟩,⟨Z2059,Z5330,Z2059,Z2059⟩,⟨Z2758,Z6150,Z2758,Z2758⟩⟩,⟨⟨Z523,Z3988,(R Z7474 u80 80),Z523⟩,⟨(R Z1388 u92 92),Z4820,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2237,Z5470,Z2237,Z2237⟩,⟨Z2922,Z6809,Z2922,Z2922⟩⟩,⟨⟨Z676,Z4231,Z7671,Z676⟩,⟨(R u65 Z1703 65),(R (R Z4951 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2391 126),Z5722,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6931,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3569,Z7165,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 (R u20 Z978 20) 28),Z4578,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z1937,Z5258,Z1937,Z1937⟩,⟨Z2646,(R (R Z5849 u63 63) u127 127),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z370 71),Z3797,Z7332,(R u71 Z370 71)⟩,⟨Z1182,(R (R Z4727 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5373,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u62 Z2789 62),Z6695,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z550,Z4030,Z7500,Z550⟩,⟨(R (R u28 Z1417 28) u32 32),Z4866,(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨(R Z2267 u36 36),Z5500,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u57 Z2944 57),Z6857,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4278,Z7721,(R u7 Z720 7)⟩,⟨(R u100 Z1750 100),(R (R Z4978 u63 63) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2472,(R (R Z5746 u63 63) u127 127),Z2472,Z2472⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),Z6955,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨Z247,Z3642,Z7213,Z247⟩,⟨Z1046,Z4611,Z1046,Z1046⟩,⟨Z1976,Z5283,Z1976,Z1976⟩,⟨Z2667,Z5866,Z2667,Z2667⟩⟩,⟨⟨Z440,Z3835,Z7379,Z440⟩,⟨(R u121 Z1271 121),(R (R Z4750 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2169,Z5400,Z2169,Z2169⟩,⟨Z2832,Z6744,Z2832,Z2832⟩⟩,⟨⟨Z576,Z4060,Z7584,Z576⟩,⟨(R Z1499 u125 125),Z4892,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u100 Z2286 100),(R (R Z5550 u63 63) u127 127),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z2965,Z6884,Z2965,Z2965⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4311 u63 63) u127 127),Z7809,(R Z783 u32 32)⟩,⟨Z1805,Z5022,Z1805,Z1805⟩,⟨(R u57 Z2521 57),Z5772,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3355,Z7014,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3441,Z7055,(R u1 Z17 1)⟩,⟨(R u20 Z880 20),Z4408,Z7835,(R u20 Z880 20)⟩,⟨(R u100 Z1863 100),(R (R Z5055 u63 63) u127 127),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2585,Z5800,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z314 7),Z3694,Z7270,(R u7 Z314 7)⟩,⟨Z1098,Z4680,Z1098,Z1098⟩,⟨(R u71 Z2022 71),(R (R Z5311 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u100 Z2709 100),Z6050,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R Z490 u66 66),Z3895,(R Z7437 u80 80),(R Z490 u66 66)⟩,⟨(R u28 Z1344 28),Z4797,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2222,Z5425,Z2222,Z2222⟩,⟨(R Z2904 u64 64),(R Z6791 u80 80),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u109 Z644 109),Z4190,Z7626,(R u109 Z644 109)⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R (R Z4936 u63 63) u127 127),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,⟨(R u62 Z2362 62),(R (R Z5586 u63 63) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u121 Z3059 121),Z6910,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3509,Z7092,(R u1 Z39 1)⟩,⟨Z958,(R (R Z4551 u63 63) u127 127),Z958,Z958⟩,⟨Z1903,Z5216,Z1903,Z1903⟩,⟨Z2625,(R (R Z5816 u63 63) u127 127),Z2625,Z2625⟩⟩,⟨⟨(R u7 Z337 7),Z3762,(R Z7294 u80 80),(R u7 Z337 7)⟩,⟨(R Z1127 u94 94),Z4710,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2067 100),Z5335,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2767 u125 125),Z6271,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z531,Z4007,(R Z7481 u80 80),Z531⟩,⟨(R Z1392 u92 92),Z4853,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2241,Z5476,Z2241,Z2241⟩,⟨Z2926,Z6814,Z2926,Z2926⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4240,Z7678,(R (R Z699 u80 80) u94 94)⟩,⟨Z1720,Z4959,Z1720,Z1720⟩,⟨(R Z2423 u45 45),Z5733,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨(R u62 Z3183 62),(R Z6935 u80 80),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3591,Z7172,(R Z163 u36 36)⟩,⟨(R u20 Z982 20),Z4583,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1949,Z5265,Z1949,Z1949⟩,⟨Z2652,Z5854,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z392 1),Z3806,Z7338,(R u1 Z392 1)⟩,⟨(R u96 Z1223 96),(R (R Z4731 u63 63) u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2123 121),Z5378,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z2803 126),(R Z6716 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u28 Z554 28),Z4038,Z7510,(R u28 Z554 28)⟩,⟨Z1464,Z4871,Z1464,Z1464⟩,⟨Z2272,(R (R Z5507 u63 63) u127 127),Z2272,Z2272⟩,⟨(R u57 Z2948 57),Z6866,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4292,Z7727,(R u71 Z742 71)⟩,⟨Z1765,Z5008,Z1765,Z1765⟩,⟨Z2482,Z5750,Z2482,Z2482⟩,⟨(R u126 Z3304 126),Z6965,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨Z269,Z3649,Z7220,Z269⟩,⟨Z1058,(R (R Z4618 u63 63) u127 127),Z1058,Z1058⟩,⟨(R u7 Z1986 7),Z5294,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u20 Z2673 20),(R (R Z5870 u63 63) u127 127),(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z456,Z3854,Z7387,Z456⟩,⟨(R u121 Z1279 121),Z4773,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2183,Z5404,Z2183,Z2183⟩,⟨Z2854,Z6753,Z2854,Z2854⟩⟩,⟨⟨(R Z594 u80 80),Z4079,Z7598,(R Z594 u80 80)⟩,⟨(R u62 Z1518 62),Z4898,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u109 Z2323 109),(R (R Z5558 u63 63) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6888,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z817 1),Z4334,Z7817,(R u1 Z817 1)⟩,⟨(R u100 Z1847 100),Z5037,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u121 Z2541 121),Z5776,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3375,Z7021,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3449,Z7065,(R u65 Z26 65)⟩,⟨Z899,(R (R Z4420 u63 63) u127 127),Z7842,Z899⟩,⟨(R u100 Z1867 100),Z5198,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2599,Z5804,Z2599,Z2599⟩⟩,⟨⟨(R u71 Z319 71),Z3710,Z7275,(R u71 Z319 71)⟩,⟨Z1103,Z4686,Z1103,Z1103⟩,⟨Z2038,Z5320,Z2038,Z2038⟩,⟨Z2735,Z6079,Z2735,Z2735⟩⟩,⟨⟨Z503,Z3939,(R Z7442 u80 80),Z503⟩,⟨Z1358,Z4803,Z1358,Z1358⟩,⟨Z2226,Z5458,Z2226,Z2226⟩,⟨Z2911,Z6800,Z2911,Z2911⟩⟩,⟨⟨Z654,Z4211,Z7630,Z654⟩,⟨(R u1 Z1672 1),Z4942,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2368 62),Z5712,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u28 Z3091 28),Z6918,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3530,Z7126,(R u1 Z44 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z4563,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u109 Z1911 109),(R (R Z5221 u63 63) u127 127),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2634,Z5841,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z342 7),Z3778,(R Z7300 u80 80),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),Z4715,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,(R (R Z5339 u63 63) u127 127),Z2071,Z2071⟩,⟨Z2772,Z6395,Z2772,Z2772⟩⟩,⟨⟨Z541,Z4012,(R Z7488 u80 80),Z541⟩,⟨(R u28 Z1398 28),Z4857,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2246,Z5488,Z2246,Z2246⟩,⟨Z2930,Z6818,Z2930,Z2930⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4247,Z7703,(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1735 u36 36),(R (R Z4965 u63 63) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u109 Z2431 109),(R (R Z5737 u63 63) u127 127),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨(R u62 Z3192 62),(R Z6940 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3596,(R Z7189 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z986 20),(R (R Z4588 u63 63) u127 127),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1953,Z5270,Z1953,Z1953⟩,⟨Z2658,Z5858,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z421 65),Z3824,Z7348,(R u65 Z421 65)⟩,⟨Z1235,Z4737,Z1235,Z1235⟩,⟨Z2136,Z5383,Z2136,Z2136⟩,⟨(R u126 Z2812 126),Z6726,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z559,Z4044,Z7562,Z559⟩,⟨Z1484,Z4883,Z1484,Z1484⟩,⟨(R u100 Z2277 100),(R (R Z5541 u63 63) u127 127),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u121 Z2953 121),Z6872,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4299,Z7780,(R u71 Z749 71)⟩,⟨(R Z1790 u36 36),Z5012,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2503 u80 80),Z5757,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3319,Z6976,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z288,Z3665,Z7226,Z288⟩,⟨(R Z1073 u87 87),Z4654,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u7 Z1993 7),Z5299,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u20 Z2681 20),Z5954,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z467,Z3862,Z7391,Z467⟩,⟨(R u28 Z1291 28),Z4778,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2188,Z5408,Z2188,Z2188⟩,⟨(R Z2874 u87 87),Z6761,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4086,Z7608,(R (R Z598 u80 80) u92 92)⟩,⟨(R Z1574 u32 32),(R (R Z4902 u63 63) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u109 Z2330 109),Z5569,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6893,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4352,Z7822,(R u65 Z845 65)⟩,⟨(R u100 Z1851 100),Z5042,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2548 121),Z5780,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3384,Z7027,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3413,Z7033,(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R Z4367 u63 63) u127 127),Z7828,(R u65 Z854 65)⟩,⟨(R u100 Z1856 100),Z5048,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2572,(R (R Z5785 u63 63) u127 127),Z2572,Z2572⟩⟩,⟨⟨(R Z296 u66 66),Z3675,Z7261,(R Z296 u66 66)⟩,⟨Z1078,Z4667,Z1078,Z1078⟩,⟨(R u71 Z2010 71),Z5304,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u100 Z2695 100),Z5979,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z476,Z3874,(R Z7399 u80 80),Z476⟩,⟨Z1322,Z4784,Z1322,Z1322⟩,⟨Z2200,Z5413,Z2200,Z2200⟩,⟨Z2884,Z6777,Z2884,Z2884⟩⟩,⟨⟨Z628,Z4107,Z7616,Z628⟩,⟨Z1591,Z4927,Z1591,Z1591⟩,⟨(R (R u109 Z2342 109) u125 125),Z5579,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨(R u57 Z3032 57),Z6898,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3469,(R Z7075 u80 80),(R u65 Z31 65)⟩,⟨(R Z915 u66 66),Z4536,Z7847,(R Z915 u66 66)⟩,⟨(R Z1893 u45 45),Z5204,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2610,Z5809,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z327 71),Z3729,Z7285,(R u71 Z327 71)⟩,⟨Z1114,(R (R Z4692 u63 63) u127 127),Z1114,Z1114⟩,⟨(R Z2055 u36 36),Z5325,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2746,Z6134,Z2746,Z2746⟩⟩,⟨⟨Z518,Z3982,(R Z7469 u80 80),Z518⟩,⟨Z1385,Z4811,Z1385,Z1385⟩,⟨Z2234,Z5466,Z2234,Z2234⟩,⟨Z2917,Z6805,Z2917,Z2917⟩⟩,⟨⟨Z667,Z4220,Z7660,Z667⟩,⟨(R u65 Z1698 65),Z4948,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2386 126),Z5718,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R Z3120 u92 92),Z6926,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3564,Z7156,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 (R u20 Z975 20) 28),Z4574,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z1926,Z5232,Z1926,Z1926⟩,⟨Z2643,(R (R Z5846 u63 63) u127 127),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z364 71),Z3786,(R Z7306 u80 80),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),Z4723,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z5370,Z2083,Z2083⟩,⟨(R u62 Z2783 62),Z6443,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z547,Z4026,Z7497,Z547⟩,⟨(R u28 (R u20 Z1409 20) 28),Z4863,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2255,Z5495,Z2255,Z2255⟩,⟨(R u57 Z2940 57),Z6837,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4259,Z7716,(R u7 Z714 7)⟩,⟨Z1744,Z4975,Z1744,Z1744⟩,⟨Z2459,Z5743,Z2459,Z2459⟩,⟨(R u126 Z3202 126),Z6947,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3620,(R Z7200 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z993 20),Z4604,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1973,Z5275,Z1973,Z1973⟩,⟨Z2664,Z5863,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z430 65),Z3830,Z7376,(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),Z4746,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2161,Z5397,Z2161,Z2161⟩,⟨Z2821,Z6734,Z2821,Z2821⟩⟩,⟨⟨(R u28 Z565 28),Z4056,Z7581,(R u28 Z565 28)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z4888 u63 63) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u100 Z2283 100),Z5547,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u121 Z2962 121),Z6880,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z773,Z4308,Z7804,Z773⟩,⟨(R u100 Z1796 100),Z5018,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 Z2509 57),Z5769,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3337,Z6986,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3425,Z7049,(R u1 Z14 1)⟩,⟨(R u20 Z875 20),Z4388,Z7832,(R u20 Z875 20)⟩,⟨(R u100 Z1860 100),Z5052,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2581,Z5796,Z2581,Z2581⟩⟩,⟨⟨(R u7 Z306 7),Z3690,Z7265,(R u7 Z306 7)⟩,⟨Z1088,Z4674,Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z5308,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2703,Z6030,Z2703,Z2703⟩⟩,⟨⟨Z485,Z3878,(R Z7422 u80 80),Z485⟩,⟨(R (R Z1340 u92 92) u94 94),Z4793,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2216,(R (R Z5417 u63 63) u127 127),Z2216,Z2216⟩,⟨(R Z2899 u64 64),(R Z6788 u80 80),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u109 Z635 109),(R (R Z4118 u63 63) u127 127),Z7623,(R u109 Z635 109)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z4933,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R Z5583 u63 63) u127 127),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R u121 Z3047 121),Z6903,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,Z7084,(R u1 Z36 1)⟩,⟨(R u20 Z924 20),Z4546,Z7851,(R u20 Z924 20)⟩,⟨(R u109 Z1899 109),Z5211,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2619,(R (R Z5813 u63 63) u127 127),Z2619,Z2619⟩⟩,⟨⟨Z334,Z3757,Z7290,Z334⟩,⟨(R Z1123 u94 94),(R (R Z4706 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2061 100),Z5331,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2761,Z6158,Z2761,Z2761⟩⟩,⟨⟨Z525,Z3990,(R Z7477 u80 80),Z525⟩,⟨(R Z1389 u92 92),Z4824,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2238,Z5471,Z2238,Z2238⟩,⟨Z2923,Z6811,Z2923,Z2923⟩⟩,⟨⟨Z677,Z4232,Z7672,Z677⟩,⟨(R u65 Z1704 65),Z4952,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2393 126),Z5723,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6932 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3570,Z7167,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 (R u20 Z979 20) 28),Z4579,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z1942,Z5261,Z1942,Z1942⟩,⟨Z2648,Z5850,Z2648,Z2648⟩⟩,⟨⟨(R Z386 u80 80),Z3801,Z7335,(R Z386 u80 80)⟩,⟨(R u20 Z1195 20),(R (R Z4728 u63 63) u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2117 121),Z5375,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z2790 62),Z6697,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z551,Z4034,Z7506,Z551⟩,⟨Z1447,(R (R Z4867 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2269,(R (R Z5502 u63 63) u127 127),Z2269,Z2269⟩,⟨(R u57 Z2945 57),Z6858,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4286,Z7723,(R u7 Z722 7)⟩,⟨(R u100 Z1752 100),Z5002,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2475 u64 64),Z5747,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R u126 Z3301 126),Z6957,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨Z263,Z3644,Z7214,Z263⟩,⟨Z1047,Z4612,Z1047,Z1047⟩,⟨Z1977,(R (R Z5284 u63 63) u127 127),Z1977,Z1977⟩,⟨Z2668,(R (R Z5867 u63 63) u127 127),Z2668,Z2668⟩⟩,⟨⟨Z450,Z3837,Z7381,Z450⟩,⟨(R u121 Z1274 121),Z4768,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2175,Z5401,Z2175,Z2175⟩,⟨Z2848,Z6746,Z2848,Z2848⟩⟩,⟨⟨Z581,Z4062,Z7585,Z581⟩,⟨(R u62 Z1507 62),(R (R Z4893 u63 63) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2287,Z5552,Z2287,Z2287⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6885,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4312 u63 63) u127 127),Z7811,(R Z784 u32 32)⟩,⟨Z1817,Z5027,Z1817,Z1817⟩,⟨(R u57 Z2522 57),(R (R Z5773 u63 63) u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3359,Z7016,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3443,Z7056,(R u1 Z18 1)⟩,⟨Z882,Z4411,Z7836,Z882⟩,⟨(R u100 Z1864 100),(R (R Z5056 u63 63) u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2586,(R (R Z5801 u63 63) u127 127),Z2586,Z2586⟩⟩,⟨⟨(R u7 Z316 7),Z3696,Z7272,(R u7 Z316 7)⟩,⟨Z1100,Z4682,Z1100,Z1100⟩,⟨(R u71 Z2023 71),(R (R Z5312 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2714 u84 84),Z6055,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R Z491 u66 66),Z3899,(R Z7438 u80 80),(R Z491 u66 66)⟩,⟨(R u28 Z1346 28),(R (R Z4798 u63 63) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2223,(R (R Z5430 u63 63) u127 127),Z2223,Z2223⟩,⟨Z2907,Z6793,Z2907,Z2907⟩⟩,⟨⟨Z646,Z4192,Z7627,Z646⟩,⟨Z1659,Z4937,Z1659,Z1659⟩,⟨(R u62 Z2364 62),Z5708,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u121 Z3060 121),Z6911,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,Z7103,(R u1 Z40 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z4554,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u109 Z1905 109),Z5218,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2629,Z5838,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z338 7),Z3763,(R Z7295 u80 80),(R u7 Z338 7)⟩,⟨(R Z1128 u94 94),Z4711,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2068 100),Z5336,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z2769 u125 125),Z6379,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z535,Z4008,(R Z7482 u80 80),Z535⟩,⟨Z1393,Z4854,Z1393,Z1393⟩,⟨Z2242,Z5478,Z2242,Z2242⟩,⟨Z2927,Z6815,Z2927,Z2927⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4243,Z7680,(R (R Z701 u80 80) u94 94)⟩,⟨Z1729,Z4960,Z1729,Z1729⟩,⟨(R Z2426 u63 63),Z5734,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨(R u62 Z3189 62),(R Z6937 u80 80),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3593,Z7183,(R u100 Z185 100)⟩,⟨(R u20 Z983 20),Z4584,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1950,Z5266,Z1950,Z1950⟩,⟨Z2655,Z5855,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z398 1),Z3808,Z7339,(R u1 Z398 1)⟩,⟨Z1224,(R (R Z4732 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u121 Z2125 121),Z5379,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z2806 126),Z6718,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z555,Z4039,Z7516,Z555⟩,⟨Z1469,Z4873,Z1469,Z1469⟩,⟨(R u100 Z2273 100),(R (R Z5508 u63 63) u127 127),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z2949 121),Z6867,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4294,Z7728,(R u71 Z745 71)⟩,⟨(R Z1787 u36 36),Z5009,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2485,(R (R Z5752 u63 63) u127 127),Z2485,Z2485⟩,⟨(R u126 (R u96 Z3305 96) 126),Z6969,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩⟩,⟨⟨⟨Z270,Z3651,Z7223,Z270⟩,⟨Z1067,(R (R Z4619 u63 63) u127 127),Z1067,Z1067⟩,⟨(R u7 Z1987 7),Z5295,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u20 Z2675 20),(R (R Z5871 u63 63) u127 127),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z459,Z3859,Z7388,Z459⟩,⟨(R u121 Z1280 121),Z4774,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2185,Z5405,Z2185,Z2185⟩,⟨Z2857,Z6758,Z2857,Z2857⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4080,Z7601,(R (R Z595 u80 80) u92 92)⟩,⟨(R u62 Z1519 62),Z4899,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u109 Z2325 109),Z5566,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6889,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4342,Z7818,(R u1 Z823 1)⟩,⟨(R u100 Z1848 100),Z5039,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2542 121),Z5777,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3376,Z7023,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,(R Z7068 u80 80),(R u65 Z27 65)⟩,⟨Z908,Z4515,Z7843,Z908⟩,⟨(R u100 Z1868 100),Z5199,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2602,Z5805,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z320 71),Z3712,Z7276,(R u71 Z320 71)⟩,⟨Z1105,Z4687,Z1105,Z1105⟩,⟨Z2044,Z5321,Z2044,Z2044⟩,⟨Z2740,Z6082,Z2740,Z2740⟩⟩,⟨⟨Z506,Z3947,(R Z7443 u80 80),Z506⟩,⟨Z1378,Z4804,Z1378,Z1378⟩,⟨Z2228,Z5461,Z2228,Z2228⟩,⟨Z2912,Z6801,Z2912,Z2912⟩⟩,⟨⟨Z657,Z4212,Z7631,Z657⟩,⟨(R u65 Z1689 65),Z4943,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5713,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨(R Z3092 u64 64),Z6919,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,Z7141,(R u1 Z45 1)⟩,⟨(R u20 Z971 20),Z4564,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u109 Z1914 109),Z5225,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2635,(R (R Z5842 u63 63) u127 127),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z343 7),Z3780,(R Z7302 u80 80),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),Z4716,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2073 100),Z5363,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u62 Z2774 62),Z6435,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z543,Z4014,Z7490,Z543⟩,⟨(R u28 (R u20 Z1402 20) 28),(R (R Z4858 u63 63) u127 127),(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2248,Z5490,Z2248,Z2248⟩,⟨(R u57 Z2933 57),Z6827,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z705,Z4248,Z7707,Z705⟩,⟨(R u100 Z1739 100),Z4969,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u109 Z2438 109),Z5739,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨(R u62 Z3193 62),(R Z6941 u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3606,(R Z7195 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 (R u20 Z987 20) 28),Z4594,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z1956,Z5271,Z1956,Z1956⟩,⟨Z2660,(R (R Z5859 u63 63) u127 127),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z422 65),Z3826,Z7349,(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z4740,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2141,Z5384,Z2141,Z2141⟩,⟨(R u126 Z2813 126),Z6729,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4046 u63 63) u127 127),Z7563,(R u28 Z560 28)⟩,⟨Z1485,Z4884,Z1485,Z1485⟩,⟨Z2278,Z5542,Z2278,Z2278⟩,⟨(R u121 Z2955 121),Z6875,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4300,Z7789,(R u71 Z751 71)⟩,⟨Z1791,Z5014,Z1791,Z1791⟩,⟨(R Z2504 u80 80),Z5758,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3321,Z6977,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z289,Z3670,Z7236,Z289⟩,⟨Z1074,Z4658,Z1074,Z1074⟩,⟨(R u7 Z1995 7),Z5300,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u20 Z2684 20),Z5958,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z469,Z3863,Z7392,Z469⟩,⟨(R u28 Z1299 28),Z4780,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2189,Z5409,Z2189,Z2189⟩,⟨(R (R Z2875 u87 87) u127 127),Z6762,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨Z599,Z4094,Z7610,Z599⟩,⟨(R Z1579 u63 63),(R (R Z4903 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u109 Z2332 109),Z5570,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3018,Z6894,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z847 65),Z4354,Z7823,(R u65 Z847 65)⟩,⟨(R u100 Z1852 100),Z5043,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u121 Z2550 121),Z5781,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3385,Z7028,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3415,Z7036,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R Z4368 u63 63) u127 127),Z7829,(R u65 Z856 65)⟩,⟨(R u100 Z1857 100),Z5049,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2573,Z5786,Z2573,Z2573⟩⟩,⟨⟨Z297,Z3677,Z7262,Z297⟩,⟨Z1079,Z4668,Z1079,Z1079⟩,⟨(R u71 Z2012 71),Z5305,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2697,Z5994,Z2697,Z2697⟩⟩,⟨⟨Z478,Z3875,(R Z7412 u80 80),Z478⟩,⟨(R (R Z1336 u92 92) u94 94),Z4789,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2207,(R (R Z5414 u63 63) u127 127),Z2207,Z2207⟩,⟨Z2885,(R Z6779 u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u109 Z629 109),Z4111,Z7617,(R u109 Z629 109)⟩,⟨(R (R Z1605 u87 87) u127 127),Z4930,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R u109 Z2344 109) u125 125),(R (R Z5580 u63 63) u127 127),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R u57 Z3033 57),Z6899,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3470,(R Z7078 u80 80),(R u65 Z32 65)⟩,⟨(R (R Z916 u66 66) u84 84),Z4539,Z7848,(R (R Z916 u66 66) u84 84)⟩,⟨Z1894,Z5206,Z1894,Z1894⟩,⟨Z2611,(R (R Z5810 u63 63) u127 127),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z329 71),Z3732,Z7286,(R u71 Z329 71)⟩,⟨Z1115,Z4696,Z1115,Z1115⟩,⟨(R Z2056 u36 36),(R (R Z5326 u63 63) u127 127),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2755,Z6138,Z2755,Z2755⟩⟩,⟨⟨Z519,Z3983,(R Z7472 u80 80),Z519⟩,⟨Z1386,(R (R Z4812 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2235,Z5467,Z2235,Z2235⟩,⟨Z2920,Z6806,Z2920,Z2920⟩⟩,⟨⟨Z669,Z4227,Z7668,Z669⟩,⟨(R u65 Z1700 65),Z4949,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2388 126),Z5719,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R Z3121 u92 92),Z6927,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3566,Z7158,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z976 20),Z4575,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1928,Z5233,Z1928,Z1928⟩,⟨Z2644,Z5847,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z366 71),Z3787,Z7308,(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z4724,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z5371,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z2786 62),Z6471,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z548,Z4027,Z7498,Z548⟩,⟨(R u28 Z1410 28),Z4864,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2258,Z5496,Z2258,Z2258⟩,⟨(R u57 Z2942 57),Z6850,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4260,Z7717,(R u7 Z716 7)⟩,⟨Z1746,Z4976,Z1746,Z1746⟩,⟨Z2461,Z5744,Z2461,Z2461⟩,⟨(R u126 Z3204 126),Z6951,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3632,(R Z7201 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,Z4608,Z1023,Z1023⟩,⟨Z1974,(R (R Z5276 u63 63) u127 127),Z1974,Z1974⟩,⟨Z2665,Z5864,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z431 65),Z3831,Z7377,(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),Z4747,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2162,Z5398,Z2162,Z2162⟩,⟨Z2825,Z6735,Z2825,Z2825⟩⟩,⟨⟨(R u28 Z566 28),Z4058,Z7582,(R u28 Z566 28)⟩,⟨(R (R Z1497 u94 94) u125 125),Z4889,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2284,Z5548,Z2284,Z2284⟩,⟨(R u121 Z2963 121),Z6881,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4309 u63 63) u127 127),Z7807,(R Z779 u32 32)⟩,⟨(R u100 Z1797 100),Z5019,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 Z2512 57),Z5770,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3351,Z6987,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3427,Z7051,(R u1 Z15 1)⟩,⟨(R u20 Z877 20),Z4399,Z7833,(R u20 Z877 20)⟩,⟨(R u100 Z1861 100),(R (R Z5053 u63 63) u127 127),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2582,Z5798,Z2582,Z2582⟩⟩,⟨⟨(R u7 Z309 7),Z3691,Z7266,(R u7 Z309 7)⟩,⟨Z1090,Z4678,Z1090,Z1090⟩,⟨(R u71 Z2019 71),(R (R Z5309 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u100 Z2704 100),Z6031,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R Z487 u66 66),Z3879,(R Z7428 u80 80),(R Z487 u66 66)⟩,⟨Z1341,Z4795,Z1341,Z1341⟩,⟨Z2217,Z5421,Z2217,Z2217⟩,⟨(R Z2900 u64 64),(R Z6789 u80 80),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4119 u63 63) u127 127),Z7624,(R u109 Z638 109)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),Z4934,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,⟨Z2348,Z5584,Z2348,Z2348⟩,⟨(R u121 Z3048 121),Z6905,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,Z7088,(R u1 Z37 1)⟩,⟨(R u20 Z926 20),Z4547,Z7852,(R u20 Z926 20)⟩,⟨Z1900,Z5212,Z1900,Z1900⟩,⟨Z2620,Z5814,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z335 7),Z3759,Z7292,(R u7 Z335 7)⟩,⟨(R Z1124 u94 94),(R (R Z4707 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2062 100),Z5333,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2764,Z6183,Z2764,Z2764⟩⟩,⟨⟨Z526,Z3992,(R Z7478 u80 80),Z526⟩,⟨(R Z1390 u92 92),(R (R Z4825 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2239,(R (R Z5472 u63 63) u127 127),Z2239,Z2239⟩,⟨Z2924,Z6812,Z2924,Z2924⟩⟩,⟨⟨Z678,Z4236,Z7673,Z678⟩,⟨Z1706,Z4955,Z1706,Z1706⟩,⟨(R u126 Z2394 126),(R (R Z5724 u63 63) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u62 Z3181 62),(R Z6933 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3585,Z7168,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z980 20),Z4580,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1945,Z5262,Z1945,Z1945⟩,⟨Z2649,(R (R Z5851 u63 63) u127 127),Z2649,Z2649⟩⟩,⟨⟨Z387,Z3803,Z7336,Z387⟩,⟨(R Z1206 u32 32),(R (R Z4729 u63 63) u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2119 121),Z5376,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z2792 62),Z6713,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u28 Z552 28),Z4035,Z7507,(R u28 Z552 28)⟩,⟨Z1455,Z4869,Z1455,Z1455⟩,⟨(R u100 Z2270 100),(R (R Z5505 u63 63) u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u57 Z2946 57),Z6864,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4290,Z7725,(R u7 Z723 7)⟩,⟨Z1755,Z5005,Z1755,Z1755⟩,⟨(R Z2477 u64 64),Z5748,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R u126 Z3302 126),Z6959,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨Z267,Z3645,Z7216,Z267⟩,⟨Z1054,Z4614,Z1054,Z1054⟩,⟨(R u7 Z1981 7),Z5292,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u20 Z2670 20),(R (R Z5868 u63 63) u127 127),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z452,Z3839,Z7382,Z452⟩,⟨(R u121 Z1276 121),Z4769,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,(R (R Z5402 u63 63) u127 127),Z2177,Z2177⟩,⟨(R Z2851 u63 63),(R Z6749 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z587,Z4067,Z7586,Z587⟩,⟨(R u62 Z1509 62),Z4895,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u100 Z2288 100),Z5553,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6886 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z811,Z4326,Z7813,Z811⟩,⟨(R u100 Z1845 100),(R (R Z5028 u63 63) u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2535 121),Z5774,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3372,Z7017,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3445,Z7059,(R u65 Z24 65)⟩,⟨Z895,Z4416,Z7838,Z895⟩,⟨(R u100 Z1865 100),Z5194,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2590,Z5802,Z2590,Z2590⟩⟩,⟨⟨(R u7 Z317 7),Z3707,Z7273,(R u7 Z317 7)⟩,⟨Z1101,Z4683,Z1101,Z1101⟩,⟨Z2024,Z5317,Z2024,Z2024⟩,⟨Z2719,Z6066,Z2719,Z2719⟩⟩,⟨⟨(R Z492 u66 66),Z3911,(R Z7439 u80 80),(R Z492 u66 66)⟩,⟨(R u28 Z1347 28),Z4799,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2224,Z5454,Z2224,Z2224⟩,⟨Z2908,Z6795,Z2908,Z2908⟩⟩,⟨⟨Z652,Z4199,Z7628,Z652⟩,⟨(R u1 Z1663 1),Z4938,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2365 62),Z5710,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R Z3069 u127 127),Z6912,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3527,Z7105,(R u1 Z41 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z4556,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u109 Z1908 109),Z5219,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2632,Z5839,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z339 7),Z3775,(R Z7296 u80 80),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),Z4712,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2069 100),Z5337,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z2770 u125 125),Z6387,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z538,Z4010,(R Z7484 u80 80),Z538⟩,⟨(R u28 (R u20 Z1396 20) 28),Z4855,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2243,Z5479,Z2243,Z2243⟩,⟨Z2928,Z6816,Z2928,Z2928⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4244,Z7683,(R (R Z702 u80 80) u94 94)⟩,⟨Z1732,Z4962,Z1732,Z1732⟩,⟨(R u109 Z2428 109),Z5735,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R u62 Z3190 62),(R Z6938 u80 80),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3594,Z7186,(R (R Z188 u66 66) u84 84)⟩,⟨(R u28 (R u20 Z984 20) 28),(R (R Z4586 u63 63) u127 127),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1951,(R (R Z5267 u63 63) u127 127),Z1951,Z1951⟩,⟨Z2656,(R (R Z5856 u63 63) u127 127),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z415 65),Z3809,Z7341,(R u65 Z415 65)⟩,⟨(R u96 Z1228 96),Z4734,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5380,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u126 Z2807 126),Z6723,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u28 Z556 28),Z4040,Z7518,(R u28 Z556 28)⟩,⟨Z1471,Z4874,Z1471,Z1471⟩,⟨Z2274,Z5532,Z2274,Z2274⟩,⟨(R u121 Z2951 121),Z6868,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4296,Z7729,(R u71 Z746 71)⟩,⟨(R Z1788 u36 36),Z5010,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2501,Z5754,Z2501,Z2501⟩,⟨(R u126 (R u96 Z3306 96) 126),Z6970,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩,⟨⟨⟨Z271,Z3661,Z7224,Z271⟩,⟨(R Z1070 u87 87),Z4650,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u7 Z1990 7),Z5296,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2677,(R (R Z5872 u63 63) u127 127),Z2677,Z2677⟩⟩,⟨⟨Z460,Z3860,Z7389,Z460⟩,⟨Z1282,Z4775,Z1282,Z1282⟩,⟨Z2186,Z5406,Z2186,Z2186⟩,⟨Z2863,Z6759,Z2863,Z2863⟩⟩,⟨⟨(R Z596 u92 92),Z4082,Z7602,(R Z596 u92 92)⟩,⟨(R u62 Z1520 62),(R (R Z4900 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u109 Z2326 109),Z5567,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6890,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4346,Z7820,(R u65 Z840 65)⟩,⟨(R u100 Z1849 100),Z5040,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2544 121),(R (R Z5778 u63 63) u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3380,Z7025,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3454,(R Z7069 u80 80),(R u65 Z28 65)⟩,⟨(R (R Z911 u66 66) u84 84),Z4516,Z7844,(R (R Z911 u66 66) u84 84)⟩,⟨(R u100 Z1869 100),Z5201,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2605,(R (R Z5806 u63 63) u127 127),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z322 71),Z3713,Z7278,(R u71 Z322 71)⟩,⟨Z1108,Z4688,Z1108,Z1108⟩,⟨Z2046,Z5322,Z2046,Z2046⟩,⟨Z2741,Z6086,Z2741,Z2741⟩⟩,⟨⟨Z514,Z3958,(R Z7462 u80 80),Z514⟩,⟨Z1379,Z4806,Z1379,Z1379⟩,⟨Z2230,Z5462,Z2230,Z2230⟩,⟨Z2913,Z6802,Z2913,Z2913⟩⟩,⟨⟨Z660,Z4215,Z7632,Z660⟩,⟨(R u65 Z1692 65),Z4945,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z5714,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3105,Z6920,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z88,Z3533,Z7146,Z88⟩,⟨(R u28 (R u20 Z972 20) 28),Z4566,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1920,Z5228,Z1920,Z1920⟩,⟨Z2637,Z5843,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z344 7),Z3782,(R Z7303 u80 80),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),(R (R Z4718 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2074 100),Z5366,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u62 Z2777 62),Z6437,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z544,Z4022,Z7494,Z544⟩,⟨(R u28 (R u20 Z1403 20) 28),Z4859,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2249,Z5491,Z2249,Z2249⟩,⟨(R u57 Z2935 57),Z6833,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4251 u63 63) u127 127),Z7713,(R u7 Z707 7)⟩,⟨(R u100 Z1740 100),Z4972,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u109 Z2440 109),Z5740,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6942 u80 80),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3610,(R Z7197 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 (R u20 Z988 20) 28),Z4596,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1957,Z5272,Z1957,Z1957⟩,⟨Z2661,Z5860,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z424 65),Z3827,Z7351,(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z4742,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,Z5385,Z2145,Z2145⟩,⟨(R u126 Z2815 126),Z6731,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4047 u63 63) u127 127),Z7566,(R u28 Z562 28)⟩,⟨Z1487,Z4885,Z1487,Z1487⟩,⟨(R u100 Z2279 100),Z5544,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u121 Z2956 121),Z6876,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z754 u80 80),Z4302,Z7792,(R Z754 u80 80)⟩,⟨(R u100 Z1792 100),Z5015,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2505 u80 80),Z5759,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3326,Z6979,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z293,Z3671,Z7243,Z293⟩,⟨(R Z1075 u87 87),Z4659,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u7 Z1996 7),Z5301,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2687 u36 36),Z5962,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨Z470,Z3866,Z7393,Z470⟩,⟨(R u28 Z1302 28),Z4781,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2194,Z5410,Z2194,Z2194⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6764 u80 80),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z620,Z4095,Z7611,Z620⟩,⟨(R u96 Z1580 96),Z4921,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u109 Z2334 109),(R (R Z5571 u63 63) u127 127),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u57 Z3020 57),Z6895,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4358,Z7824,(R u65 Z849 65)⟩,⟨(R u100 Z1853 100),Z5044,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2551 121),(R (R Z5782 u63 63) u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3386,Z7029,Z3386,Z3386⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40252 ok40252)
