import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s40008 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359091) (lf 8191246158425383026700) (lf 57349)) (node (lf 11208532131) (lf 774702702281457688) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 981886979388424244) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 1103466580228128776) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 40134926082057) (lf 126452897726504) (lf 101165136805910) (lf 40134926082057)) (node (lf 24741897609229) (lf 9150503878454858579992) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175256455500821782538) (lf 864791190724673590) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8523817079) (lf 134701583630378) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 954863182198259723) (lf 828759099599880230) (lf 11879456909)) (node (lf 1466419) (lf 954868679756480552) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 8486511182484352008250) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326221) (lf 6272568599774962565128) (lf 3326221) (lf 3326221))) (node (node (lf 12416393365) (lf 981896874993221643) (lf 15570763864) (lf 12416393365)) (node (lf 846779546229620890) (lf 7822257251347178405932) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 120410684874907) (lf 1008916276150272072) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473723) (lf 127552476348424) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204357) (lf 3408255) (lf 6125057704176870785044) (lf 1204357)) (node (lf 55528088969221) (lf 918817891967991832) (lf 55528088969221) (lf 55528088969221)) (node (lf 918844288368394372) (lf 954873077803057204) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906660523) (lf 1103472078054785036) (lf 15906660523) (lf 15906660523))) (node (node (lf 614411) (lf 954857688062918700) (lf 6494019610548032061466) (lf 614411)) (node (lf 130303739076749) (lf 83571340247064) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448837) (lf 8265096208204882935862) (lf 5436448837) (lf 5436448837)) (node (lf 25233924184) (lf 134705074077790) (lf 25233924184) (lf 25233924184))) (node (node (lf 14161191059) (lf 918836583665713163) (lf 7674737338654227218470) (lf 14161191059)) (node (lf 30239992635415) (lf 981896874993221672) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916691) (lf 900825487046672448) (lf 14295916691) (lf 14295916691)) (node (lf 3326231) (lf 6125057697579801018376) (lf 3326231) (lf 3326231))) (node (node (lf 8043618172539877081226) (lf 1117009264881107028) (lf 127556502880324) (lf 8043618172539877081226)) (node (lf 69823216672799) (lf 7822320301741961707564) (lf 69823216672799) (lf 69823216672799)) (node (lf 12913288357932668928030) (lf 981896877409255500) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211591) (lf 8781316788803793485836) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 864774695634010123) (lf 7674737328758622568468) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 819738703521300504) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486430125394151096454) (lf 116554944118836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735119) (lf 134705744871444) (lf 8523735119) (lf 8523735119))) (node (node (lf 13758734477) (lf 105557411659787) (lf 1044926384021225508) (lf 13758734477)) (node (lf 7449468967) (lf 100059182432296) (lf 7449468967) (lf 7449468967)) (node (lf 1062963875027697804) (lf 7379562422871689527354) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1720444884563640414) (lf 1103496271471706186) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 117108257235091) (lf 900825487919087680) (lf 855785096081817648) (lf 117108257235091)) (node (lf 135802505322663) (lf 119855223881768) (lf 135802505322663) (lf 135802505322663)) (node (lf 134154714382484) (lf 8486484164185122619456) (lf 134154714382484) (lf 134154714382484)) (node (lf 3309863) (lf 8191102041038283653128) (lf 3309863) (lf 3309863))) (node (node (lf 4228112407) (lf 1117015861950873696) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028272) (lf 8486457131592242069548) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321425) (lf 8486511196778003169364) (lf 15101321425) (lf 15101321425)) (node (lf 3244369) (lf 6493992581253686394892) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074183301) (lf 100064618266664) (lf 7674584207470803320854) (lf 11074183301)) (node (lf 1333091880732491784) (lf 864774698050256920) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 110514274869385) (lf 1117019159478976564) (lf 110514274869385) (lf 110514274869385)) (node (lf 679987) (lf 134701180977188) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 126452897726516) (lf 1044931881579446308) (lf 1302663)) (node (lf 3288719401) (lf 981884780365135912) (lf 3288719401) (lf 3288719401)) (node (lf 14966989007) (lf 8265060181606887161914) (lf 14966989007) (lf 14966989007)) (node (lf 3350935) (lf 7674476113383164837896) (lf 3350935) (lf 3350935))) (node (node (lf 12282224791) (lf 1116998269764829248) (lf 936845485422542896) (lf 12282224791)) (node (lf 136352328261784) (lf 1008900880973856812) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332287332377) (lf 918844281857867848) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178801) (lf 936849886690279432) (lf 3178801) (lf 3178801))) (node (node (lf 12953313433) (lf 136348502573176) (lf 12953313433) (lf 12953313433)) (node (lf 17248559281) (lf 1035922480751755308) (lf 17248559281) (lf 17248559281)) (node (lf 1603336999258325028) (lf 9150621008329054142554) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539301) (lf 1044928581433901068) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548869) (lf 3375481) (lf 6051207677487115059220) (lf 548869)) (node (lf 11476983971) (lf 7379472332187444281368) (lf 11476983971) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 1116994970222805044) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394310) (lf 1103478674856214536) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 79791760605869319544422404) (lf 136347495235595) (lf 7674737329858134196246) (lf 79791760605869319544422404)) (node (lf 1351106279510458380) (lf 954846690597830680) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 120410282221763) (lf 7822320307239519846454) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523800631) (lf 1103489672657010736) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940553) (lf 1008906381149601846) (lf 1044931881713664038) (lf 14026940553)) (node (lf 12550856883) (lf 1035933474257109032) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322191048) (lf 1116994970223149114) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3260687) (lf 7305586267904576503816) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 1035940073541779532) (lf 7674728344649111994430) (lf 1269787)) (node (lf 1548475) (lf 9150422824656682041388) (lf 1548475) (lf 1548475)) (node (lf 120410617757850) (lf 9150620998433449492552) (lf 120410617757850) (lf 120410617757850)) (node (lf 3309887) (lf 6124985642184786214924) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204359) (lf 9060024331) (lf 828753600833699860) (lf 1204359)) (node (lf 94569074278532) (lf 83569595023384) (lf 94569074278532) (lf 94569074278532)) (node (lf 1630279) (lf 1035937872303685684) (lf 1630279) (lf 1630279)) (node (lf 16040681643) (lf 134702523580428) (lf 16040681643) (lf 16040681643))) (node (node (lf 1663115) (lf 1008900880973791243) (lf 7453277323980437848090) (lf 1663115)) (node (lf 8707709976289488486540) (lf 819749693805658152) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082885) (lf 8265123229802647207990) (lf 114912724082885) (lf 114912724082885)) (node (lf 9445854497302812360888) (lf 1103496270666399806) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013756563) (lf 981886979388424203) (lf 936839987864404006) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 1117004865827602472) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698569923) (lf 918839883811356736) (lf 14698569923) (lf 14698569923)) (node (lf 3195163) (lf 7305649318299359805448) (lf 3195163) (lf 3195163))) (node (node (lf 10403094669) (lf 116556688949259) (lf 1044949476047454278) (lf 10403094669)) (node (lf 106115691405487) (lf 8486403088396713525292) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195679) (lf 1008918475173527628) (lf 123710025195679) (lf 123710025195679)) (node (lf 3342663) (lf 7305586270103599759372) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 981868290979348504) (lf 936830092259754004) (lf 2483134469)) (node (lf 127005875364007) (lf 7822257240352062128152) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 1008926169741606964) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911023) (lf 134702523662358) (lf 16040911023) (lf 16040911023))) (node (node (lf 253963) (lf 112155286732811) (lf 7231889378995314442276) (lf 253963)) (node (lf 12819243183) (lf 112155286732840) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 8265006138411358617658) (lf 5436465227) (lf 5436465227)) (node (lf 17249018049) (lf 134705745363024) (lf 17249018049) (lf 17249018049))) (node (node (lf 14295408773) (lf 954868679756480523) (lf 101166881636400) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 123153758814248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577716423) (lf 8486511185782886891584) (lf 16577716423) (lf 16577716423)) (node (lf 3457321) (lf 7674611221371986198536) (lf 3457321) (lf 3457321))) (node (node (lf 1302679) (lf 123153758814219) (lf 1302679) (lf 1302679)) (node (lf 12953575613) (lf 981879283478380588) (lf 12953575613) (lf 12953575613)) (node (lf 1859683) (lf 1117009263874310228) (lf 1859683) (lf 1859683)) (node (lf 3342681) (lf 7674584201973245181964) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1105927) (lf 105557411561483) (lf 7305658333195195957270) (lf 1105927)) (node (lf 10994520702001000833034) (lf 7527172385566955733016) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 128107132035269) (lf 7527109351664846848054) (lf 128107132035269) (lf 128107132035269)) (node (lf 2007251) (lf 1103478676869480486) (lf 2007251) (lf 2007251))) (node (node (lf 1695903) (lf 136348770959412) (lf 101166076330020) (lf 1695903)) (node (lf 4362477613) (lf 864793387331960872) (lf 4362477613) (lf 4362477613)) (node (lf 16040714443) (lf 918836587021303866) (lf 16040714443) (lf 16040714443)) (node (lf 3383707) (lf 6051198663690790535176) (lf 3383707) (lf 3383707))) (node (node (lf 48929945346069) (lf 105561572507659) (lf 891817192172601406) (lf 48929945346069)) (node (lf 1414164371814629402) (lf 94566456131628) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769417) (lf 8043735289215570313288) (lf 66526963769417) (lf 66526963769417)) (node (lf 3375413) (lf 855758701897170952) (lf 3375413) (lf 3375413))) (node (node (lf 1843353) (lf 819738698689347608) (lf 1843353) (lf 1843353)) (node (lf 5033730115) (lf 918834384642424884) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365607) (lf 1117015860944076896) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457383) (lf 792710506137124876) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286731) (lf 3473785) (lf 828744804740546580) (lf 286731)) (node (lf 15235113123) (lf 8264916047727113371672) (lf 15235113123) (lf 15235113123)) (node (lf 117111478853827) (lf 954868679756480564) (lf 117111478853827) (lf 117111478853827)) (node (lf 136904835915977) (lf 1103490769484300296) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379382255801213173892) (lf 94561490010123) (lf 999881586957287446) (lf 7379382255801213173892)) (node (lf 97318390292621) (lf 8486484142194890063896) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698537163) (lf 8486403093894271664182) (lf 14698537163) (lf 14698537163)) (node (lf 16712130743) (lf 134701986283568) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 100062269456395) (lf 909828290939273254) (lf 1204243)) (node (lf 12550824083) (lf 954873077803057192) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322158224) (lf 1116994970625966138) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3195157) (lf 6125012661583527231496) (lf 3195157) (lf 3195157))) (node (node (lf 10404369013426299748362) (lf 981901273039798283) (lf 891820484265033796) (lf 10404369013426299748362)) (node (lf 1564735) (lf 7822284272944942678060) (lf 1564735) (lf 1564735)) (node (lf 745549) (lf 8265096220299510841420) (lf 745549) (lf 745549)) (node (lf 3440961) (lf 7010429357724455305228) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 83565568262155) (lf 792714904183635988) (lf 1335435)) (node (lf 94569074278532) (lf 6863008534118911098904) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027736542807803314182) (lf 981896874993221684) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130857723052202) (lf 1103512759985618956) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 81000834017446539126980612) (lf 1116987273641295883) (lf 101165405241370) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 918828887084204072) (lf 3288719403) (lf 3288719403)) (node (lf 112713566560397) (lf 1008906378800791606) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105589) (lf 134703328460868) (lf 2105589) (lf 2105589))) (node (node (lf 46730922074131) (lf 102263910334522) (lf 7231916403891613597738) (lf 46730922074131)) (node (lf 105015777091751) (lf 116554944118824) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973385237) (lf 8043735284817523802176) (lf 5973385237) (lf 5973385237)) (node (lf 3326235) (lf 1044925282630533128) (lf 3326235) (lf 3326235))) (node (node (lf 1548437) (lf 1117012562409111563) (lf 127557308186704) (lf 1548437)) (node (lf 105015911309471) (lf 8043699245025388494892) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967070879) (lf 9150621000632472748108) (lf 14967070879) (lf 14967070879)) (node (lf 3539273) (lf 828747003226963980) (lf 3539273) (lf 3539273)))) (node (node (node (lf 4630814725) (lf 1116976279532273688) (lf 999880487445659668) (lf 4630814725)) (node (lf 1035927981531652230) (lf 8486340027006813945880) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852101) (lf 119855223881780) (lf 48933703852101) (lf 48933703852101)) (node (lf 24696963120) (lf 134705744920602) (lf 24696963120) (lf 24696963120))) (node (node (lf 1187979) (lf 119856096297012) (lf 828759099465662500) (lf 1187979)) (node (lf 16040452267) (lf 6711312424) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 7822320309438543102010) (lf 5302214727) (lf 5302214727)) (node (lf 3187075) (lf 134705745477726) (lf 3187075) (lf 3187075))) (node (node (lf 84022336846697872777953286) (lf 981890281211904064) (lf 1044939578966261808) (lf 84022336846697872777953286)) (node (lf 136902151184567) (lf 126452293746728) (lf 136902151184567) (lf 136902151184567)) (node (lf 135254830104774) (lf 1116998268758032448) (lf 135254830104774) (lf 135254830104774)) (node (lf 3244331) (lf 7305703361494888349704) (lf 3244331) (lf 3244331))) (node (node (lf 12819095707) (lf 136348770959460) (lf 12819095707) (lf 12819095707)) (node (lf 12953575601) (lf 1008900881242652716) (lf 12953575601) (lf 12953575601)) (node (lf 6913024067) (lf 1117009264277127252) (lf 6913024067) (lf 6913024067)) (node (lf 3318163) (lf 7305658327697637818380) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 116553870016523) (lf 7674611229068567592982) (lf 581639)) (node (lf 11611234467) (lf 900803495069286424) (lf 11611234467) (lf 11611234467)) (node (lf 1044949476249747652) (lf 837769592960401462) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2023603) (lf 1103492970520854566) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 837769595309211702) (lf 7674737337554715590692) (lf 1140957193)) (node (lf 91880723694654925561987088) (lf 981886979388424232) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1712209) (lf 8486457139288823463994) (lf 1712209) (lf 1712209)) (node (lf 3260681) (lf 7010429355525432049672) (lf 3260681) (lf 3260681))) (node (node (lf 1261056275853246472) (lf 109960491728968) (lf 1071961177267748926) (lf 1261056275853246472)) (node (lf 105016045559987) (lf 7822239236948668891180) (lf 105016045559987) (lf 105016045559987)) (node (lf 12691792317210304249880) (lf 954873080621727816) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3522869) (lf 1044942874816839688) (lf 3522869) (lf 3522869))) (node (node (lf 12953264273) (lf 918817891967893528) (lf 12953264273) (lf 12953264273)) (node (lf 13624713411) (lf 100062269456436) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777123) (lf 1117015861346893920) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342703) (lf 936849886958714892) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548899) (lf 3219847) (lf 8781325800401094754324) (lf 548899)) (node (lf 55528894275619) (lf 819738698689445912) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111478853765) (lf 1035933474257109044) (lf 117111478853765) (lf 117111478853765)) (node (lf 16644907208) (lf 1103503963624030216) (lf 16644907208) (lf 16644907208))) (node (node (lf 1138699) (lf 837764098019508268) (lf 828753601236353050) (lf 1138699)) (node (lf 97318390243469) (lf 9150593950447406153752) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921925) (lf 8265060179407863906358) (lf 44535388921925) (lf 44535388921925)) (node (lf 2039929) (lf 134703329247300) (lf 2039929) (lf 2039929))) (node (node (lf 5570256915) (lf 1116992772475125814) (lf 127555698212902) (lf 5570256915)) (node (lf 1387137825643986964) (lf 1035937872303685672) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107586627) (lf 8265042170506912530496) (lf 6107586627) (lf 6107586627)) (node (lf 3211543) (lf 7305604282303086018568) (lf 3211543) (lf 3211543))) (node (node (lf 12550627475) (lf 116554944118795) (lf 936856480538820676) (lf 12550627475)) (node (lf 69823216705591) (lf 8486367059599694495788) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 954875279644983372) (lf 1826911) (lf 1826911)) (node (lf 3178821) (lf 7674512144379207122956) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597603) (lf 83572212269080) (lf 127555698065428) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 8043600154838469885976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893181639) (lf 1117004865827602484) (lf 13893181639) (lf 13893181639)) (node (lf 1941677) (lf 134702523645972) (lf 1941677) (lf 1941677))) (node (node (lf 13758505101) (lf 100064618266676) (lf 828753601907441700) (lf 13758505101)) (node (lf 3154468903) (lf 94564711235624) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323533) (lf 100064014663734) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007229) (lf 134703462678598) (lf 2007229) (lf 2007229))) (node (node (lf 10182981044251920580612) (lf 1116994971498381370) (lf 855785095679164458) (lf 10182981044251920580612)) (node (lf 135802102669463) (lf 1008926169741606952) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112149942421) (lf 9150539929242110165056) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162407) (lf 7231871349203642138632) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 123154362826848) (lf 1302559) (lf 1302559)) (node (lf 864796144299262110) (lf 918828890439909420) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690018385) (lf 8486484175180238897236) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293515) (lf 693631314334793740) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221568645) (lf 94560953106443) (lf 6125057705276382412822) (lf 13221568645)) (node (lf 26940786663433) (lf 7527136356769936703512) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101460473106039095364) (lf 123153758814260) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 974931) (lf 134702523777060) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 123154631229492) (lf 7453277329477995986980) (lf 1695889)) (node (lf 8781505959783715651750) (lf 837769590141796392) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731143) (lf 9150485882748046737466) (lf 7449731143) (lf 7449731143)) (node (lf 3260675) (lf 6124949611188743929864) (lf 3260675) (lf 3260675))) (node (node (lf 10256632915856606773254) (lf 105559827677195) (lf 7674737344151785357360) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 900814488306352172) (lf 136352328261814) (lf 136352328261814)) (node (lf 135254830006422) (lf 1116998269160849472) (lf 135254830006422) (lf 135254830006422)) (node (lf 3391789) (lf 1044931879700398088) (lf 3391789) (lf 3391789))) (node (node (lf 14966841503) (lf 1117019160485757030) (lf 14966841503) (lf 14966841503)) (node (lf 12953559217) (lf 1035922479141126188) (lf 12953559217) (lf 12953559217)) (node (lf 1859779) (lf 1008926171754922074) (lf 1859779) (lf 1859779)) (node (lf 3375461) (lf 828755799320117260) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1630343) (lf 123151745089547) (lf 7674638250666331865110) (lf 1630343)) (node (lf 6862972516324592599178) (lf 7822338305145354944536) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1044949476249731208) (lf 7527136373262611120182) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1108019663920054450) (lf 1103512761730449446) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5435957257) (lf 900819985864507399) (lf 1044949473765752868) (lf 5435957257)) (node (lf 105564995961004) (lf 1116994970222805032) (lf 105564995961004) (lf 105564995961004)) (node (lf 101553310987325458780586000) (lf 981886980059775034) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195149) (lf 8191020976244990836744) (lf 3195149) (lf 3195149))) (node (node (lf 10268893321) (lf 1117002668079775816) (lf 127556637884486) (lf 10268893321)) (node (lf 105015911211163) (lf 8486322023603420708908) (lf 105015911211163) (lf 105015911211163)) (node (lf 6107521051) (lf 981894678385999944) (lf 6107521051) (lf 6107521051)) (node (lf 3522871) (lf 1044943974328483848) (lf 3522871) (lf 3522871))) (node (node (lf 1335331) (lf 83569594925080) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 864793387331960884) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 1117019159881777254) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457393) (lf 855760900920426508) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 90117) (lf 3391859) (lf 909804096448970764) (lf 90117)) (node (lf 11476967587) (lf 6715389545532692463640) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 1008908577555300404) (lf 55530505183301) (lf 55530505183301)) (node (lf 127008828350631) (lf 1103472077786349576) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 79790579942186610048679940) (lf 126450682626059) (lf 127555698081814) (lf 79790579942186610048679940)) (node (lf 26941055082509) (lf 918817895323631640) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175256455500754599946) (lf 8486367065097252634678) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147495) (lf 134705745051690) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 954863185889493046) (lf 7305703377987562766374) (lf 14026940557)) (node (lf 3691421747) (lf 981890277923356712) (lf 3691421747) (lf 3691421747)) (node (lf 114912724066449) (lf 9150593969139103825978) (lf 114912724066449) (lf 114912724066449)) (node (lf 3162383) (lf 6493929528659879837704) (lf 3162383) (lf 3162383))) (node (node (lf 101715094446217) (lf 981896878281670732) (lf 130854232637528) (lf 101715094446217)) (node (lf 855786745484361882) (lf 8043618180232095678508) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060489244874) (lf 1035937872303915080) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522875) (lf 5534689831825006821388) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335429) (lf 3441023) (lf 6493992585651732906004) (lf 1335429)) (node (lf 55528894341157) (lf 954846689523826712) (lf 55528894341157) (lf 55528894341157)) (node (lf 954873085387358340) (lf 981894675969933364) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906463915) (lf 1103473177566429196) (lf 15906463915) (lf 15906463915))) (node (node (lf 1155211) (lf 954857684640038923) (lf 7231889373497756303386) (lf 1155211)) (node (lf 6936768500368374268044) (lf 1035911485635477528) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 954863183272247350) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905775456441) (lf 16443572408) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403111059) (lf 918836587893719098) (lf 891803991590617126) (lf 10403111059)) (node (lf 34638307581975) (lf 1008918473160097832) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794259) (lf 7822338327135587500096) (lf 1794259) (lf 1794259)) (node (lf 3408153) (lf 6272631650169745866760) (lf 3408153) (lf 3408153))) (node (node (lf 1269909) (lf 1117009263874179083) (lf 1071964470836396100) (lf 1269909)) (node (lf 96111964126363120197550110) (lf 8043681230626878980140) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913288357382577569822) (lf 1008918473428697164) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227975) (lf 6051207673089068548108) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 900803497418096664) (lf 891794095985967124) (lf 2483101701)) (node (lf 100617059360931) (lf 7084387477402337886232) (lf 100617059360931) (lf 100617059360931)) (node (lf 1646665) (lf 1035944469373550644) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 1103512760522489876) (lf 8523735087) (lf 8523735087))) (node (node (lf 7527046280383705464964) (lf 105562444922932) (lf 6494019616045590200356) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 102258474123304) (lf 7449600047) (lf 7449600047)) (node (lf 1062962225558880396) (lf 7527136375461634375738) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1720444884563640382) (lf 134705745313866) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14295408787) (lf 918839882200645643) (lf 882806693846089776) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 123152013983784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967005383) (lf 9150566950839874437184) (lf 14967005383) (lf 14967005383)) (node (lf 3326247) (lf 1044926382142177288) (lf 3326247) (lf 3326247))) (node (node (lf 6375596055) (lf 1117015860944044043) (lf 6375596055) (lf 6375596055)) (node (lf 21475369022) (lf 9150539918246993887276) (lf 21475369022) (lf 21475369022)) (node (lf 17248821471) (lf 9150593983432754987092) (lf 17248821471) (lf 17248821471)) (node (lf 3342673) (lf 828752500785184780) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221666949) (lf 100059182333963) (lf 6272640665065582018582) (lf 13221666949)) (node (lf 1400875) (lf 8486367048604578218008) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 126452293746740) (lf 128107132035271) (lf 128107132035271)) (node (lf 1666396739890462770) (lf 134705745002532) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433735) (lf 126450682724363) (lf 8781442902787499622436) (lf 1433735)) (node (lf 4362477615) (lf 1008906378532012072) (lf 4362477615) (lf 4362477615)) (node (lf 16040730831) (lf 918836585276473402) (lf 16040730831) (lf 16040730831)) (node (lf 3449251) (lf 1044912088490803208) (lf 3449251) (lf 3449251))) (node (node (lf 6715326495144419672198) (lf 1116998268757737483) (lf 1044949474571059248) (lf 6715326495144419672198)) (node (lf 1531963) (lf 94564711301164) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 8486421118188385828936) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211569) (lf 101164197281800) (lf 3211569) (lf 3211569))) (node (node (lf 15101075615) (lf 136347898544139) (lf 15101075615) (lf 15101075615)) (node (lf 9445602264933595545776) (lf 837769590141796404) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1603336999258325028) (lf 1035947769519194202) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359079) (lf 828759097855049740) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 155655) (lf 3408249) (lf 6124994653782087483412) (lf 155655)) (node (lf 12013854883) (lf 7527046284777389129752) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 102263037575220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 134702523547656) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 79791760605869320014209030) (lf 9060728872) (lf 891795195497594902) (lf 79791760605869320014209030)) (node (lf 1351104630041640972) (lf 9150539907251877609496) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13758980291) (lf 8043681236124437119030) (lf 13758980291) (lf 13758980291)) (node (lf 7986798647) (lf 1103490772168654896) (lf 7986798647) (lf 7986798647))) (node (node (lf 1450129) (lf 1008906378532012043) (lf 855785095410728998) (lf 1450129)) (node (lf 12282388643) (lf 1116998268757737512) (lf 12282388643) (lf 12282388643)) (node (lf 8265082710607389065360) (lf 102263037919290) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293455) (lf 7674521149379438624776) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 1035940071326973963) (lf 882809986475393086) (lf 50031738740763)) (node (lf 12953559213) (lf 837764097147093036) (lf 12953559213) (lf 12953559213)) (node (lf 999919527894007962) (lf 1035937873914544200) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3350935) (lf 6272559594774731063308) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 126452897726475) (lf 7674593213570546450452) (lf 1335431)) (node (lf 11544076450) (lf 1035911484024455192) (lf 11544076450) (lf 11544076450)) (node (lf 56630151028807) (lf 1117002666804314164) (lf 56630151028807) (lf 56630151028807)) (node (lf 15235375275) (lf 1103490769752735756) (lf 15235375275) (lf 15235375275))) (node (node (lf 1155085) (lf 94564711235595) (lf 7674638252865355120666) (lf 1155085)) (node (lf 8707709974640019669132) (lf 837764092583575592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323595) (lf 981884781036519478) (lf 130306155323595) (lf 130306155323595)) (node (lf 1153058410315284664) (lf 134705745215550) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161240211) (lf 981886982677020730) (lf 1044949473899970598) (lf 14161240211)) (node (lf 105015777091763) (lf 112158642372648) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569875) (lf 8486421113790339317824) (lf 14698569875) (lf 14698569875)) (node (lf 3244315) (lf 7453223270889304653832) (lf 3244315) (lf 3244315))) (node (node (lf 12684845205) (lf 1008926172627337306) (lf 999907975236354118) (lf 12684845205)) (node (lf 106115691405471) (lf 9150485875051465343020) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321423) (lf 1035940071327170636) (lf 15101321423) (lf 15101321423)) (node (lf 3408201) (lf 6125012663782550487052) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630618117) (lf 83571944226840) (lf 8191291198819703324692) (lf 4630618117)) (node (lf 819750800901554310) (lf 8043618169236979400728) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852103) (lf 119853479051316) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407076245678) (lf 1103496267982045206) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647199) (lf 112159514787892) (lf 7674611236765148987428) (lf 647199)) (node (lf 16040468655) (lf 116553870114856) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 864793389747929146) (lf 5436465223) (lf 5436465223)) (node (lf 17248821441) (lf 1103512764549021776) (lf 17248821441) (lf 17248821441))) (node (node (lf 954846693886673028) (lf 954868683447631936) (lf 127555698294832) (lf 954846693886673028)) (node (lf 9076653869361651826838) (lf 126450683117608) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14966907031) (lf 9150593972437638709312) (lf 14966907031) (lf 14966907031)) (node (lf 3522857) (lf 828759097586614280) (lf 3522857) (lf 3522857))) (node (node (lf 1564831) (lf 126450683117579) (lf 1564831) (lf 1564831)) (node (lf 106115691389105) (lf 8486484153190006341676) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 116556689080404) (lf 6913040483) (lf 6913040483)) (node (lf 3162463) (lf 738667310608580620) (lf 3162463) (lf 3162463)))) (node (node (node (lf 73735) (lf 109960223064104) (lf 7674593214670058078230) (lf 73735)) (node (lf 10994520702000933650442) (lf 7822320290746845429784) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912455598217) (lf 7822257256844736544822) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007219) (lf 134702523793446) (lf 2007219) (lf 2007219))) (node (node (lf 1695919) (lf 9060728884) (lf 127555698196516) (lf 1695919)) (node (lf 35737416572945) (lf 900822184887795752) (lf 35737416572945) (lf 35737416572945)) (node (lf 14966972615) (lf 8043735281518988918842) (lf 14966972615) (lf 14966972615)) (node (lf 3178761) (lf 6124985639985762959368) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346057) (lf 918844280247222283) (lf 936853188446388286) (lf 48929945346057)) (node (lf 1414164371814563866) (lf 6863008545114027376684) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332287234073) (lf 8265096218100487585864) (lf 53332287234073) (lf 53332287234073)) (node (lf 3391797) (lf 7305793433487435923464) (lf 3391797) (lf 3391797))) (node (node (lf 1581201) (lf 837753097467265048) (lf 1581201) (lf 1581201)) (node (lf 5570601027) (lf 954863182198259764) (lf 5570601027) (lf 5570601027)) (node (lf 61029808136231) (lf 123153758847072) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162479) (lf 1044931879968833548) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 548875) (lf 3506553) (lf 7010438369321756573716) (lf 548875)) (node (lf 1351717) (lf 774702705502683160) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 981890277923356724) (lf 117111747289283) (lf 117111747289283)) (node (lf 136355080093896) (lf 1103492968507588616) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 900799099506311300) (lf 94567328546860) (lf 6493992588950267789338) (lf 900799099506311300)) (node (lf 130304007577771) (lf 9150566928849641881624) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698504387) (lf 9150485880549023481910) (lf 14698504387) (lf 14698504387)) (node (lf 2023655) (lf 134705745100848) (lf 2023655) (lf 2023655))) (node (node (lf 1543675923) (lf 1035927978913873974) (lf 936849888703545382) (lf 1543675923)) (node (lf 837769598262853778) (lf 981894675969933352) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1008921229187940496) (lf 7527172407557188288576) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3227925) (lf 6272586614173472079880) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897410068490) (lf 981901276328181844) (lf 8191246189211708604484) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 8043645201829859950636) (lf 35738356244535) (lf 35738356244535)) (node (lf 794709) (lf 954875277900152908) (lf 794709) (lf 794709)) (node (lf 3473729) (lf 7231790286609372577804) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597579) (lf 83572212170776) (lf 1044931880505704468) (lf 1597579)) (node (lf 11544076420) (lf 7084369463003828371480) (lf 11544076420) (lf 11544076420)) (node (lf 12027736546106405347334) (lf 1008918473160097844) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 129757540335786) (lf 1103472078591655956) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 9887797121270329483274) (lf 1116987274916986924) (lf 127555698114586) (lf 9887797121270329483274)) (node (lf 3288719399) (lf 954857684640038952) (lf 3288719399) (lf 3288719399)) (node (lf 130305886871693) (lf 9150593966940080570422) (lf 130305886871693) (lf 130305886871693)) (node (lf 2105581) (lf 134705745264708) (lf 2105581) (lf 2105581))) (node (node (lf 46730922074117) (lf 1035930175722176523) (lf 7674638261661448142890) (lf 46730922074117)) (node (lf 105015777091735) (lf 1035944469373550632) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972254741) (lf 8265096213702441074752) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195173) (lf 8781388844198808289288) (lf 3195173) (lf 3195173))) (node (node (lf 1548429) (lf 1117012563684425818) (lf 1071971067906162768) (lf 1548429)) (node (lf 7084410014100092207262) (lf 8265060173910305767468) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1008928926708908190) (lf 1117004866230616140) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162443) (lf 7010456379322219577356) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 1116976279800709144) (lf 127553281654804) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 9150422813661565763608) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 123152013983796) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317522141232) (lf 1103473179177041956) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1187975) (lf 123151745187847) (lf 7010555471708161441828) (lf 1187975)) (node (lf 12819226791) (lf 126450682724392) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 8043681238323460374586) (lf 6375989323) (lf 6375989323)) (node (lf 3195139) (lf 134706148212846) (lf 3195139) (lf 3195139))) (node (node (lf 10256524826167014998022) (lf 1008911876090232843) (lf 7305793455477668479024) (lf 10256524826167014998022)) (node (lf 136901614297241) (lf 819749693805723692) (lf 136901614297241) (lf 136901614297241)) (node (lf 122059885166742) (lf 105561572802624) (lf 122059885166742) (lf 122059885166742)) (node (lf 3260715) (lf 7453277314084833198088) (lf 3260715) (lf 3260715))) (node (node (lf 14966579355) (lf 9060728932) (lf 14966579355) (lf 14966579355)) (node (lf 17248559295) (lf 8486511174787770613804) (lf 17248559295) (lf 17248559295)) (node (lf 1892579) (lf 1008926170010091610) (lf 1892579) (lf 1892579)) (node (lf 3342687) (lf 7674593209172499939340) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1122439) (lf 116557561364520) (lf 8781415873493153955862) (lf 1122439)) (node (lf 12550774955) (lf 8486403077401597247512) (lf 12550774955) (lf 12550774955)) (node (lf 936859236700815496) (lf 8486340043499488362550) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1859795) (lf 1103496269055787046) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 837769590141796363) (lf 891802892078989348) (lf 3288473613)) (node (lf 106114751783085) (lf 1008908577555300392) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436448841) (lf 9150539925943575281722) (lf 5436448841) (lf 5436448841)) (node (lf 3293449) (lf 7305577260705321746440) (lf 3293449) (lf 3293449))) (node (node (lf 10268893333) (lf 1035937874518523976) (lf 127556503666756) (lf 10268893333)) (node (lf 105016045559979) (lf 8043600165833586163756) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691900403601361141784) (lf 981894676641169480) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3359031) (lf 8781532959386884407304) (lf 3359031) (lf 3359031))) (node (node (lf 15101075609) (lf 954846689523728408) (lf 15101075609) (lf 15101075609)) (node (lf 14161584323) (lf 1035927976698888244) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643271) (lf 1117019159478976612) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375473) (lf 101164465717260) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 6051225691885624573972) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 837753097467363352) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 1116998268757737524) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040960227) (lf 134705744773128) (lf 16040960227) (lf 16040960227))) (node (node (lf 106507) (lf 864785690750451723) (lf 7231871359099246788634) (lf 106507)) (node (lf 130304007577765) (lf 1008889887871205400) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436448843) (lf 918834386253217846) (lf 5436448843) (lf 5436448843)) (node (lf 206716307161176) (lf 134703463465030) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10134659219) (lf 100064618856502) (lf 1071957877524906022) (lf 10134659219)) (node (lf 1387137825643986964) (lf 1117002666804314152) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1745107) (lf 900825485301841984) (lf 1745107) (lf 1745107)) (node (lf 3227927) (lf 7453178234893030866952) (lf 3227927) (lf 3227927))) (node (node (lf 14698111123) (lf 116557561495636) (lf 8191291225207982391364) (lf 14698111123)) (node (lf 69823216705583) (lf 9150449846254446313516) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 8265123241897275113548) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195205) (lf 666609716570521612) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 819738704125280280) (lf 7674701299961603538964) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 8264961083723387158552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503794375) (lf 112158642372660) (lf 15503794375) (lf 15503794375)) (node (lf 15906480301) (lf 1103490770289606676) (lf 15906480301) (lf 15906480301))) (node (node (lf 11610988677) (lf 100059182432267) (lf 7305658340891777351716) (lf 11610988677)) (node (lf 4228243499) (lf 1035922479140667432) (lf 4228243499) (lf 4228243499)) (node (lf 130305886822541) (lf 9150620988537844842550) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941693) (lf 1103503967784779846) (lf 1941693) (lf 1941693))) (node (node (lf 83418980840614172431630340) (lf 102263642112058) (lf 101166478983210) (lf 83418980840614172431630340)) (node (lf 105015642841255) (lf 119853479051304) (lf 105015642841255) (lf 105015642841255)) (node (lf 134154714497220) (lf 954868682575216704) (lf 134154714497220) (lf 134154714497220)) (node (lf 3211559) (lf 7305658325498614562824) (lf 3211559) (lf 3211559))) (node (node (lf 2080595991) (lf 123152013983755) (lf 2080595991) (lf 2080595991)) (node (lf 864796144030826654) (lf 8043735273822407524396) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510288977) (lf 9150566961834990714964) (lf 6510288977) (lf 6510288977)) (node (lf 3342667) (lf 8191048000041778364428) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000375941) (lf 94567328481320) (lf 6272631657866327261206) (lf 10000375941)) (node (lf 26940786647049) (lf 7822284261949826400280) (lf 26940786647049) (lf 26940786647049)) (node (lf 12101460473106039078920) (lf 126450683117620) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 974899) (lf 1103489671851704356) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 9060515892) (lf 7674638258362913259556) (lf 1302667)) (node (lf 1450033) (lf 864791188308672552) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 900822188511789114) (lf 7449862223) (lf 7449862223)) (node (lf 3293443) (lf 6272523563778688778248) (lf 3293443) (lf 3293443))) (node (node (lf 10268893331) (lf 105562445217856) (lf 891809489148756016) (lf 10268893331)) (node (lf 1116998273120780440) (lf 918828887084269612) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1108007568218308758) (lf 7822338331533634011208) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3440941) (lf 8781442887394336833544) (lf 3440941) (lf 3440941))) (node (node (lf 1302681) (lf 1117019159478976523) (lf 1302681) (lf 1302681)) (node (lf 12953526449) (lf 1116987273641754668) (lf 12953526449) (lf 12953526449)) (node (lf 1859747) (lf 1035947767908565082) (lf 1859747) (lf 1859747)) (node (lf 3391845) (lf 7010528436916257636364) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122313) (lf 9060515880) (lf 792716003695263766) (lf 1122313)) (node (lf 1417261) (lf 8043699234030272217112) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 7822284278442500816950) (lf 1663051) (lf 1663051)) (node (lf 2040053) (lf 1103478677137915946) (lf 2040053) (lf 2040053))) (node (node (lf 5436219409) (lf 900819990092513334) (lf 8781587017975575740452) (lf 5436219409)) (node (lf 97318457409680) (lf 102263037575208) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858317001) (lf 9150566947541339553850) (lf 114912858317001) (lf 114912858317001)) (node (lf 3244301) (lf 5682272789415183171592) (lf 3244301) (lf 3244301))) (node (node (lf 12416393367) (lf 109960223506504) (lf 127556906319946) (lf 12416393367)) (node (lf 855787295844221098) (lf 819749698637578284) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232909840411) (lf 1008916274405441608) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359035) (lf 936823495189987336) (lf 3359035) (lf 3359035))) (node (node (lf 2617548835) (lf 1035911484024356888) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 900822184887795764) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 1103458883646619656) (lf 131407277777063) (lf 131407277777063)) (node (lf 3482023) (lf 7453376395475658784780) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 936825694213242892) (lf 155653)) (node (lf 12013838499) (lf 6862963498122637312024) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 102261292744756) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 1103473177297993736) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 79791760533807327459983364) (lf 126453166161960) (lf 855766398478565398) (lf 79791760533807327459983364)) (node (lf 1351106279510458404) (lf 8043735262827291246616) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 120410416455883) (lf 9150449851752004452406) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147447) (lf 134702523875376) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187977) (lf 981884780365135883) (lf 7674638259462424887334) (lf 1187977)) (node (lf 3959857203) (lf 1008911876090232872) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556881) (lf 1008908579568877626) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211535) (lf 828744803935240200) (lf 3211535) (lf 3211535))) (node (node (lf 12416393353) (lf 1008918476045942860) (lf 127558248497246) (lf 12416393353)) (node (lf 12953559227) (lf 8264979109117012951084) (lf 12953559227) (lf 12953559227)) (node (lf 122060489244826) (lf 1117002666804543560) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244351) (lf 5682263784414951669772) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597573) (lf 3473791) (lf 7674584206371291693076) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 981868287690702872) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 954875284410613892) (lf 1008916274136809524) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040878283) (lf 1103475376589717516) (lf 16040878283) (lf 16040878283))) (node (node (lf 1269899) (lf 981879282806915083) (lf 765696604954247194) (lf 1269899)) (node (lf 8707709976289488486564) (lf 1116976278928293912) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436448781) (lf 9150539923744552026166) (lf 5436448781) (lf 5436448781)) (node (lf 141303956185273) (lf 134706147819630) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013723795) (lf 954865381221548043) (lf 8191246172719034187814) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 112156897542184) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728707) (lf 8043699256020504772672) (lf 1728707) (lf 1728707)) (node (lf 3522841) (lf 6493992579054663139336) (lf 3522841) (lf 3522841))) (node (node (lf 1269901) (lf 1117009265149542484) (lf 936857580050448454) (lf 1269901)) (node (lf 96114251527134608588390430) (lf 8265042159511796252716) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101321435) (lf 8486511192379956658252) (lf 15101321435) (lf 15101321435)) (node (lf 3260743) (lf 6272568601973985820684) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 900803497686532120) (lf 8191246162823429537812) (lf 4630585349)) (node (lf 127005338427555) (lf 7379535382582227583000) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535120453701) (lf 1117009263874179124) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503584176538181550126) (lf 1103472078725873686) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 253969) (lf 109960223064116) (lf 828755800930730020) (lf 253969)) (node (lf 11879702699) (lf 105557411659816) (lf 11879702699) (lf 11879702699)) (node (lf 1062963875027648652) (lf 7822284280641524072506) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1720444884563509310) (lf 1103512764146368586) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14295441557) (lf 954868679756480519) (lf 891813893100847152) (lf 14295441557)) (node (lf 9076653869361651925158) (lf 1035951066443415592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967005335) (lf 981890280339488832) (lf 14967005335) (lf 14967005335)) (node (lf 3408169) (lf 6494019600652427411464) (lf 3408169) (lf 3408169))) (node (node (lf 6375858207) (lf 1117015862219309152) (lf 6375858207) (lf 6375858207)) (node (lf 21475369008) (lf 954857687458938924) (lf 21475369008) (lf 21475369008)) (node (lf 17248821457) (lf 1008922873220038740) (lf 17248821457) (lf 17248821457)) (node (lf 3391829) (lf 7010501415318493364236) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 102258474024971) (lf 6494001593950499291158) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 9150449835259330035736) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614601) (lf 136347898544180) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023669) (lf 1103512761596231716) (lf 2023669) (lf 2023669))) (node (node (lf 1695879) (lf 136348502523956) (lf 855785095276511268) (lf 1695879)) (node (lf 35737416605737) (lf 100062269456424) (lf 35737416605737) (lf 35737416605737)) (node (lf 13893198023) (lf 8486421110491804434490) (lf 13893198023) (lf 13893198023)) (node (lf 3482023) (lf 5534689829625983565832) (lf 3482023) (lf 3482023))) (node (node (lf 1253401) (lf 1116998270033264704) (lf 999895880608448560) (lf 1253401)) (node (lf 34638576050203) (lf 1035922479140732972) (lf 34638576050203) (lf 34638576050203)) (node (lf 48933972287513) (lf 9150503904843137646664) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244337) (lf 127555697967112) (lf 3244337) (lf 3244337))) (node (node (lf 1253521) (lf 774702701744554008) (lf 1253521) (lf 1253521)) (node (lf 1597507) (lf 864791188308672564) (lf 1597507) (lf 1597507)) (node (lf 195719848296484) (lf 1117012562812010586) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408231) (lf 7010555458514021908492) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548871) (lf 3424633) (lf 6272568606372032331796) (lf 548871)) (node (lf 15235080355) (lf 7822194189957278826520) (lf 15235080355) (lf 15235080355)) (node (lf 97926681115941660810297348) (lf 900825483422728244) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076843046387410583718) (lf 1103486371437723656) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 110511187370117) (lf 8456044555) (lf 8191246163922941165590) (lf 110511187370117)) (node (lf 1351106279510409228) (lf 954846692342661144) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698520779) (lf 8265042165009354391606) (lf 14698520779) (lf 14698520779)) (node (lf 16712130791) (lf 1103492971191943216) (lf 16712130791) (lf 16712130791))) (node (node (lf 1712273) (lf 1008906381418037302) (lf 882806693175001126) (lf 1712273)) (node (lf 12282388627) (lf 105561572507688) (lf 12282388627) (lf 12282388627)) (node (lf 941365585509941392) (lf 9150620990736868098106) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3326223) (lf 675614716802023432) (lf 3326223) (lf 3326223))) (node (node (lf 10404224882845061103626) (lf 1117004866834595916) (lf 936853182003937342) (lf 10404224882845061103626)) (node (lf 1581245) (lf 7379562415175108132908) (lf 1581245) (lf 1581245)) (node (lf 794715) (lf 1117002667207360584) (lf 794715) (lf 794715)) (node (lf 3375425) (lf 6493920523659648335884) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 83565568262151) (lf 747678907909849108) (lf 1597575)) (node (lf 94569074278532) (lf 1116976278525083672) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027628456416746422278) (lf 109959619084340) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130857723248842) (lf 1103496267310956556) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 9887652990688889487364) (lf 94567328940076) (lf 792718202718519322) (lf 9887652990688889487364)) (node (lf 8707709976289488437388) (lf 864785690750451752) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 9150566945342316298294) (lf 114912724082829) (lf 114912724082829)) (node (lf 1121531563521933496) (lf 1103490773510832196) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7748434236364146507923) (lf 1008908580441292858) (lf 828759099868315690) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 981901273039798312) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 9150503900445091135552) (lf 1744981) (lf 1744981)) (node (lf 3277083) (lf 7674584199774221926408) (lf 3277083) (lf 3277083))) (node (node (lf 12684845197) (lf 119853479051275) (lf 127556637098054) (lf 12684845197)) (node (lf 106115691372719) (lf 900814491930394668) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321375) (lf 1117004865827799116) (lf 15101321375) (lf 15101321375)) (node (lf 3424585) (lf 6272586616372495335436) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2483200005) (lf 1035911486239457304) (lf 1044949472692011028) (lf 2483200005)) (node (lf 1035923583015338118) (lf 8264979098121896673304) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 1035947767908483124) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449747505) (lf 134705744887830) (lf 7449747505) (lf 7449747505))) (node (node (lf 647215) (lf 116553870114827) (lf 765702102512386084) (lf 647215)) (node (lf 11745452199) (lf 119852807651368) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 8486367067296275890234) (lf 6376005711) (lf 6376005711)) (node (lf 141303889002688) (lf 16443572312) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1237015) (lf 981890277923356679) (lf 1071957878195994672) (lf 1237015)) (node (lf 9076653868811560468630) (lf 136347495727144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577716375) (lf 1008911878103760960) (lf 16577716375) (lf 16577716375)) (node (lf 3162411) (lf 7010555456314998652936) (lf 3162411) (lf 3162411))) (node (node (lf 1826975) (lf 136348502524004) (lf 1826975) (lf 1826975)) (node (lf 12953575609) (lf 9150566939844758159404) (lf 12953575609) (lf 12953575609)) (node (lf 6778806339) (lf 9150621005030519259220) (lf 6778806339) (lf 6778806339)) (node (lf 3211615) (lf 1044925282898968588) (lf 3211615) (lf 3211615)))) (node (node (node (lf 188423) (lf 109960491499560) (lf 747680007421476886) (lf 188423)) (node (lf 11745468587) (lf 8043681219631762702360) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 8043618185729653817398) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023651) (lf 1103489671985922086) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581133446) (lf 8456142859) (lf 7674701308757696561188) (lf 7600842271574581133446)) (node (lf 4362477609) (lf 918836583665713192) (lf 4362477609) (lf 4362477609)) (node (lf 16040714439) (lf 8265096210403906191418) (lf 16040714439) (lf 16040714439)) (node (lf 3211529) (lf 6493920521460625080328) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 954873077803057163) (lf 104465953390654) (lf 48929945329673)) (node (lf 1414162721943142426) (lf 7379517379178834346028) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769369) (lf 954873078876897352) (lf 66526963769369) (lf 66526963769369)) (node (lf 3424565) (lf 7674728314962298044424) (lf 3424565) (lf 3424565))) (node (node (lf 1843345) (lf 864774695634141208) (lf 1843345) (lf 1843345)) (node (lf 5033746499) (lf 981884780365135924) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219142) (lf 9150621011627589025888) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3285391) (lf 855785093665898508) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3539321) (lf 7231799298206673846292) (lf 286739)) (node (lf 29139809902627) (lf 9150359763266782461976) (lf 29139809902627) (lf 29139809902627)) (node (lf 117111747322053) (lf 1008911876090232884) (lf 117111747322053) (lf 117111747322053)) (node (lf 16644907238) (lf 1103496267042521096) (lf 16644907238) (lf 16644907238))) (node (node (lf 900803497552822404) (lf 819749693805658123) (lf 7453223280784909303834) (lf 900803497552822404)) (node (lf 95119232770189) (lf 981868290106933272) (lf 95119232770189) (lf 95119232770189)) (node (lf 8043708269824413548682) (lf 900819989488533558) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577781943) (lf 1103512762401538096) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 1035927976698888203) (lf 101166210547750) (lf 1812111379)) (node (lf 169328347856932) (lf 1008916274136809512) (lf 169328347856932) (lf 169328347856932)) (node (lf 1728595) (lf 7822320312737077985344) (lf 1728595) (lf 1728595)) (node (lf 3326229) (lf 6493947543058389352456) (lf 3326229) (lf 3326229))) (node (node (lf 12550660251) (lf 1008922873824018516) (lf 1044943978355015748) (lf 12550660251)) (node (lf 69823350956091) (lf 8265006130714777223212) (lf 69823350956091) (lf 69823350956091)) (node (lf 794701) (lf 8486457149184428113996) (lf 794701) (lf 794701)) (node (lf 3522881) (lf 7305577262904345001996) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 774702707851493400) (lf 891813891221798932) (lf 1335443)) (node (lf 1368103) (lf 7379517368183718068248) (lf 1368103) (lf 1368103)) (node (lf 12027736546106338197510) (lf 112156897542196) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130857051963562) (lf 1103473178103300116) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 9887797121270128132100) (lf 94566456066059) (lf 855768597501820954) (lf 9887797121270128132100)) (node (lf 4228259887) (lf 981879282806915112) (lf 4228259887) (lf 4228259887)) (node (lf 130306155323589) (lf 1008906380545622070) (lf 130306155323589) (lf 130306155323589)) (node (lf 2105533) (lf 1103512763743715396) (lf 2105533) (lf 2105533))) (node (node (lf 46732801155093) (lf 1116994971229945914) (lf 792726998811541546) (lf 46732801155093)) (node (lf 101717107859607) (lf 1117009263874179112) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704818709) (lf 954868680830386240) (lf 5704818709) (lf 5704818709)) (node (lf 3227941) (lf 6494001586253917896712) (lf 3227941) (lf 3227941))) (node (node (lf 12684796045) (lf 119855223881739) (lf 12684796045) (lf 12684796045)) (node (lf 864796144299327662) (lf 918828888695078956) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1843297) (lf 8265123246295321624660) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 7305604284502109274124) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000343173) (lf 83571944439832) (lf 6272586621870053474326) (lf 10000343173)) (node (lf 26940786663461) (lf 837753102030815256) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166948361) (lf 1035951066443415604) (lf 48933166948361) (lf 48933166948361)) (node (lf 24696717360) (lf 1103475378200330276) (lf 24696717360) (lf 24696717360))) (node (node (lf 1302673) (lf 123154362794036) (lf 7231916400593078714404) (lf 1302673)) (node (lf 16040452263) (lf 136347495333928) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 8265042167208377647162) (lf 7449731147) (lf 7449731147)) (node (lf 3227907) (lf 5460866824533992112136) (lf 3227907) (lf 3227907))) (node (node (lf 10256632912558071889926) (lf 1008911878976176192) (lf 7674728336952530599984) (lf 10256632912558071889926)) (node (lf 136902151184537) (lf 837764092583641132) (lf 136902151184537) (lf 136902151184537)) (node (lf 135254830104726) (lf 9150620994035402981440) (lf 135254830104726) (lf 135254830104726)) (node (lf 3309867) (lf 7674638242969750470664) (lf 3309867) (lf 3309867))) (node (node (lf 12819095703) (lf 8456536075) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171377) (lf 9150593961442522431532) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007363) (lf 8486511200076538052698) (lf 15504007363) (lf 15504007363)) (node (lf 3490145) (lf 1044926382410612748) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1237127) (lf 119852807553035) (lf 828759098526138390) (lf 1237127)) (node (lf 12550791339) (lf 9150485864056349065240) (lf 12550791339) (lf 12550791339)) (node (lf 8560226109437932765320) (lf 9150422830154240180278) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1859763) (lf 134701315194918) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 864791193073483830) (lf 8781541981979301953572) (lf 5435957261)) (node (lf 106114751766673) (lf 102261292744744) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510223437) (lf 954865384040333370) (lf 6510223437) (lf 6510223437)) (node (lf 3326217) (lf 7674512142180183867400) (lf 3326217) (lf 3326217))) (node (node (lf 84122774184073) (lf 1035937872303685643) (lf 936857586492899398) (lf 84122774184073)) (node (lf 105015911276715) (lf 8264961094718503436332) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794139) (lf 8486484168583169130568) (lf 1794139) (lf 1794139)) (node (lf 3408183) (lf 7674737322161552801800) (lf 3408183) (lf 3408183))) (node (node (lf 15101075601) (lf 981868287690604568) (lf 15101075601) (lf 15101075601)) (node (lf 15235326147) (lf 1116992771199516724) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643239) (lf 126452293746788) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408241) (lf 127555697999884) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 6125012668180596998164) (lf 1106053)) (node (lf 55528357437477) (lf 864774695634239512) (lf 55528357437477) (lf 55528357437477)) (node (lf 954875284611965122) (lf 105561572507700) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16040960203) (lf 1103512759717183496) (lf 16040960203) (lf 16040960203))) (node (node (lf 221195) (lf 864785695783780396) (lf 7453232287984164061210) (lf 221195)) (node (lf 130304007577741) (lf 1035911484024848408) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921869) (lf 918834387998048310) (lf 44535388921869) (lf 44535388921869)) (node (lf 25233924214) (lf 134704134553680) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403094675) (lf 100064014286859) (lf 7674728331454972461094) (lf 10403094675)) (node (lf 169328347742228) (lf 109959619084328) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698586323) (lf 8486403099391829803072) (lf 14698586323) (lf 14698586323)) (node (lf 3277079) (lf 7674539163777948139528) (lf 3277079) (lf 3277079))) (node (node (lf 14698373275) (lf 1035944471588290644) (lf 1044949475913236548) (lf 14698373275)) (node (lf 69823216705567) (lf 864785694911365164) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364451359) (lf 981896875664425036) (lf 69825364451359) (lf 69825364451359)) (node (lf 3342661) (lf 8191020978444014092300) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1089541) (lf 837753097467133963) (lf 855765298966937620) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 819738701776470040) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503777987) (lf 981901273039798324) (lf 15503777987) (lf 15503777987)) (node (lf 1957999) (lf 1103496267847827476) (lf 1957999) (lf 1957999))) (node (node (lf 13758472325) (lf 102258474123275) (lf 7674593222366639472676) (lf 13758472325)) (node (lf 7449468971) (lf 1116987273641295912) (lf 7449468971) (lf 7449468971)) (node (lf 1062963875027697860) (lf 1035927978309894198) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140753864851644) (lf 134705745281094) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 10182981059645284720644) (lf 102263037575179) (lf 127555698245674) (lf 10182981059645284720644)) (node (lf 105015642841239) (lf 1035947767908483112) (lf 105015642841239) (lf 105015642841239)) (node (lf 134154714497172) (lf 8265123235300205346880) (lf 134154714497172) (lf 134154714497172)) (node (lf 3227943) (lf 7674593206973476683784) (lf 3227943) (lf 3227943))) (node (node (lf 4228112411) (lf 123154631262304) (lf 4228112411) (lf 4228112411)) (node (lf 860289795624386718) (lf 8265096202707324796972) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401457315920) (lf 981901275455766612) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178833) (lf 8781343810401557757964) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074117765) (lf 3489988619) (lf 6493992586751244533782) (lf 11074117765)) (node (lf 1333091880732508196) (lf 8043645190834743672856) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 114912455614661) (lf 136347495727156) (lf 114912455614661) (lf 114912455614661)) (node (lf 811091) (lf 1103490771363348516) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 6711312395) (lf 792723700276658212) (lf 1433739)) (node (lf 26941189365801) (lf 900819985864507432) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448523) (lf 7822338323837052616762) (lf 14027448523) (lf 14027448523)) (node (lf 3318163) (lf 6493884492663606050824) (lf 3318163) (lf 3318163))) (node (node (lf 12282175639) (lf 1035933476472012864) (lf 8191246178216592326704) (lf 12282175639)) (node (lf 136351858475160) (lf 954857684640104492) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332287332425) (lf 8043699260418551283784) (lf 53332287332425) (lf 53332287332425)) (node (lf 3457325) (lf 855785093397463048) (lf 3457325) (lf 3457325))) (node (node (lf 1581215) (lf 1117019160754192486) (lf 1581215) (lf 1581215)) (node (lf 141300197695665) (lf 94566456524844) (lf 141300197695665) (lf 141300197695665)) (node (lf 195719848542276) (lf 1117012562409193562) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424613) (lf 7453250294686092181516) (lf 3424613) (lf 3424613)))) (node (node (node (lf 22541666230281) (lf 6711214091) (lf 1044931880639922198) (lf 22541666230281)) (node (lf 26941055131685) (lf 8265060162915189489688) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 8043645207327418089526) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007253) (lf 1103489672254357546) (lf 2007253) (lf 2007253))) (node (node (lf 9731940489) (lf 900819985864507403) (lf 127554355396644) (lf 9731940489)) (node (lf 105564995960976) (lf 900825483422728232) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085573325) (lf 981886981804605498) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260685) (lf 6051207670890045292552) (lf 3260685) (lf 3260685))) (node (node (lf 101715094462601) (lf 109960491941960) (lf 114361558040656) (lf 101715094462601)) (node (lf 855787295844221082) (lf 7379535393577343860780) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066955) (lf 8486511190180933402696) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391803) (lf 1044949471886704648) (lf 3391803) (lf 3391803))) (node (node (lf 2885984291) (lf 1116976278524985368) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 918836583665713204) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288199) (lf 1103463281693196296) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506545) (lf 7674737324360576057356) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 5682272796012252938260) (lf 286725)) (node (lf 15235063971) (lf 7084324427007554584600) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 1035930175722176564) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 1103475376321282056) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 79791760605864921497911300) (lf 136348502523944) (lf 7674728322658879438870) (lf 79791760605864921497911300)) (node (lf 11068262641749675245580) (lf 8265096191712208519192) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13893214411) (lf 7527172402059630149686) (lf 13893214411) (lf 13893214411)) (node (lf 8523800679) (lf 1103486374122078256) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456905) (lf 981884783653765174) (lf 792724799788285990) (lf 11879456905)) (node (lf 3959873587) (lf 105559827677224) (lf 3959873587) (lf 3959873587)) (node (lf 123709085524113) (lf 1035930175722520634) (lf 123709085524113) (lf 123709085524113)) (node (lf 3244303) (lf 7010438362724686807048) (lf 3244303) (lf 3244303))) (node (node (lf 828746454143238280) (lf 112156897542155) (lf 130857454469230) (lf 828746454143238280)) (node (lf 12685107373) (lf 837764095402262572) (lf 12685107373) (lf 12685107373)) (node (lf 122060489179290) (lf 109959619313736) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277119) (lf 6051198665889813790732) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1138823) (lf 3539327) (lf 6494001592850987663380) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 1008889885857579032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 954875284611965060) (lf 109957874253876) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16040878251) (lf 1103478675124649996) (lf 16040878251) (lf 16040878251))) (node (node (lf 1400971) (lf 981879286095626284) (lf 7231916395095520575514) (lf 1400971)) (node (lf 8707655931444491223180) (lf 94561490010152) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5167947789) (lf 954863185017077814) (lf 5167947789) (lf 5167947789)) (node (lf 1153058410315284712) (lf 1103490773108179006) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161207443) (lf 954865384912748602) (lf 909818390100131878) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 1035940071326973992) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728659) (lf 8265060184905422045248) (lf 1728659) (lf 1728659)) (node (lf 3162395) (lf 828752500516749320) (lf 3162395) (lf 3162395))) (node (node (lf 1548443) (lf 116557293273172) (lf 8191291226307494019142) (lf 1548443)) (node (lf 106115691405495) (lf 900814490185564204) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025195727) (lf 9150593979034708475980) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293511) (lf 6493929530858903093260) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 954846692946640920) (lf 7674755343157132083220) (lf 1409392645)) (node (lf 127005875298467) (lf 7527109335172172431384) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964805) (lf 116556688949300) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911055) (lf 1103478675795738646) (lf 16040911055) (lf 16040911055))) (node (node (lf 647185) (lf 109960491499572) (lf 7010528450110397169700) (lf 647185)) (node (lf 11879702695) (lf 109955995041832) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 8043645209526441345082) (lf 1695823) (lf 1695823)) (node (lf 17249018081) (lf 134704133767248) (lf 17249018081) (lf 17249018081))) (node (node (lf 117108257235077) (lf 954868683179196480) (lf 936849889374634032) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 1117015860944044072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14161600663) (lf 1008911876358930496) (lf 14161600663) (lf 14161600663)) (node (lf 3424553) (lf 7305676339897124077576) (lf 3424553) (lf 3424553))) (node (node (lf 1302683) (lf 123154363039840) (lf 1302683) (lf 1302683)) (node (lf 106115691421881) (lf 8265123224305089069100) (lf 106115691421881) (lf 106115691421881)) (node (lf 140752589668560) (lf 1035944469373681748) (lf 140752589668560) (lf 140752589668560)) (node (lf 3277145) (lf 7453223273088327909388) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7231862348606289805445) (lf 105562176487464) (lf 828753600967917590) (lf 7231862348606289805445)) (node (lf 10994466657705893576714) (lf 864774699795087384) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 128106595147913) (lf 7379535399074901999670) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007267) (lf 1103475378334548006) (lf 2007267) (lf 2007267))) (node (node (lf 1433759) (lf 136347495333899) (lf 909828290805055524) (lf 1433759)) (node (lf 3288703017) (lf 100064014286888) (lf 3288703017) (lf 3288703017)) (node (lf 14966972619) (lf 9150503897146556252218) (lf 14966972619) (lf 14966972619)) (node (lf 3547567) (lf 5682263782215928414216) (lf 3547567) (lf 3547567))) (node (node (lf 13745439023113) (lf 105562176995392) (lf 882809992917844030) (lf 13745439023113)) (node (lf 1414164371814629418) (lf 1116987273641361452) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426865689) (lf 918844283602698312) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309873) (lf 7305766411889671651336) (lf 3309873) (lf 3309873))) (node (node (lf 1581209) (lf 83566373699608) (lf 1581209) (lf 1581209)) (node (lf 4765294659) (lf 900819985864507444) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 1035951066443448416) (lf 1892455) (lf 1892455)) (node (lf 3424615) (lf 7305703363693911605260) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 6493929535256949604372) (lf 155659)) (node (lf 12013887651) (lf 8043555118842196099096) (lf 12013887651) (lf 12013887651)) (node (lf 112713432342723) (lf 918839882200645684) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870067985174806694) (lf 1103489669972656136) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 684626317392527492) (lf 94561490010119) (lf 936831191771381782) (lf 684626317392527492)) (node (lf 97318390292645) (lf 981868288362102808) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198019) (lf 900819987743703094) (lf 13893198019) (lf 13893198019)) (node (lf 2040055) (lf 1103496269726875696) (lf 2040055) (lf 2040055))) (node (node (lf 14027202705) (lf 100064618643510) (lf 891813892429758502) (lf 14027202705)) (node (lf 12550824099) (lf 918844280247222312) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322190992) (lf 1035930177333149754) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178773) (lf 6051225685288554807304) (lf 3178773) (lf 3178773))) (node (node (lf 10404368998033136959498) (lf 1117004865827602443) (lf 7674737355146901635140) (lf 10404368998033136959498)) (node (lf 1548461) (lf 7527136367765052981292) (lf 1548461) (lf 1548461)) (node (lf 745557) (lf 8043735291414593568844) (lf 745557) (lf 745557)) (node (lf 3408193) (lf 828743704692031500) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 83571943735320) (lf 7674638249566820237332) (lf 1204363)) (node (lf 11074289796) (lf 83571339853848) (lf 11074289796) (lf 11074289796)) (node (lf 98531217785703672605851654) (lf 954875276826345524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857723248810) (lf 134705744805900) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 9887797105876965343236) (lf 1035922479140667403) (lf 909828290133966874) (lf 9887797105876965343236)) (node (lf 1433647) (lf 900814488306286632) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 981884782781349942) (lf 130305886871749) (lf 130305886871749)) (node (lf 1153058410180968632) (lf 1103496271069052996) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1220629) (lf 102261292744715) (lf 7010555475006696325162) (lf 1220629)) (node (lf 101717107957911) (lf 1008922871206674472) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385285) (lf 918839885556187200) (lf 5973385285) (lf 5973385285)) (node (lf 3293467) (lf 738665111585325064) (lf 3293467) (lf 3293467))) (node (node (lf 1220749) (lf 1035947767908483083) (lf 999913472794493008) (lf 1220749)) (node (lf 105015911309487) (lf 7822338316140471222316) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967070927) (lf 112158642569292) (lf 14967070927) (lf 14967070927)) (node (lf 3490121) (lf 6493947545257412608012) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630683653) (lf 1035911484024225803) (lf 8781587009179482718228) (lf 4630683653)) (node (lf 1035927981061849222) (lf 837753100285984792) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 1117012562409111604) (lf 48933166964745) (lf 48933166964745)) (node (lf 24696963152) (lf 134702523695130) (lf 24696963152) (lf 24696963152))) (node (node (lf 81605370723245044590002182) (lf 119852807651339) (lf 1044928583044513828) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 123151745187880) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 9150449853951027707962) (lf 7449747535) (lf 7449747535)) (node (lf 3162371) (lf 134706147213400) (lf 3162371) (lf 3162371))) (node (node (lf 30238650343447) (lf 981890277923356683) (lf 7674701315354766327856) (lf 30238650343447)) (node (lf 106115288719513) (lf 8456536104) (lf 106115288719513) (lf 106115288719513)) (node (lf 16577519767) (lf 1035933474257403968) (lf 16577519767) (lf 16577519767)) (node (lf 3195179) (lf 7231916385199915925512) (lf 3195179) (lf 3195179))) (node (node (lf 10671579287) (lf 136347495727115) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744825) (lf 981879285223211052) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778806307) (lf 1035944470984310868) (lf 6778806307) (lf 6778806307)) (node (lf 3277151) (lf 828753600296828940) (lf 3277151) (lf 3277151)))) (node (node (node (lf 319495) (lf 112155286634507) (lf 6494019608349008805910) (lf 319495)) (node (lf 102815948431523) (lf 8265042148516679974936) (lf 102815948431523) (lf 102815948431523)) (node (lf 128107132035209) (lf 8264979114614571089974) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023635) (lf 1103490771497566246) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 9329164340) (lf 7674728330355460833316) (lf 1187857)) (node (lf 4362477585) (lf 954865381221548072) (lf 4362477585) (lf 4362477585)) (node (lf 16040845519) (lf 954865382295502906) (lf 16040845519) (lf 16040845519)) (node (lf 3227913) (lf 828743704423596040) (lf 3227913) (lf 3227913))) (node (node (lf 1261056275853262856) (lf 109960223293512) (lf 127556101013566) (lf 1261056275853262856)) (node (lf 11584834533905444192282) (lf 7527091331768779194412) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426767385) (lf 9150539933640156676168) (lf 66526426767385) (lf 66526426767385)) (node (lf 3473717) (lf 882780299661443080) (lf 3473717) (lf 3473717))) (node (node (lf 1843393) (lf 900803493189976088) (lf 1843393) (lf 1843393)) (node (lf 13356277955) (lf 1008906378532012084) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219110) (lf 1035951068054077536) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3309935) (lf 909828289194442764) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548883) (lf 3187075) (lf 1044917586854330388) (lf 548883)) (node (lf 29140078338083) (lf 774702707247513624) (lf 29140078338083) (lf 29140078338083)) (node (lf 112713432342661) (lf 105559827677236) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638249672) (lf 134699301928968) (lf 15638249672) (lf 15638249672))) (node (node (lf 900803498022609030) (lf 837764092583575563) (lf 6494001596149522546714) (lf 900803498022609030)) (node (lf 103915728511141) (lf 1008889886126374936) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 7822338321638029361206) (lf 1679437) (lf 1679437)) (node (lf 2023607) (lf 134702926594110) (lf 2023607) (lf 2023607))) (node (node (lf 1812127763) (lf 1116992772206690358) (lf 999900283486847014) (lf 1812127763)) (node (lf 169328347856916) (lf 109957874253864) (lf 169328347856916) (lf 169328347856916)) (node (lf 5704933443) (lf 8043681241621995257920) (lf 5704933443) (lf 5704933443)) (node (lf 3162391) (lf 7231817306008113594376) (lf 3162391) (lf 3162391))) (node (node (lf 14698143899) (lf 1008922874092453972) (lf 909834882774548548) (lf 14698143899)) (node (lf 69823350956087) (lf 864785693166534700) (lf 69823350956087) (lf 69823350956087)) (node (lf 696397) (lf 9150539935839179931724) (lf 696397) (lf 696397)) (node (lf 3547567) (lf 7453151215494289850380) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 774702701744422923) (lf 101165002588180) (lf 1597587)) (node (lf 56628540153895) (lf 7822239225953552613400) (lf 56628540153895) (lf 56628540153895)) (node (lf 127007083520195) (lf 1035940071326974004) (lf 127007083520195) (lf 127007083520195)) (node (lf 1941709) (lf 1103478675661520916) (lf 1941709) (lf 1941709))) (node (node (lf 11611021453) (lf 94567329153068) (lf 6494001601647080685604) (lf 11611021453)) (node (lf 7449485359) (lf 1008900880973791272) (lf 7449485359) (lf 7449485359)) (node (lf 114912724033677) (lf 1035927976699265078) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007277) (lf 1103496271203270726) (lf 2007277) (lf 2007277))) (node (node (lf 10182836929063844724740) (lf 1116994970222805003) (lf 1044931881982099498) (lf 10182836929063844724740)) (node (lf 135802102669479) (lf 116556688949288) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544182333624451366932) (lf 8486457142587358347328) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3309861) (lf 828753600028393480) (lf 3309861) (lf 3309861))) (node (node (lf 103364428988556) (lf 119856096591962) (lf 103364428988556) (lf 103364428988556)) (node (lf 864796144299327646) (lf 9150503889449974857772) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510338129) (lf 981901273710936148) (lf 6510338129) (lf 6510338129)) (node (lf 3244363) (lf 7453178237092054122508) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074084997) (lf 94567060045864) (lf 6493947550754970746902) (lf 11074084997)) (node (lf 22542605918217) (lf 7379562404179991855128) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 1117015860944044084) (lf 48933703852041) (lf 48933703852041)) (node (lf 974947) (lf 1103478676735262756) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 123151745187851) (lf 7305703376888051138596) (lf 1433745)) (node (lf 16040583343) (lf 8456142888) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 900822186766958650) (lf 6375989319) (lf 6375989319)) (node (lf 3252619) (lf 6051162634893771505672) (lf 3252619) (lf 3252619))) (node (node (lf 10256632915856673923078) (lf 105562176782400) (lf 882802289893998640) (lf 10256632915856673923078)) (node (lf 105565532897432) (lf 864785690750517292) (lf 105565532897432) (lf 105565532897432)) (node (lf 135254024700054) (lf 1035933475868033088) (lf 135254024700054) (lf 135254024700054)) (node (lf 3375405) (lf 792708307113869320) (lf 3375405) (lf 3375405))) (node (node (lf 14966579351) (lf 9329164388) (lf 14966579351) (lf 14966579351)) (node (lf 12953559225) (lf 1008900882987483180) (lf 12953559225) (lf 12953559225)) (node (lf 15504007331) (lf 9150593986731289870426) (lf 15504007331) (lf 15504007331)) (node (lf 3514795) (lf 6494019602851450667020) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 123154362794024) (lf 7231916392896497319958) (lf 1368199)) (node (lf 12550758563) (lf 900803496814116888) (lf 12550758563) (lf 12550758563)) (node (lf 1044945627757707400) (lf 7379562420672666271798) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1728691) (lf 134705745018918) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 864791188308672523) (lf 936838888352776228) (lf 3288473609)) (node (lf 864788446912544912) (lf 1035930175722176552) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223433) (lf 8265123232001670463546) (lf 6510223433) (lf 6510223433)) (node (lf 3178765) (lf 666607517547266056) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462613) (lf 1117002667811340360) (lf 108863999901766) (lf 101715094462613)) (node (lf 105015911276699) (lf 819749696892747820) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087579) (lf 9150566955237920948296) (lf 6376087579) (lf 6376087579)) (node (lf 3424567) (lf 891787498916200456) (lf 3424567) (lf 3424567))) (node (node (lf 1008911880251703440) (lf 1008889885857480728) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 13624729795) (lf 100064014286900) (lf 13624729795) (lf 13624729795)) (node (lf 135805726957799) (lf 136347898544228) (lf 135805726957799) (lf 135805726957799)) (node (lf 3441009) (lf 7453340366678639755276) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 6272586620770541846548) (lf 1138821)) (node (lf 55528894308389) (lf 900803493190074392) (lf 55528894308389) (lf 55528894308389)) (node (lf 7822338331541218279556) (lf 918844280247222324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906660555) (lf 1103463281961631756) (lf 15906660555) (lf 15906660555))) (node (node (lf 352267) (lf 918828887084204043) (lf 747682206444732442) (lf 352267)) (node (lf 103915460010125) (lf 1116976278525476888) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 8043735279319965663286) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307161176) (lf 16443179096) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013707411) (lf 864793387331960843) (lf 882796792335859750) (lf 12013707411)) (node (lf 1499191) (lf 954875276826345512) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 9150485886046581620800) (lf 14295916739) (lf 14295916739)) (node (lf 3293463) (lf 693629115311538184) (lf 3293463) (lf 3293463))) (node (node (lf 120409073901723) (lf 1035944469373550603) (lf 999906875724726340) (lf 120409073901723)) (node (lf 69823216672815) (lf 7527172396562072010796) (lf 69823216672815) (lf 69823216672815)) (node (lf 12913153249393756454942) (lf 9150566957436944203852) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162439) (lf 1044916486805815308) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 864774700399067160) (lf 7674728321559367811092) (lf 872488965)) (node (lf 88859811120685952419553286) (lf 9150404799263056248856) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15503843527) (lf 1008922871206674484) (lf 15503843527) (lf 15503843527)) (node (lf 8523735143) (lf 134700107235348) (lf 8523735143) (lf 8523735143))) (node (node (lf 112711552835717) (lf 102263909990452) (lf 747687704002871332) (lf 112711552835717)) (node (lf 4228243495) (lf 94566456066088) (lf 4228243495) (lf 4228243495)) (node (lf 936861435992506508) (lf 1116992771602710582) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826438225983) (lf 1103512763877933126) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10268876947) (lf 900825487650652224) (lf 936842186887659562) (lf 10268876947)) (node (lf 105015642742935) (lf 1117012562409111592) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098995421161226388) (lf 981890278594658368) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260711) (lf 747672310840082440) (lf 3260711) (lf 3260711))) (node (node (lf 6375596059) (lf 1035951066443415563) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 954857685714108460) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 1008922871475208276) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211601) (lf 6272631652368769122316) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221601413) (lf 9328558120) (lf 7305649325995941199894) (lf 13221601413)) (node (lf 1333091880732508168) (lf 8265006119719660945432) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 128106595147973) (lf 8456536116) (lf 128106595147973) (lf 128106595147973)) (node (lf 811059) (lf 1103496268921569316) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 9328951348) (lf 8191147092427720228900) (lf 1695883)) (node (lf 35737416622121) (lf 954863182198259752) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027448519) (lf 8043699252721969889338) (lf 14027448519) (lf 14027448519)) (node (lf 3326211) (lf 7305541231908302716936) (lf 3326211) (lf 3326211))) (node (node (lf 12282159251) (lf 1035933474257109003) (lf 8781541988576371720240) (lf 12282159251)) (node (lf 1116998273120780440) (lf 981879282806980652) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66526963769429) (lf 8265060189303468556360) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522861) (lf 891813890416492552) (lf 3522861) (lf 3522861))) (node (node (lf 1843359) (lf 126452293746699) (lf 1843359) (lf 1843359)) (node (lf 17248559289) (lf 9150620983040286703660) (lf 17248559289) (lf 17248559289)) (node (lf 195719848542244) (lf 119855223963738) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457381) (lf 765688908372852748) (lf 3457381) (lf 3457381)))) (node (node (node (lf 40134926016521) (lf 9328951336) (lf 855785094336987158) (lf 40134926016521)) (node (lf 26941055131661) (lf 918817893578801176) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175202411205714526218) (lf 8265006136212335362102) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023543) (lf 1103490771766001706) (lf 2023543) (lf 2023543))) (node (node (lf 1187981) (lf 954863185621057590) (lf 828755801064947750) (lf 1187981)) (node (lf 105564995944592) (lf 918839882200645672) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085573321) (lf 1008908577824047162) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293453) (lf 6124994647185017716744) (lf 3293453) (lf 3293453))) (node (node (lf 10268876937) (lf 954875276826345483) (lf 127557308973136) (lf 10268876937)) (node (lf 855787295844155546) (lf 7527109346167288709164) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245001371) (lf 9150593976835685220424) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440955) (lf 8781587002582412951560) (lf 3440955) (lf 3440955))) (node (node (lf 2886000675) (lf 83571339755544) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 954865381221548084) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 1103464381204840456) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539313) (lf 891789697939456012) (lf 3539313) (lf 3539313)))))))
set_option maxRecDepth 524288 in
private def p40008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x92a36bc06b0dad4cfe38180ce846708cc11d48039036200c3315307815a4c1c3a04ad9872a2b6299ec06b04ae010c04152b98dde1d921d2c1b901aa039c35f83a5077e0bf2942c06b25721f443a08239002a001c94252b980d61bcc38f92b8a55f4abc11f533b8d7e0e923c3c7ed0f0d4ce606a80e705f94cde958872aa51f006c067928f0da51d563e88754a66b03ac2885333845e4cc610182a8a65f046c96f47a98f161ea239cc739019d4cb602e82952657080c11447058e0a033a948c365019e4a440c6532982020bda993c20125454c960c08360a64701ac07880ad010a4c8637786fa84cb0d94132531f85920ee298ec09f04c94c6e1db825d0e9220423b5c81b0ed54c6617283c4a62f042c1ed9302a62b0e541e053138f2a1a843cb8814a62320843bec81b0ef94c3e3f687528637497c18d530d82160bf2985c7c30f161c02984c755260f1f4437f530582020a6417b5303858e0bf2980c80d0f214bfe02e81b6a5fb16cc27585568db71f4436d52fb858e092a97cc76f0e931fec3a452f7860a0c5c3b88797102a0eda97ac4630a194bce9588750a5e30bb41e0480d901e2032385c70b019d4bbe96783168f8b206c3e252ed860a0c5a912c30506d11d363a6922505e1493e1e0877ba49e1dea975c30506294ba60e883bca5cf0c1c1cc8368903b207c40e92608e231c4440c86eca4df0c1493752e5820a05e404752e389c603b2970c4ef0b654b7e03a81d50666058a96ac30525a94b7604f864125b7099c067928f0e9d4b6640b874ca5af07fc2f582408e7b201c39e46ef900e1bba966c06f04b24b320a9c06d02a54aae03692aaa5ab0c5491f8368a5a7207c3bd52d1862a4b3e92f869ca433015490c52cd8082020a3b5c76b06291be640c86f8a597471c3ec52bd813e01bc0ff92bd04ce4b2639d92c790321d3a957d2af0e794aa603792bc8e731c0c40b86f68dc3014c02a81b68dbb1ea406786e10e191b4639c87410da21b7437587a725514b1638380ce8daf033c38187070da21b5c37587a325534aa404352c3819e10bc38392c1900e1e8a95fc7410fa21e9a95ec1ff04754aee1f68434a573020c0028150a407015c90152b7815a0bc437c876390321d8a95ac0a92567137407652ada55a033a958c8070e354abe4038706a55b1c2490a8150a557033c38386d70e3605623b3c6dd0ecd4aa6004842e8e2f205c38b528b80da4a2a953c165011d4a960419275819e49d437552a385a601dc198824aa5431fb4396529f82fa155a94ec31f07694a069408738a53706ec0a85299902e1ce294bc073011d1ca640c87288f3f205c3cf5295819e1c1c36b87a308594a4e06792918e524a3e40c8704a51b0f441dc527ba4f61c2a945c1172513033c38386d70e36054a943c11b02c51c7638e87ed0e7d4a160a8808325071c5c940c8170dd549fe40c8710a4fb11942a8527b847249e636e874084671d0406786dd0e1508ae1158023046549de0ff82388ec30bc4067876124eb205c381527381aa035c1de47f980ee0b4c100824a812b01cc04a46e58dca1fe2938c68124b61b0a8f5c05923d5068605281a0a3931a048e443b78d021a721dac3b701ce0ed23bcc67d082a14ea373c6e70ef149be1b486e98ef61ba4404869ca47f48fc3bd526d8cfa1aaa935c20b041a19e2934c67b0c221a9a933d24924b7496c40e526582ba0d22931c0b90989498634086c4a47348e43bd525f9016497640d876a8dc7203437187910781496e37488090d3d496616d83c0a4af04bc18b52558d2219ec36483510d55494e340869ea4a3483401d524f8dd21e32926c05d0459492e2c98bbea4931a24362524787860c9c922c78d0ee7207c3b952438cfa146c0a2853c8edb1db41e186e30f21490640e923f903e1da291ec303062d20164028662a47701841165239903e202291bc6e30eee0c9a91ac80f0ed948ce33391d6a4630b3c13c522f8c6e48b624684bc8a271b04327881d103e1fca284c50901b2144a915c689072e0c92914c54b0a8604b2913c073020e023a8fbc3f723ed1abe36386aea44b205c3b05223870e0e02910c68f0d59487e1c586bca43b112c7bc521b80f21a4c220521980e604140bf80908003002400280010996112c2168153242f1e9490ac7ed0e39484e22092118be617f433c520f81be039401d520d840a081c33c45538d26154c03c84e50881482e34786a6a41313bc07652078cda19cc2aa5205820a01cc0c2808e8f97205c3e5520380e611bc04952018b82138428851ff80e6041c04951fd80e611b404951fb82160f6c17e51f98596192a8fbc0a909ca12522acc5590cde154a8fac5c50d7947ce2df86bca3e31b2c35e51ef8aaa154c34991eca3c702a41f891e2a3db137c03c845d07de11028f0c4df23c147ae039810908d6024a8f4c1cd0b8213842d951e780e6137c2328440a3cb01cc084846b0121478e25484dd092947862328510a3bf1a142b6869ea3bb18ec33491db871e1af28ecc66923af0e3435e51d5841209e28e9c69d0bbe474640587db90361f6a8e7c669239b18ec35e450789fe141c07651cb8d02183c31e91c98d3a1b0c40491c7903e20728e2c6730cde183430482d50495470e342869ea383147c290803aa37f196c18a51bd85d219528ddc30707260d9a8dcc209059a094a8dbc2e9050946d627984f71b4d) (ReplayFast.packedGroup 6 0x4f5a904c2d724114fae393818ea7d30c141b353e7894602ba9f2c31f07654f8e38b82a6a7c30c5492e878f07811b660a992150db14c8e26f850a854303fc991429f85420a7c35e53df807210829edc7d70e1a1bac3d493daa7bb115c04553db810e002421653d98e66125c20553d785ae192a9eac53302714f4e0c19296a66f054c99b818ea7a34d5c38752b781ee09fc95b53cf83fe4a6496c823904d60c7c1b183b2a79b0634396826aa797483411853c9810e4a049b053c78dde021a9e2c4ed07de11029a5c0f7056209f49a5474d80ae4a5a39ac1ff00de0ac404f827d0e9a01343f882670ea21cd439e86d5044e089411c85d106061a2c1e1878f0fb6200c1f585dca7870f9c21753c1879a0d5a9dfc4b901854ef631c82a4a77707549dcc11b02c50a9e0dd811702a50a8e15386bb0545081e11482070c654ede16b83b8a76b1cf43e053b387de117c21153b18c6e1af29d7c03504610f3e1e7936aa75b0d8c1df83b2a757040c25b80c2a7530fbc211534b83fa010c133934b01054e9e31c82a88e9b027c13e81fd0e994e6695881528dff099c3aa86ff01594e3e3ca83c287e70fd41f98678a6f7017415084bb01854dd60df87d6a6d71a941ac536385ae0eea9abc71702a505fe082817f00aa4a5a93bc0f300920a0c93b534f8df202b299fc73f242a0562991c5112732143296bc69706994af634b834486974ac40ac4343868619c41a552bba57e10ba95bc03f01594abe08b81588e0f01dc383474d85621d3293bc09b256d49be04d9276a443026c9ba423380de08ca90ec06f255d484e342926ea41701e4909481f89a24daa368c0710da1154e2a9855484cb027c132481b81f24d5a40cc0a126c5168e26d85a2902f01c496b480f89a64aea403c09b2645201633d9220900301e49bd47fb81364d3a3f8c2b925791fbe22b921c810f01ac043408380d6020a044c06b011102160358084811701ac045418d813a063211cc06f047102c604d80b0816b026c05a4267813e099a0c7c09d031d064e04e8192886301c4218442f80e210ba056c09b015911fe050847e885b01c4216443580e210d2219c071086508f6037823c848301bc120423b80de08ea11fc06f047d0566036815882ab01b40aa415780da055a0a8c06d02a111f6050847c8903028424040af813602ba059c09b016509ae04f826a890702842414269813e09a20c8c09d03211fb633d920a811f01d404747eb82f64e3a3f4c80f10091f9e40787e68f5b203c3d64777901e1dda3a3c80f0e8d1f7640787dc8eb3206c3ac46d5900e1b5239ac8070e691c4e40387128faf205c99f46cf902e1b3a3d9c8170fd51e5e40b87b28f2b1e5c3ca47838f2e1e0a3b8c7970ee11d7e3cb875e8e971e5c3a547258f2e1c923eac7d70fa91ebe3eb87ae8fc71fec3f447df8ff61f7a331c81f0cc51f4e40f87e28f171e2c3f847d18f161f4a3e4c78b0f911f0e3c587c28f3b1e2c3ce47cf8fa21fba39bc7d10e6d1f1e3f687ce8f371fb43e346d390321b4a399c8190f351b7e40c87328cc72004331401b8dbe006a36cc6d900351b5636a801a8da71b4c00d46cf8d9e006a9b0c06f26c14a6e08b806d25354e9607e8053252d4bee03b92faa5cb01cc97253a38d1a49a2936c68f24d948c605392308d5f19ec35753a180ca47f28f0c10923c148060869200892b02a424a40c38146030a125c0770495094e03b8252849f01dc127424d80ee0932128c07704a109e60538278a3ab029c8ea46a78cf61a9a29ec67d0a79110603c844082c701d40b1409180e6024204bc073012d150633e85408a7719f429d453f8cfa14fa049c07301251aa633d86a88d5b19ec35646ab8cf61aaa997c177265d47fe02b91fea407042490151b980ee46e23a6c74d04cd4e7e03a805325c94e7603a81c902f6058a943c1c900ea05cc943539b8bb200ea3aec7fb0eb94b3607b92cca73312e48fa534180ea07240bc81628ec701d40e4817926811d3e3b1874ea39b1b2c1c591cca54f014c07e8073254d4e5e2d9930f8a461622396d30f0e594c1e086850c8f131f443c447bb8f161eea913c057244d023e02a808e8e4f205c3935277856603cc93b827f260d1d0604d80f30506012405646db80361b6c3a0539582020bf29c9c0a503a64de29c8c21f23a54e3e03b81c9066a058a9c6c1c901d94e2e01c8424a713080411747098876155a067c0cf0e121fb43e7859ea3cb01648f2538780e6015c049538580a648129c1c709019d4e0602b9204a6ff07242aa537d820e00ac011846701254dee08784df01d94de6087937789c203b29bac73901614dce2768550a683058c01092e4811f05d4047471b85960bf2383c06b019e01ac38388070e364d040a85371955a2aac1ca8abea6df027c95547a3819e1c1c40387a3268d4db63cf86eaa6d701ac05086dd26914da63ff93678f2e1e541e25365892e14329b1c3ed09054abe95780cea6c30ae493b535f8f421ed640c87b4a6bb029c16280ec8e0701ac0678703102e1bac043800704654d6e080935980ee0b1c076535788a613e29aac0d901d60bea9a9c32325094d4619192aaa69f00fc058534d81b20bf29a5c6ef0ea14d26264806b07da11342175345a68a033a9a3c06b089a10ca93dd27b019d4d1638386ef010d1c3638680ce8b471afc2d1534381aa039c17d5341863e)) (q (ReplayFast.packedGroup 6 0x41ac77d8eff1dfa045412a8734a96313ac31784b323ee15d42d2850f20d63bec836c115032141ae966808520d6115c83654af84d6499c0ff9058a94307a49cb5497879a072c1dd5487879a072c18f80d707754d3e9a786eca51301b4944547380ca08ba9ccc1bb27321cac0c6546180ca00eaa2fc5d50d2a19e23a7c2b105e21d3c98e5267856207f413e8266a00b03ac06c824d0046024a499c4e512653ee60e88379059e0eca4edc3792461272e1c8826306f50bfe08080c285f30bfc06b82f8937f48d43c849af874e0c241bd499f8732499a4c5c4ef23f125d62e585de92bf17bc427c7d30fb120ae36486bc884f10542a0436d9056276c42789bf0d8e109c1b689ae915f1b1c3f6484f884e16344d744279056276c427867b115e1af436389bf084e16542c9898b133e1de628e877891c70b3c1dd48af939618e4457884f12be04bc31b898b0b2e267c28e853b11c60ffca58495f92be26fc2c994a092bf20ac4ed867b0d8e527c35e899f0b2e18dc4c548838206143a213c82b13b6220c363842692670fdc2204427937e109ca434883a95e22bc4ba842728be04bc4e593bf133e1014a59484fa8be04bc04d809f1106238c427876f0ed21d749699461115e086c145484fa5da0c74499821b28e5109ea2f812f1056276c33d8427296a22bc31d884f0d8e1af4a3083870efe24cca4b88e2909f109ca5a88af0c7620ac4ed867b23b626fc213895f133e52d4457945f12ea20ac4ed809d01361b2427b80c1028a213c2b590051f72071c08681f6a96b52d4a2f495f8b26257c4df54b587fe04bc4e594b391c652c604d809f04460a2c3ad92350fba0c647e3c65f0bc5109ea2f882b13b6262c21385390b2a16444df89af0d8e52bc45788e300c6028404d89cb0842088c01c83f1046216240d48fc6a95f20ac4ed867b295b0e3ca3bc6390d79109ea3b898a883b10740128426a8bf277c4cf945f0b2626faa55c103018552a602f84b107e2107aa2fc9df133e257e2cb898b0c6e20ac4ed86c70cf6026c04f86bd071e517c1c688af0f02257c3ae828905ca220aa51c65f0bb920ae41594a3137e164ca5554a3905652a4a51898aa95320aca5494ab93be267aa54c58f135e12342c79443135d519628e853ea8bf517ca3254a7872a0daaa52c09b013e51aaa51c5910b2e26bca50c99f293f147429e549b818252360ce81b6868f1a5c1a354898d96171a4efc51b0a7920ae4e589df0a2a5284a4d899f0b2e262c2c989bf105626bc097948d10161f1429b83ff080a25d4280922e93bf5284a4d899f0b2e262c41589af13be1a04a44877d28be527aa46d48d2943526c4cf8593137e159c0f4884ea93b1234a21549b905626bc28e812f11c652744c58595137e526c499819d0b4a1612a4ec8e3028a213c41589af0a3a04bca4e880b24ba4bb4a4fc9332907067448ac48d0b1120ae097882b013216442c7898b133e19f40a18149028a213c471949d10164974a4183170606245428d86970a7619e41f985db007552764ef86810d3e15bc9fa8974a937517ca4cc77f292f48d4976549584e6488aa2fc09d013e517aa41c3012905524e2468582a9231a5c0ae8554a91f06742c2548da4a6277aa45c2cf07715226405869ea90f16344d78593133e521628e853aa9070c5c471548187fe1772a3fc1490a7d51f628e8582a8f70674a3cc5230b0951de2cb899ea8c3027404f838728c151d61c386bca8e70e1c4575471a6020f0aa37c1ed03be03b2a36c1450a7951ae174828886db027404d809f0b22163c4c5899f0c6e0db2a34c3910785519e139862e86db19f435e838f0712238c4578933060a0db43c0875d0516086c4415465871224caa31c27306f55186499945f91c65176182836c86df0c1c1cc836ea5d30b3c1bc92e8a8b701bc3d392c124f24b14008823aa8b3028426a87d6a8af028c07f80eca8ab018411754538df21e82a28c42f289f4db40435377839a04349bb480f80da203c90b8158a89b174c316544b8e161e241d15449808a1124217936d01094d0609193408b5f16bca23c5230b054b5631d84c2a3fb041c3f4c05923f9145e0bb8162864307041918150827709649a582b903fe01ac04f8041259a044c37586ed0d9e4a6496c927f26c24aa4135868b06420c8c2e892d506d204ec3bf85170fd1511629e8424a887148c2d285828dff0ae40ff86fea88303d402584a3016149ee04e806f057e06f493d543f83920f440fb543d839607daa1dc10f05f550e60218086a737176c9cd5437a8661ceaa1ac7a908594a4604f82bb252150ce963826aa8630b241e59420a85b50b4a17c3e107b21af2a16c1b323ea0bf417f80eb0182143aa15c4df08814efe28d853a853b0a749df54298592509e08583d105ed50960fd933d28474a0411c5421821e0bf2a0fc45f0881507603a81d501d9506e2e081f6a8330f5435e5417807e114c2519415810a504e99080aea823075c0b1540f8c6e18caa06c10727a701549e953ff87720eec1c493fea8170b2c17d538d80ea4e32a04c10f0a19501e1e8940585924c32a01c2bd258950061b282bb0e4e4b64a00801504d550061b281bd03194ffe1848380a7fb0f2c16482fca7f70eac0765379859207649bc520983b248229fcc64b27ef174c31953f58a361de29f9c3e708594fc631c82aaa7df0fcc21153ed89de) (q (ReplayFast.packedGroup 6 0x25544e285931349264e1418fd892ab260ca6889551326265c2c789aa9327260ca688992a9af08742f254d18d9249b2a67c4f30c9d243605480a50b0d241e483890ca59f471c36151df8152028c019801f0c6e533a486c1ef121a1a140f7838d014602940db812f11b24b3c9764907920e264c0f394b9014602941c681b7025e163442488d129a2477a4c9c5930b1a25544c954d58c9618d2a69c63d0d855346405925d25d9533e26184c10a02108aa66c31729971dc440a869ea993128432a54c78146029c91b82a2a98b177ca61c7df0edd530605180a5036d1c263498708a97f086c968c30325a1241e2c98907120552d61cc91c89307260ca5a4fe5850209f47f253f9a7f218c2a5ec80b24ba4baa7e2cfc504fe434a4c2c9850436088c43f498590be087446f498386aa0e340f786c90cf652eca5c86bd130616442c686371309260e4d585950c6e260aa5dc0a3005e007c052814b036d241ea5c858d120d52e605480a5296f14742c454b583ce0d72a59c03f010552c62f88678a48f037406882fca46f007c018822ea1631a148585139a46e208a858c3270d3e1b9e373881492cb1444260495581520294987494b807e021499087fa840f52c401780db02c605340bd8207129600bc06d816301ba079c1d9494b83ce259492190b11232252c2af81e912a942c692189030abe07a44864965814e0294858913b06ca45b248cc685060e0e4c9234207805e036c0b1817b29620374a5986bb0d6a0e3c1c683b30152028c00f80a7295e24644b288b3072644e47f68281040e4392a59c0a3014a4a1c0db54b1805e036c0b19243124e07a42c9892ca95f1a3c35554a18d1e1b243555497859a08241265487858e4e62a2cc05f0185513e5988b1f08062c42a0fc15d0a3614ec2aa855709d64a729eac6b1279b083c1088678a7330804126535f871e52aa9a5c4d107da10d49af8482a53b0fbca0f50ad82160f6c17b50a789aa0fb42f58434a14b17ac21950a38142134c3eb50a1857e0714962509f81ee03e486d509b82d6055a84bc5b90b4141ee34386c2a0ef042c839c1cb01d941c625786bca0d70f6c17c50638216415e0e680eca0ab0b1417d501f89be143280ec2c5051e406e1018278a03304143a6481d903a202280bc5e5202b474434e4efb80ea3bea807c49d09323e4a780cf0106bd403632890078dca2042780c68f03963c0278fcf9b02d63e0a78bc6350c6e1252780c1f70d8e3c02789c16702da41ea787c68f1e030d5c3554efb80f21562773c10d01fe3e62772c4cb089a513c2194119879a0c7c08c83568eeb00fc24e80ae8ea715ec23e422984fe08a2388c061029508a605693092639003626a82bd01ea127405786f725b21e5c23f8481001a0064a2c818b04d504ee37c80ae82330c7c0c08119079a08a405581b707120ed208cc31f079a04ec08c83b502ca045c1b193988d9f013c9ea45e9814e0b3c0764375a3ee0dc631b862e8277046418f83cd0cee19c40bd85550aae06040c2929d061e04ec14fc2d3049504ee94e8371063e08a40db830f06220dd41b181cb045201e427581650146515c15782c9053e1d4c01e805f0d9e04ec7738f131e3e3c4478b8f0f022607fc299827d263a1d4438981388277059409d45d188aa14cc2b8413b81ee04ec80e81130ba104ee12c8711027617a48514711a03e4d2c80d45e981ee096404186ed24fe044c09d85e88d9f01e42759457055e428478a9097215a429c84981ff08aa095c04486eb25b209aa2f4c1390a6642922e8c041213e426c1f5c4550a6617a4042422986ee0ed20c8c113022e3e1208cc31f03960f3433b867102f615542ab807909d6060408c819104523e9c1e7c2c9077508a6a4386710cee05ec2ab80790aaa13ac0c28165079a072c18f945705a60b2416790651e0641ec020822907d603e483c81a520ae04541e785d100be41dc22a8533011217a638881388ba3072c0d981a50b82174415294ab095a4e5a2e8c4b90a1d0f3e0d2829f80ba19ac33b8671241a028c0e583b506221d4a114c6710cd619dc12b907d20ba483402e8229079e0a7a1f5c17b030a19c433b855700f2072c2aa84eb28ae0b247818041063e0f34167906f05a6419415780a302ca0c041c883b506ee0c4418790570ea6045402e83eb04ae41721f5c09f03fe01bc04186eb25321b3c95483e50ba2179c3458441064e41f43ba845f10060fac83b41918396403c7c182c928ad046618f86770ce205ec2aa8557030206140b2949701ba0abc16982cf0322402c7c1900d1dca096407b831f03960f349b1901900f213ac338866b060219dc1c881a5200e046401e8043008a402480a920d07de00ec18883b48233020c376809f03fe01bc04186eb25324aa42f3868b0bd20c9c80b87751006046436983e507d6110422f901483230c7ca4383cd03220ed239ac129034106460bd9497059e0b4c15781cb079a4d8c0c2836306ee064406280f71e023bec77f811503fe4f320c8c30f06220ddc1b8837506c619c433b817b0aae15542758181030a05940e58391292e037415782d3036e1cd48398f0120aa418c08a906b259a16cc37585750e4e0642835c5c10c9a41c239ac6770ce215542ab875302ca1cd23a9c07909d600ec1fb94a08e6b19c433b85570aaa13ac33a803d00ba52bc3a887530dde4a84a5893970b82) (ReplayFast.packedGroup 6 0x566c8bb51ab85724aa2846c5bd1de63de42e0908ca3530394069850ca34f039406991a8a327095ca1251658d2e507a8aec2e910cd42ee17489469fa3449407b807900ee42ec7e8804305061fec9908082a24b0b6c12c956aa11b16fc22180e501a601e48d58ebb08aa115c8c991a70362550a2dfc0e300f21b2c846912522ca16fca10915ca2cb01e4a9a915908ae456a892c6cb01c6113422791250b7e54d48b05125a2ca46ba846d08d089a113c2e185c5235d423603c8077211a44942df9044a11b0acc12c908d01ee01e4acb816b2b3e07049a9559f8d8e222cace8886a11b01e403a908b211a115c2df9088ab2f170c8d54f799de6110c03c80732b2e5664acf959b1ef1567eacc80730886567cacd8f80ab3f566403984430896566c7be559d903a0edaacdc1812ace5512accc07900e63d7c7b1844b1ec1565e2de95918b823beaac5cf79088e3dc2a90c2552a41559eac795510c25553e016801d0cfa108aaa1c6bd235312d42865051833a2426184837c8cb3532c97645bd921241442de95471382110c07280d300e626542b191a90cb23dbc22295428cb301dc2de9547138226542b1807323523cfc03a8f0d00f20ffc350880b10121f148e385370a2a19642ab89c70d2e565c36251a98b7a551c4e089950ac6414422195810892113422180e501a614448cc50f388861862828c5bd1de6414448484f12a8e270403c8073005626542b190f3208941462de8ef301ca034c221851120a124262de95471382553c46a89c70d2e0edc48491239016448692e923ca0a301e403b8073005644848288f74a1e73ddc828d4552b16410a822c07900ee448cab39120a08743cc22b90f09df346a422b91ac9de73be403c80731de6411482084572085411603c8ef9208a1704ac14ef99df216f422190512a561134ac8559786462422ac8d5912a5a4092ac8c0772056562e12b8876a0a33be4227844d20a217048244ef980e63be4ac884432a56562aac8c0730b82562e77b844b1de91f563d292c1242a4b1400781528b7b16d42de84f708860394069807900e61f542888f74aa8714447bd47d58b7a110c07280d30a221f52a9cc6730cda155a409d5391e851f5627b954701ca038c03b80731e7a3dec2b4959113b217ac3258f7e8b7b13dcaa1844f2b161a8440987d50b7956562e585dcab270afc9a9555b84760c7caad558baa86113cac584f70886551c07280d300ee00ac288912928aa43dc12b8886ab1b4a6411d5543aa8e564cac685690aba27644d0954f11ca278433f8697122e48f4aa18768ab1b13dc221958cab2713dc22195472b1a56462b4855d1342563e349954eab1b039406980790a224692ac5c4f70886039406995870a224132ac4d25d0639561e22195470c3156162279178ab07110ca955581805a0074211557f8d021b02417c257105d55f6246862caaf718ec06084c48dbb1b7421a5579872a498223ec3ed08f94a2e0dd928aaaef1dac4055575843e4baaab9c2230bc955c600c800728a155be375879f0859514ea2980aea7c30c0c9f0556d85da0f12a24c3e7289155ae03c807700e63cecab4d0bb04b6440aab3c07900ee01cc22584571e75559603c80750aad558e03b80731e7a42f412d910491eb0bb447a556184aa095c7ab555f92ea5576a618314aab7038403c8075211e469419185eb231a4d8c8d9554b81ca038403c80752a9555661c8834caaaf3ba40b48efcaaab09640b69022aaa73c0c0b48eecaaa31a3caa7505980ee01d403990591dfe05b4805505980ee01cc0b581691dd53c8603b807500e63c840b59058aa9f01e403a954d8a36155aaa5c5570a4616ca8b2d42122c955263998408aa6f20bca9b883aaa8f3bec07280e100f201d42d9868f0a46155a99fd33f04815516014801d0295550e8e395418c7e1b02a9fc397249254f61e0953b8f2a209aa9cc2551eb154de11b884caa6b038c06982fcaa67096412b90d0aa63006421a552f84b220baa96c01d005608baa95c0e501a61442a94d2972a4f008c12555258de21e94226842d00120212a91d28302ad548615982328da31b4411d551f87ce111c216551d83f6546e160823aaa3314ec0a55517885e033411d53c789f24f1c3e0551580a603f40485513a41e1102a88c4ed0881543e2e98634aa1b18049cc550b896254261f88494aa0f04540c75505856e03cc96252a1a4d6092a0c6c36504fe4a840c68005002a08a2950c72f25421d5437e8265000e02b2a81c3890d7954062bd819284530ac411452af83764abaa7fc06d03861c2aa7ec2b9048153ee0e08158890b12142d754f981fa024aa7bd4710d41141e2e38efb0a0d26be1c289aea9eb01dc126803101d953ce40587db0bb953c61c286bca9df146ca76c6970cf1487e365921ea9d7015404a54e98d22539e30b86a6a9cb197c18c54e38d2e155218dd4e30fbe177c32b865f06361a72a71c76f10220c64a70c65b0d39537e0e585e8a9bb1fd432a54db891a130aa6cc6970aa1534691a87dd29460c5a9fbc6b3090e130283ac38f0c76030415449c5843a0b9414649ab8152029c9fb49a585b619424cbc7dd0fed255611b91188fdb1b243f6492788761832354c68d0d921aa2483c907124e07bc496492ba0ea44041919140924f164c2c68927297224aa483c1ef120e25544cb89c5297216344d94997920e)))) (q (q (ReplayFast.packedGroup 6 0x15b4a7b499f8d12267aa22c06528894a460de9290a4df01bc93745ed8d0e17b27f2c0f92a4908a607982289f8b3f947e2550581365412850c06f2141425e26690969dcb03e4772480f8386203a40fc0f9103d410e31c9042a87f042ca1f5529822a567aa0cc04928313de616395289de73bcc7bc5501837e5402a77c67d29dd429626c90a4a7cf03d49f355a3821e407a83bc2c920ed526e1c4949aa82f03d4a0b426585760992ad0c4d11031168e0e285a2902f0af440b4807807e201a9b5c20b26d545de0329176ab230b2c8fd5587872e4922ac1c1d926c50a76081829c8ff703c43fd55818d8e52baa7cc05329f155c61aa94a0a3ab0b348ea556b8bd61b42ab4c19d0b0d556e0ce85850cee0e02aa7c09d013e51727a9c4ef05a203b2795cf531e56096486c4f5384aa095c7a9552f84460a2aa95c19d22b15486100824aaa370c241a254fd843e177a143c85d050e0b9c31c8890a9935364943428790ba026c04f86390c6e224446e88c9043a0a1c3ad875f0fba1ffca6494d6a9e708744ba5425858e09429e8c7db0e894dee01a8021045d4dae196824ea6bf08041274f179e2e18ba99ec655200e1a8296fc0f70da14b3633b83489e030f34780528f87ce10c2368d5710da13be60ff94fc8fdf041c17e45bf8b7e3df43f78f808b7f16fc77c525b880e101458750a3807e428a8d4c5e5234f265c328519583f60afc11c5177851e4caa8acc51d0b09449607a84cf2441440e33c83f32177175c01d4fa98d023ea2856c5f92a21428e078934f01054246095858103412286ab482591141422e09192dea11318dc2ec848b0c5941a601283f12a31145e08d832f0a2d417e3498608a08b0804129504384e60a92800c63f0d86208c3bb87e7064a197c2f7495f8b9625d431f895e9fff1144251804b01ea132c1f3951f0f424b0439987c10812158427c4fe7813a045c0dd928e9e1b4b04216499580b211b404845bd8d06172ca79869c864317aca8d41b380ea110c2de81b306422654227844d211e54ac03a8321036616f44ca844f089a423caa185c12121265603a8073025e3c3422589951e153ea692d86c09e2707eca904edf825e277a417c3dd06c1156e33486650ab5142e18f8fb8864316f40d980770a16113c2268167105e469c894832103e654d48b080f7259a096415986eb253254b487b942503f6556a190c1b30a16113422791a70b7a0c8476f90ad22c13b7e03b912902ce54ba285c1b30a16111c22580731e263b7c7b64f4793be108a789c5bd0a1604bc4cad59113be551c4ca855d0ac62702285c44300e606cc8d38f7b088a142c7b7482f8366469cac3882e9e1319bc33b834c9dbf110c285c5bd025e277cac04321a34e4652150c11302a506ce19080790366110c8bb95912a5506ce19085bd025e110c03c8075005a007485690bb03663c4c8ad845722b23f4403c82a11fce03c403b9103092e142c376933d2a5a435a285c0f1008204ea0d9c4432176553c2de8321008201e407b8fa902ce044c76f850b0542411412c82b3259a1bb493f952d2086509418f8f09097606cc35e83df26d53c26016801d1e12107a285c07908860394069801d1e8e3be4892850b26be47d27fdd49f083d3b7e7d4816701ee42b4020844300f23b7c82292cd0dda1be47fd8ffd08ae3ffa7fdc02d003a02bc24b84209dbf04bc016801d1dbe3f464ef841e9dbf3f44a968ede9fa312a424b816701ee010404186eb0dda1be4a968fd1056602bc900807900d240047fd81c321453ea607b804100f2110c03b8075003a00ac834908b04b2115c0b6908901061bb437c82a11f5246a424b80b104f60a0c116905e8543553c072801d054212dc9af50bb864201e48d390baa60b0ba41e251a7ab22560a892c44300f23be48d38f78a17742ec22b8455231d42ee8c88453234942b61ed95349ecf0704ac94f479df212dc7bc4f1983661af2784c52d02713b7e89280792ad6228612b90d6864301e403985bd1ebe3ddc190852d00f201cc2998f6b08865602190c07300f201d47848169025e56841908edf1142069478c48a1825e5684221807300f201d47848169022606ec0a9871924fe0c8476f812f0272013c0268f6b1e52034c9bd807300f23844071802d003a06cc35e83df260a3d444ef90bb083e0304450432180e601e403a8f0902260c8478c81bb27a2567a190c04700e601e403a8f09022601dc79d80e301c200a40d081390e1e1c4c38b86fb0642054c7b380c506f202b47a3827b04fe42b47a855a180f201d4a4f85590b4a551c4cac9950ad22682acfc04702711cae09c87130e55566e18f8156ab331a4c2ad5419850602c21eec3dd2831565e0fd82388bdb18fc2f655678c7e0e5c83d45bd8b7a550e2cc8efaa4bf497c18b51ad81ee096415987d725121bac0028082a32b01e4acc9177a2ee113c226917ca2ef45dc8bac45722e920be03985bf105e112c7be4f79a32a11548d64ef38892113c8d045bf889e16fa417c0731f0116fe22691b08b7b3bcc2de8f79105e06c42df541f83fe08ca954c223235f0c74846d4c30bc916fe2218449089e4aa42df91af21194aa6aa78eb0a35f110c07280d30d7a18dc286508d889e1124226844323624664ab39580905f3bcc7bc807900ea00ac8469045235e115c8ba908928aa05ac8788181105d46be03c8ef90886) (q (ReplayFast.packedGroup 6 0x311ab3fc21f2cfd5976111965cae37088cb8d53af80c24ebab1dd63b16d15d162028d98ae870ffc2f157418f2a4c12b2dc5932cb5576611195d905155cfe10d8b4aae7b0d4c355573b844655cc145875f0fc15ce624496b6ae6f164c2c68db6ae6b08744f35733ae2e19529b4d3690ca95cc617491bd2e5f5c5c1e0572d932e1952b95c3c32e5326fc18b5727846e17bab92c023006a052a281c4fb0a055c8e1ff93bea96f0674a5b5721ac4a086c58b56b5833a5ad2b8fc105012d5c7610f971b8606557a97ed2fd0aa95c662b58d6eae2f1b943c9571585d20b9c580571385da2e32b85c56d2e155c4617482e716055c3e1738650ae1b149433c570b89ea4cf6173933cae1349fc3d052d7a5ae5c1e2c9858d18795c161768ab4ae07495cb80c05f036d5bfe2c685931b79238e1c088e306f95bf61768650adf70ba43284da99b8a165c6d456f9adea2e541768ab6adeb0ba4b7a56f785ca54fab7ac2e716095bce2c98595185d5bc661f859718655bbeb7896eeab6f56dcabf56f18b2616546cb56ef9b86165c6d356db90221f8c2f749278d26249a82fc43b20bd4b5eb6d8c3ea4af06dc07f80c29b6b057496b4d9b874e495a6c7cd9b1b6a16542c68d8eaddb356c2ca8d6aadd70ba437156e7adce5b3ab74c55f0ac6159c53756d99636086c5d54ca98b1e164c65456d5adb25b52b73c5610aca35fab72cdc50ad235c2b71cdc50ada2a32b70c2e72d515b7e1738284a0031a2480056dd86061a1419256db8b1e31228f7d28723dd5b662c9858f1bad5b5e3418c62adab5b2c6e156d385ca0f02a92d5251856315c2ae8c44aa4b5b4ca92856918415b4e6128563187d5b462c9858f1a795b3e54c8a750aba2a2a4b2c0a30152034406f8964908706cc4214027814a009cb5e56cdad6e0deab65c58d1b755b260869262ad8f1a04342868319795b162b48a1ead7f13d427b8c1ead175afcb4556c38b1a308ab60c4f50c9d5ad61c496b503960df2b5fc5950b1a30c2b5ec37d06fe029cb5b56bb814a029c1bf56b981a2036c0fb56b7861e0c4401d56b5836e03fc0fb56b3a7ea1442b58c2e7167d5abe36493a2a4af1a5ca8d46618a2a198492b56adaa7a1b0ab55c21b06295aa680683b6ad4f18fc32756a5abda0e5ca9e4db59b6a16446c85257a4ae14faaecd5d90eb55a8e10d9624ad4300ec1879102ad3f088cb4dc6812d355a76174822327c15a6e1db9699a3a6202c32f876aaabb196caae5697828a1502b4ad4c312e936762ca858d1b395a4e111821f156d5a46b4885910b1a369ab48cdd70b2a367a2ebc6950bae19e2b47cddd0b1a37a2b46c223043e2af2b45cc330b223122b3ec6730cde59f2b44c0bd08361312b41d6830b1a16546d05687996216346555685843e2aeab41cda90b223762b40cda30b22374ab3fc223156959f6123860eacf719d41bd5679861253bab3bc21d159159d628e853b293e59ce1f8967180c61082b37c21b168559b61ff812f0a7d5316a62831cacd70c241d7837aacd304bca4f56679bd616546d756658a3a598e03280610a7d59866de85911b31597e33d83090d2219e2b2ed2352c49327e64f858d1941596e5dd858d17791b8e371869cacb3087c72c5657872e4f82b2ac2db0789594e3ef94f2aca3087c9f0564f8446087c556564d8b1e165c6ce564b8b1e165c61856498b1e165c6d056478fba1e42b22c0650845590e2c785931891366e2c785970b26366ab20c58f0b263762b1fc6650cce1822b1ec21b16613de60838f78ac77087c55f563980464bea3e9c7d3101158de2e5868323a558d62af8c54a4b30e4492c5633843e2acab18d4c3063958be1848695069116062c08678ac5b0c7418a85351f8d55de1119577238558861c4819d2c4158ae349843b0aa158a6341869cac4f088cb12c3030629556e1c4955aac470e1441556218b0a19a435e561f870a0c241d3837c91f706cc47d561d8606584ab0dd4c30631586616d82a4ac2f13742e3561587220f02b09c2130629584610f8974ac1f4e3c413560d86120ec41bd5577860655dab05c6930cf15326a648558ac131a343075607a5da0c5c1818c70ac0b02a48e0853b0a7a0fc40a1803aac07580c6bd856f152d580e2b4856d14e1580607483baa8ff106ca3f55ff871620aa4bdc1b312f525de0d98976927f06cc49f55b9872e56e2afec2cf2bf707441dc55f98212024aafbc18928b957d601b8025029557ce2c68d328a07140c07655f1826a0c5aaf7c67b0d8e1af2af6c689072e1b0a0edc1db01d957ae0978189036d57a61ff957aabcf1a4c30755e5872a0edc91c93e8abc75504adbd5b71045490692086c2abc3043428855dfaaee1a82aa0c6872a8157764ba86512bb709542f755d9a46a0c72989d3130789575e01d83112bab149c33c55d387225672ae8c67302be04b2ae7c9bf07895736012822eab9725d468055c985ea0ab2415c67b1055571e07381f6a47f517491f92ea903b207434f55c5872a3422ae1c0e30075570628085c6ab7f184430555bd80ca1312addc4170989448e89191c2ab7351c48e155b7901a0edaadac63f20f556ce0e380ec918b06cc46255b18aba157c6c255af880a405aad6c2c505f956ae34786ccab53118c3078614ab4f136c91055a58d021a145fb559f86b23a7aa92c55d0abe30aa9e3c0f9278d063615a818ca9ef) (ReplayFast.packedGroup 6 0x236e07280e111c23bec2d9948507fe16f446d499d90ee26742c981e7108d267643b89a11df61664349867f0ada1a7c40491c70b262674aa089a693431a3c43b85931341401e2c98876938f401c34e49c1abda5ee491548d580ee01d433a866d0691198e18286628cc3497418286610cc521de46a887693730c1c1c9832491ab23544dc821f2a8e2704b4d89c6a8c70e1ca3155dd8b96208441188250fb61f9c37295dcb0bb519c139967aa8cf18e4a33573d869a19dc2ab46db83f61b6c8ca495f8d0e257a7f2c4cb1fc94b5606092d4a0870e1c821541981e65062a6dc63729b5568e23195a2a0d31a44363973c87f70fec83443a585860e92956c06d255950b6081942ca79f0ae49e747d580da1f52aaac2572aa94afe2f590a7257e08fac2dc5eb25760c82c2cc453008a021239fc73f0de2020c003823aa51702749455857ab9e4bb2c2ac2f505e603b2c29c10d25c56146a38869cb09f0b2c8315729ae525ffac26d0371ec6059c84055c9816e5722c25c0590129612631791d50c1d611ec0782fab08b028c05484c2b08702940548588b0833bcc7c057edafd25fb2c1fc15d292219dc1a3583d860a0e543b6583b8cde19c409658398ce24bf2c1bc0b90981009e1c480a5014e036c06e93ff004d60d607e80c2b03f607c69285971a610636079818cb0670e545fd55c381ba570ac18c6970aad60be1ca8a30b05b07641dc56ed8b0616242d781d301d9357eb7685930b2e357aae3c0d72b8d60ae0e381a09ab30c340d04cbf997e3562c14d10b04ae3d72c13c03b03325af2932c30924c95c3634b970cb04b16545645241872a49049754d918ada3642c11c1a730431694a3c564bac9630f42c88c2eb03f163c2c88d22b03b0c14c0e5809828a527abfec21b2ff95f8e2cb8ac899bf337c67b859119c1337e2c6859519bd575628d947ea33f1a4caea5135814a029c1c0512f872a5ff2896c3952da53f6e8cf918a932744b44c990c49f8b3f148978fdb0506431a6d4d7e31b51433605498089fd307641be4fdf8b262cda7e5cfcb226a3fa414090dc9f973f2c13e82831fbd3f2e7e5827f21992dae1cb839516d560761ca8368b0372bb42cb8aeeb0332e442c98b94b02f164cc0ac5951a45467e8cf86bf234536d61a28db506c12fde1c98bf6b0275fa4a7657a983365ea2a76c52329d960469cb8586b01f0b14165862eb01b45047f6828321c9602e1728260a7cf012c9f341cf839e048c0b1580987e200eabe7c3fb09291db63b683148d8b1b1492497ceb00f552c77d580585a60932c01c4eb088160061a68358997f34441c98cbeafff0e541e157fdada626fc97557fb832e1612bfcc0431dc95f1ebe3903caf7b1a54bf48678990b5ef464257f7872a319abe2c04101092b9e5738afb07262c32574c21b247d2b665748ad915b554cebe28f272a6642e2bfac21b04b95bfe10d92eaac835bfcb2057f383b21562bf8c0d701aa0ee289dd14921d209f489d57ef865e155abf6c6972ba95fae5d2855f17415fa618597e8af5b01dc07197aca757017c9d557e197562f542ae8bc2af8b5f84be257e9861a00ea574c39707322ba2bf3c1b310d55c6616a824cadcf5b9c535856d1ad55b9e2b3855f14dd46b603791ac990b333c1cc8c84ad9f5b9cb6797191b855f960cd8588afc7164c2ca8d98afc3096c12a8f36afbf3d948a5825922315f764d389e10abe271a571cae10b362b8abe9d1c10076050c29e57d18b3256dab72d7d32fa25b92bedcc45247e33ca932c69724c95f6606084c0afaf5364beac6970cee0d12be9cd8d1ba215746f857d18ac6157c6c057cf8d0e32eabe3d7c721095f361ca8366af970e4c52a57c985da2b3abe3c1671ed15f1688095331e955f0e18983f2af83018c0a557bf998a0e6463d57bd872e0e5463a57bb832e1622bdcc77710455ede08f81210cf15ed606c80e903ed076e0f281daaf67072c1dc57b1860a0c0c63754bda97a0edaa9fc2ed2a7d42ae1b290aaaf5f0e54ada57ad80ea03841dc8342af570bb443557a98a561612bd3d5890fe95b5e34e83b72dad5e961c993e0af472f941cc8bf8a7f708dc5f143a987524feabd0c639243d5e7e1c780b705ea0aa2bceca950aca35e2b30d6492cc100b600e802d00e601e42128472af373044b4f8d3aa98b088ca625799872e4722bcbca230ade3082bcad7950ac6159c5045795974215bc506579389561af2bc8c6930c155e3e8468314af1b12d49df578b8aae50442a857398cee51fc0ce9738af1318648c05787987616446285785833a1622851c28321455e0e549859115015e0606b80d507755dfe5ef822318c15ce633b94b92e721622114c04b04515df61cb83c0aef708748db5633844658cabbcc5a528f55dde0f48f00aeeb54ec36152698d1a1b1c9344dbb9b76163c2c88d969b7736ec2cb8d9eaee7100ca6b57718a0a13f4076576f87fe11dabb6c5951b59272e4e583c0aed7104c29d555daaba177abb4c6930cf242ee2ea90baaecf104c29f481d8d022072bb2c59316595d8e1c4819d2ec351ec2d888e2aebf1d643c756cb833a5b2abaecde92eb7164c6e45759a61613e2babc7970ded5d561318284aea7163c6e952cfa59e1fcaba8c2e72e9f0204130574d978e163c5de5641ac823712ba5cb230b222ce2ba4c12f29a157c618195f0ac77088cb1d57478b26))) (q (ReplayFast.packedGroup 6 0x11cc2a88dc523d263ac67698c3833a587ab65c67b2cb310ec30a4e498cf6648c0b68e0b06c20f6c6e185670ada19f40f78dbf165e30fc10f98c29b8705b40b4812f0cf619f4b2c98f72d9e370c59a8c451b92087c72481eb2d9664941ed97db1c1e630e701822b00ca08bc01c820320ea1092bedd2972032016472d56cb8cfa19ec6228dc9166a087c35c99291c16380c1e683db1c1a5b2c0d2932d1c02630c70356cb8cfa19ec6228dc9166a087c701822b0d721adc0db82a90312098cb6597dab2534e9480c8e211cc611bc2338e5f1ffe3972724c67b06c23924c498e0aacb319ec33e81ef324e0d842998e0b166a31146e490192cb1649e33d81ef06c23a8c74c8e0b03da26526e1c67b0cfa63dc6e159259d463a6470581eb1329648ec91867b0cfa14c454559238cfa648c2988a22b24719f4c91853131be27cac91c67d0a622a22c90d36d2a85647e256810309ba1432c8ed37f03da141ac8dc273135d646633286690b6205842aa45078d62141c07659179d660194c7c591585820acc74a591383f66446159823ab21f16d4287590d8f3e1e62c85c4b10849642622e84631d65514e07a9543093a514ac83ce1b08be383ac82c1c10541640e751845f1d31640607c9858b0a31a14c2858ffa6fe5594332866930ca03b2ad8cdc92b6237a2c7dc56331f563f66bd95b11ad963ee2b48dbeb1f319f49d458f78cf6158409a8c56a6ff199433481cd26fd141e2d58506b1eb28b41118a9e840f19ac35c8206aacb19943349564840f44d410358f38d2a0d32c78d7912bce10ec30c58ef8c7263b62e9862eb1d7087ca5e57278d165c9ac74d11921060c8c8b758e7a5f25fd2b0cc39323760f041319618b1cb19f48ed58e384464e2a137c26f2445638631e864ea7bf008c9ef58df843e4e2ac6ec4f30ca9636e76f92ecafdb5fb401d584f89de613ab96d72d0bc943ee24695688dcf0e6434288e10dce0eda860c4ef09ce51327f4c1d31fd13cc629197ce91c308dc4704813a182204c79850c1a182096412b90e0a183430412d9108a1eb0bb45594f4384aa3d0a878d0fb21ea133c87850fb8996136487d515f8996133c8af58d9807200c4015802307125b32c6bc20128a94ae6c50825b2571635628d98d38d2e05742ab58d18cfa1af2c67c59b2afd60d6029983496ab2e1c5aa821f1555524628d9490b19b277cc65c0630a7563261cc830706cd16062c08380a9571a1434e405b895a016ca5558c78c7e1a1c2895853814e0b44c294d5789120ff2641cd57199a0e64641556b89b255aac62c0f1010d630e131818906ca0dfc67958c1a1d6452c12a9118b17f100c2ee58bd821a171ac5dcb4d15aa088c55e58b98436087462e49c7938e1952c5bd8b717e2086c5bb58b7843e08745a958b593a222cc11188e8b143010cc5058b384b21cfac58c251049a0cdc93558afa41a5152c56c117031d62ae9e68278b153139c2bf9508b14f139ca8458a5841217ec12658a3a79a48c295cd2b905e1628612d8082b13f1bc43cd8570b13b0fb4268842eb13700fc0425899804262621b4c30706d13ff626784d91ff9626601b8420af8700e401b97c2b12f1e743805895871e18e4af75893820a07240fb589184120b34125588f81ae4a5ac46c1072605622e02a814ab11304140fb588780260064119553dab6a0bb4a9e588585964d348fc569985aa0942b0bc5a72c2e160aaaec3850b0a162427383f107525af29c5d38b0cae55729c5d6990d3908c6032938b0461620e0328230b103098c318587f89ce1252c3dd87b1422157c506587d97862f542b08a14b0f715b42b38bbc8f9b167c0c787290f9961e631f94b4b0ef18dc41549978c9e265c2ee58758d2a174c305544b838a1334a255873a38214eac38c4930b0561be0e2839f0ec1149e2938556a59756d496589748ec303ec2668760b0db01948664883895a220ac35c6c70d4d4b7e15992dea2731a2489c9248b0d30e241be866b30cf18dca815865a6ee137c2a852b3838e029408692b2b0c718ec17c528d83964a329a2c06b2689216e05380a30546216ac30c6012539617e0e182a0afbb135ca8f57b98996547ab4dc0a7059a03b2aa1c4d107da10b2a0ac455093e5052108c279042218b21f5c04107d50f261e983c90d7951c60e18158931326243c7525fa22a0c8c8b6512181ee021a4d3c27b0159251e10f955e922f1bc404248ff8ba6519a46dc19d0cee0df241fd121104119fe34788770cfe245c2b6855f11b623fc4a39243107d23fe43b867f122e15b42af86971df616644d388ff24570e5cb07958691ff23fc921883a934f5f749218854922f236c34f867101ca03844f08efb0b3216cc34b9763122e24d4ac3953b2ffd19fe46d867f0d3e551c07180e10d2e245c4f083bb072e0d648b6469f8d1e258233fd5430cfe1a7c40491c711b61a4c4d3895d2a82259a4d3c69701c2236c33f869f1012471c33880e500f201d44d3922b123615641ca85b32ec623c2915c0e501c201e403a9587072624ec2ac97630b65269ea38869e934306744cec38906f9263626c81fb30b526263be9224921f16f442548e1860e0c9246dc99d11b61a3c43b897727ea16544c648db933a1a4c43b81b311b625cc9fa85951311236e349899d11b61a5c07280e11df6277c2d9812f290a0ffc470830324be58a2470c5bd121d) (q (ReplayFast.packedGroup 6 0x663e0828ee71daa662c12d8043332566361e58f8ea5cb119c7cf4fe78c023e7a112d2271f120acc08280710fd23e6c7c983e71f1e06149c09205012e3e1c01e846f03f609547cc84cb01f65ee47f387a10f4e3e1496386df24f208e418f83231f2208941e68fb91f15489e8fe8fa105aa17ec1268023331947f631e92e51f0647f47c6998f333d47f6cc791fd1f2613647cd951f0f4e49e49138f8733420b1cccc59a19f120b042f581fb04823e3c19183db280a3e42ccfc105012e11bcccec64d1f314b96082817925ca3e64ccac46f012d4b967d0810503924aec7c692e5003e6654ccdc0eb33334c34ccbc3db1f1d6656039935926ba3e2440b8f8ab32703e40435991812e663e0c28f8eb31b48147c7598b88963e6acc4c3351f1d661e26c8432aa4f549c0495639ac72024acc2d5211f0d660ec48998186623e3acbfc4613271507e04f941ea407480c7cf597d84aa09647cf8f871daa19349018f98b2f717ac26c92c10e7a10bc00c8320b2f303ec1608259089a55aacbbcf830a963e72845d08b1f1d4d4e7c18f1f26a565d67fe8f8eb2e7096c7c35971a58210cacb7cf8f32db05f4cb5ced52eef113c7cd4ffda73a05ec0918ffd1f0a3e340df81bd1f3a3e441e68f012b063b9c95dc64d1f413ff60e78f85037a3e440859777287d205e7cf996b088647f47c9846708de3e547fe85eb07ce4aec40b596b820e65a404b4817902e0c7c3b1596982fa3e3ac3ec5eb07ce136421a422583fa09f4112931d29635264912437386e60e3c91845f78bee52c2b74c45f21595b9eb6989bf2d555b3eb678f6f089a4662b67c44508923dea543d6cf2dce5ba42b78569150d5f2e2b3856d1b7d571659b839515dd343eae28d509907320c68783931979470e65c8d530726342a639cc7319020e646654c73872e0e546384b8b99060e5c1ca8c7296d72dac5bd8393171515262a1854924d532fe51997cb14cd28ce5198a40990b321465f4fa7a38632e263fcc7f073233227d1cfa3050209f47d34fa39f4609fc82e587bb0f661f2cb3c54f0cf1431e0b094e2a08f431c823849f1f31431e25184991f2d430ecb390c3056a431acb3c2b10576434acb2c1351869658e707995d1c25654e04799531d3d65860128440b2bf0194212494b81e2252acaec05f0cfa642acadc7bf32b31ed423f595782ca0d82c85c3f13215567e33d959eb2ab19ec1b08e38b2a704f471c5951827a3b32ca7ce17027a37f2ca6d497290e0aaaca5c67b06b23a8aca4c05f31f1651e94487d5328b005c216582fa1d6446412b8f64946760bc51956098ba65822ca1c395072e31baca0c5b3302203b2c9fc533088e29aabfbc3972fed64f66538cf5072634eac9dcac52c9e2c1ac9cc059012564de0838096b107108c01c9882b26b008cc99c0390845582e28d960a9f8b0e547e259318cee162291cd1c3247246eac08c0df01b602a40529810b25f028c05386b30d6a0aaac96c385226964ae31c89aaa3b718ec8ed550f8152029ca875729860a5ca2911c8af03ed3c8e18491349dbb029c052830924453b5e791992b1dae09f476e592b84fe0a047924fc58146029c7e254d581be037405480a729a964a62f38434b24b029c0529917870a0dfa791cedb1e460a0c7a25903870e0a44164838103a203b2bbac3952eea5ffac00c39513125ffa6b5ce1b1ad63b2252fc5930b1e297c2d28a5cacb30b5c31755a9a6421fea879c44d08a643caab2c4870c594cd68e88974a1e7645c75e4d6b889a3af221cc66b0d7244d4483413daaca35ac09786650cd204f499a8439030e3a8c727c4670aad10e699a813d025e19943348e4f26fe155c21c90f29f8f1f6c3b5cfc70ed5393e7279335027a199433d86692cb2155aa60c3cd2b054d6e07c80f71d1d393e6b581851c9e04f40b2867b1c3639347498041022603dc9ad53359ad607940c28dc3266a386a879c6b9021653048795335808235ac09e867b324a079472781651c9a044c99a8ec901f24d6e04286eb0e2e64140aa8eab063e0f341ac53358cca19a42aa855709d65782879c6650cd619ec83b83db26b26002727c13d324a35ac33286690886155c2aa84eb03ca06148798e1b08ae57847644e2982260552103c1fb04ae08f20f2c67b0c323a8a09ecd6b02ba081c6b5817b02f2382c0208ea3324a05940f2990321e638a474e80f9027a4cd2714cd6b02f605e47518e0b21e6640c0f281c9324a199c332867b31fe03acc94813d01e203dc7148e8505964d6cad48510827b35ac0bd81791c1601040b283eb010a005c08a86ed0de2393c399927f0f360694206813d0ae638a4c718806b25319ec74c84690c3143ce33d90f2b20735ac0f2817b02f2382c0208ea3324a059433d853321e64cd675193351d3a03e404286eb0f3e3a8c33d99030c314cd674c98ff08d24cd2c81d9031d36132c21999278bce1852c92c1e91ad54b4634292d0b2472b3c629821d16c159beb49966f17a1627e32f8314afb719ec30a56cb88c61862724d89f0109370e33d86189ad7648c6e185670ada05b46b58e492fb65b2ac7bc21d16b95f6e0828097274a19ec0f7992706c23a8c714846f08ce3a747ff8e9aad9719f46df8b2f043e30fa724c105012e64a4bed4d6bb246370c2b3856f0ada05b4332867b0cfa19a47058e1b06c20d7472481ef1ad636fc5978c3f2d96) (ReplayFast.packedGroup 6 0x1894cb347c7805200bc03f80ef33ae03b42718f988b47048c7c287071f1200a4017807f1f421f1c07799d701da3e6426f84e109ba3e547ce8f970af6429cce785a28f8f3e840918f85037a1c1c7c4806f013a0334cf4922927064b143e392c102b6425c7ca987d214a3e4c221984b32d5425e0918f85037a00dc014802f00fe152c7ce8f9b0d7e168c84b85750af63e647cb942b0a0647dacf4c693024e049470f85d30cf148a6092812309b613647ce92291f291c1ecc48706afe7180c3038678a80b387c34986790e6317d47cf4707806a092a066c0cd055e00d412580cd0e623e841618706a51b056490b95428e63033415780352fe503367c482bf1f220acc7c6802f019a00a483b40cd9f120acc7c682bf1f220abc94682c11f4213a47cb84ed1f2a0fb42778f9d05723e2c15f8f91019a04441b183791f0a15eca8087310f76120a93ac1651e3e3e3c19993c08fa307147fe83331f21167e22185b9099a675c3e187d109f2125c7cf91f708be15d47c9908b0b3d1f2e4998ed50b721334ceb8f9f08be3e4cc2c908b0dd61bd43e587c30b3e206c2ba849723ed422e03c84430b72675c0e181bf038a3e0c7c28f91014a422cc2c86f50f86501427290771f1a10ec93a508b82ca422a93ac4e50c9a4f5c7d0437580d616e426699d70fae1ef440d9405092e47dc2ba80ce841b387c2a48f9d041a3e6c2dc8fa104123e2c15e809f099e675c01c99e90882618422184671f263b54035995b06ea148c935854f1f063c7c0e1927530b1656e26784f11f2e411ca0283e932b567a62728634b3cf18547cf567d861659f42eb59e5899e136426a8f991f2a3e5c0548800b3c7133c16192c4b14b3e440e28f9d02166292ca2c06f1f16027c7c886eb0dde1f5c8508f9d1f1e62967c881c11f0606f47c2812300fe3ff40bd83db065e07dc0d3837b0b4a0682a1dc2c52875521e12c9120a80b675c2788f97208e132427c52e385964b8a98bd3171f124d1ccbe8f8ca62f01141f384d9088e179c21787a90dea4b0403893171f1a03dc12d80851f0e3c7c99383351f2262447fe99a91f154d1e31e8f8f23f641ac16298ee8f471e8c0e28f91331a50123d1c44d33ae136403882bd013e4e0c3eb870d242a1bac3d493470f4617ac7c49487284a3e1c18f8043010e62947c1994528e11e8e04f82bd09b201c4ceb87a2a68f01c4ceb870d0f524d1acf0d497049a3e2c0fc99df857a099aceec5e733ba3e24163942505fa18541a88f8eb3bb179c2f5898b1f41676ea4b8f888fab1f5421659d99fce3e22ce6d2791df1465622b8f9a832361647c9407fa32a3e6403f84cd039a3e7203fd1951f32675c03f8f89037208940e481c703963b547c18f8503223e4404e82bf0646673495659d781f2660aceacf93253a3e7acccc0451f254fce22293f2a32b660c8ca81cb1f214656cea99cd00fe3e2419181b902ae01fc7c480e70e3e49e48ca825933323e328cac07f1f120c8c0dc80e72b2646549b080f71f0e3e2c7c6943b851e50eace9c4a90a19669607b9983844a3b5203fc1c9044a01fa383d9811f210e96300824c80ff3e0c76a99cd00fd082e7c58f871f1a0a8c13e8aaa80ff072c7c881cd1f3a071c7c280e700fe092cce9831f1f424a6c26d82c30e3e1c1c3c480f7074901fe0e58f91038e3e1403f80e901ce038406d820b04123e2c1c1836503b627aacb4d969252d01fe1128ed5339a01fa9f8c4d91f4101fe0dc80e71daa01fc9cc824d292e09447c393f11f160c7c12d99a51f42027c15e8f8d1f06660ca108f99334203e40e38191255901fe03f99d583923e0a03fcf9f0bf63e843008f9509b23b5403f8ed501aa039c12582011f0e096c7c682fd33073b547c7825b07b63e3203fcf951f42179c0dc831f02ae1c843d48433086a01fc0098017255a0b0c15e99831f21674e07397f3b36a09320eac1d52fe54fc67c3825b1f3e4fc47c659d18e421ea421945a1afba1684ce7c7c70f4967360e48f1e874b0e947c653f181aa039c2fd940b05fa525c1c593f0b397004c7c584350bce525ace4d891013e3e2ace3c28f05f51c1e08b809d0372039c38359c5863e092ace1c0f9268966460858f8cb307660c7c553478bce4d1ac52c2c7290e0944cd28f86a44f042c9c651fd89920fa423f50198e861ea494742259f3e66447ca91fd1f42670c7cd822509ae132c7ce8f9908de4802112c1050fd23e4c9138f8923fa3e84c52951f044a1e9c7c192790ec605e418f9019338a3e1acc8c467332167160fd823904aa670e7c795911f1966460829990b38307040368323267e4b14955873d002a090299fc00f00224cfa957c2410e3a4abacdfcfa101d6035c26784d909b63e647ca8f9d087a10ec2e98f170b4a1442cdec2a304fa096c55759bb9f060cfc7c859b983fa0ae412b823aa5034a0404359a19c3e132c2668f950a923e729d6c1631f054c76158827d25724eb498e5341838606fc7c18f852682668476a59b7b30246e4cdac5fb1f3d66ce7cc99b188c63e7acd7cf8f264e3e1a7e8c0591fa166b62338601200a1102cd5c073020e03b2cd4c09f05764b12cd3c2392502022acd2c2571f1e0cd47c4546187e65182cd1c1c11f1e0cd47c158a5855e0ac415982b71f163e24c528fa0b343662c7c680fb04b6010c04386eb0f3e667c7d084e92a863e5accfc64d1f19))))) (q (q (q (ReplayFast.packedGroup 6 0x1f47c180cd0386044478f92888e5f516cc4384348a4f01f40c4983b02b6149a381c15b1f2a01f47c18111005200bc03f80ef33ae03b47cc84e109ba3e744078f96877b0fb421a419189be3e620adc2251daa06442f3815b063e01f47c180cd006e00a40178e1f102e3e241918f911f1e0ef406281c30376053c7ce8f8509d60f34094812b1f7241dc7c58f8d03fe096411d92990dd61c0c04543bd902e0ef47c445fd87960eea1dec0cd0e5e06442f382251daa01f47c1815b06463e4440c8f9f032217f42f9815b063e00dc0108029005e00d403f8e1f2bae0ef240cc2c9059e3e347c599a504b2507a40bcfe703211cbecc1807d102e3c7c39748178322056c03e8f831f3e18042fc8f891f420c8c12c84cf1f223e347fe8f988e5f031c06581910bce01f47c180cd0222054c90a873f33b10d2e7c885e91f150c8603e8f83005200bc03f834a832300dc0c88441064266ca1a5d379021e3e449ac83231f110c860c8807d1f0600a4017834b1f3a0c840e08f9120ee3e3438ec64d27da3e82190c03700fa1c7476a8f1f33ae3e0c08881530642485426786f11f4261647c996e91f3d1c7601b8191244d0d2eceb80370322110403e8f830386133419092e51da90c8601b81910882110c03e8f83019a04441908153251248540018916864301f478f419386f23e2a0c8c07d1f06033408884c709d6139426f8f9d1f2e3e640e180a133ae4a241128f1f1da9056e03e8f83019a04440ad84c709d6139426f8f9d1f2e3e640e180a133ae4aaa0adc0210322056c7cc81932bf23b520c9c1931f1a669401b81910882179c03e80cd1e3e0c8490a98b333b1064e0ad8f99006e06442208029005e01fc0c9810f10024b8c9ae99be82b700dc0c884410bce01f406699d71f36089476a834b06423c7c22b8f8d0e3e48540ad92790de23e24383c085000e09021a5cf9b00fa0334190871f242a3c7c93c84570de2168c2158f88832301f41a592150de2089476a81911f12056c7c699b11f323c7c2d1d9a530b23e4c2c5d8611f3d056e01a807f03260b1c0ad4191844a3b541a592150de21c7c93c8443019a10ac0c88f8d018e064a0c8c07d1f3e118c22f8f1f03223e621c1c383010d10ae12c94870707001c11c434b844a3b54190c07d1f06044478f8154832701f47c1806d019a044401b8193058e0b241628f891f223e2c0e0809f06964b14ceb8f99336211042f394fb04171c7477c4193805200bc03f810b01d9056ecf28fa10c0a0932093c0cd022200d4955831f049d01f606681111c3e048c09281271f0a02740ad858b00fa3e8416582d705a20b547c68f911f163e24cd2836500de064c7ca854b1f3a425c7cb950109a64a4a0c9c15b00fa3e8416a8f8905a23e2c0ff802101ae0b2c7c685a302463e1416b8f9106ca04941c1858b022200d4105832103261cbc3aa826504f608b2190c02102b6035c03e8fa105aa3e241658f8d0b460b447c583211f1e07fc066823b102e3b5403799a50b16048c7c2809d0aea1c1c376870509a2132c2158f971f32521c8f199988e0f056c03e8fa105ae048c1688f851f223e2c1b282d50e0d205e0be92968b470964cb48ed48643056c03e8fa105aa3e240918f8505ae3e441688f8b06ca07fc066943680fb168c7c6934710321cec0ad85a31f1a0b1c7c4806f02463e141648f91058a3e2c1b281ff024a0e0c2c5809d019a48a438292031f2a17ac19088171f1e3b5403e817b14a1480e0ad85a31f1a0b1c7c4806f0b16048c7c2809d019a2064914870533ae3e6407580373362110240cc1231f0a056c2d18f8d05923e441628f8b06ca0b1c383cf8903fe0334a1945a38b463e247c78125024e00d419a9405049d168ecbe99a50b16056c07581231f0a027401b85a31f3a136c3838ed510323e5490185e7244f4b94220520390323e54cd280d71e263e1c9729386903366942f58f131f0e19349018f988e0f162c03781231f0a027406692c525821c2c93c87071f2a17aca9883208e0f162c0918f85013a03340ad80eb024e049401b8e1f0bee1c0e221920b1f3d17de38193450bce0114cea45a3a4526694cc1858b00de048c7c2809d019a4b142a58f952eee65ea2c5c15b01d6035c0918f85019a00a401780c5037e06f47ce8f912412089483b82d31f423b547c68f8904b2152c7ca97772ad5056e017802900fe056c0768ee70b163e84913999e8b17056c7cf8127024a387c2fb864a82b720642d18f910e0e3e240918f85024e675c3e38f991f42137c27084dd1f2a3e742c58f970bd615ec1128ed501ee3e347cd844f268e35d40ad84ff287d3ff6a188f8e9033168c7c888191f1e0ccc7fe4819898e03642d18f910e0e3e2403781231f0a0274066870b258a1c3493c92c10f7620647d0938309ca13747ca8f990bd6659c00c832132fa3e34cc682fcb2cf131ccc5842ea707048c7c2809d019a131c3838f8900de1c343dd88191f2e3e84263809d019a01bc38687bb258a4b049c1857b1f3a13ac2708f951f3217ac1f6842f09e611fa9c1c4c7006e0084241848107da0fa424b8f951f26108422f8f9e9033131c27684ef09d23e547ce88191f2d168e3838f8900de048c7c2809d019a06f42d187c72706131c27684ef09d21c347ca8f9d1f2e1eec40cc57b10314e0e2d18127024a387c9c185f71f3d4e0e32585a2a12f) (q (ReplayFast.packedGroup 6 0x1edc0fb86ef02ca6162845c4eb09ca3e747cb80a106eb117c7c98f9b0886089476a908b06e94a26c9080868e6f095c0fd80433326089c39b86f28f4701e40768033088106462f382c7284a06447cc942124aa679a0c8c5e71f3e525c7c5807f25123e8416394f503223e541128ed50f4667747ce5289858e502c17e838b0c7265320c8c2c7074a0642914c207244f010c940520382ca058a853c059252d4016049900532c1425e7c68f87208b0b14ce34fe785f609eccef4801899611149e143839f2a3e24159807133ae131c3268fa109d213bc7cb8f9d01420fb4cc5929500fa01fc0e18f83044a3b54aa187a70f5249e437a808b0706059440045a385b63e842748f9709de3e74cc583ed014201c4ceb84c7040208247c38f8b05624a549a0854983860714cdd43a58a9213b47cf820d841a0e922a4c10b00fe53d20abc07f09d6055c163810b29e9055e2758e1f1f1a152c2a48f831e3e168c3758717049e093418f82d302ae07047c8491788aa3e6a190c07d06421fac7c143218dd64b6448b8f910e2e0704acd80ef01ae0c8412999a11dcd245e06b93991f0e03bc03f833104a646e40fc931d1f15206602180ef010e205e12d9990901f096415999a500fa01fc377873d011610ac0b28f1f10030c7c0b147c787de3e7c32696e91f411cc67cf85f91f41167e37a825905666694499859f1f3a152c397871d1f211cbe7c181c126a50ece26c8f9b056e669422783b31f16027c3978f8932fa55aa397cf9b089e4c9c9af8f91066a3e0c78f81c1328d0ece15b99a50766525ccbe8f888e07113c22a8f951f26137c94e452780860adccd2956b010e3e24375807725b201fc15b92672ad63e2cb4d8f888767113cab599da86733e7c7c783b31f1a138c03f8225021a3b5419c82591f120b542fd94f486733e6c08699a509c61c0c19c8f8b0dd64b643978f8905aa149a19cc2251daa138c03e8e1f0e62022c0438f1f007a01149ce8f9306720cbc23489df27dd1cc622a844f1f263e542fc929c8e5f01f403f929926c20c7c9ce8f8306463e4416b83cd279d1c0e1128ed5021a138c03f80a705a2614c9c6807903663e5478f808b26da550c40b452780fe01dc2fd969b27323e2c9338f86877b0fbcb7443b3ab223e3a190c06b237241147c58f87013e0aec02192a484174b6431e807f05a60c847c5820b1f2a1804a868f8724ce3e341268031041a20047cc432189aa0c84a4b43478c720ab2190c79f0bce18041de8f9484170b4c1f6879f25b2135410592671f0e64a49cc420b89aa0fb43cf8f8d32520b4c96c99e104f6509a0adc1a11f0904ae08792e2824f01f4018801f006602a47cb8f9f09a23e542fc84632a2501f60ad8f950a4e3e1403e84d709a2132c7ce8f971f3203362bf91e880fb00a4017807f04163e7409583211f4213bc0768ee702b63e540938f89331600bc01483211f42082c7ce984f1f1a0ecc1128ed525be179c03e8f83019a01b4095834710324f6c0e093ed1f210ece1908fa1024e3e241058f9d005200bc112984f1daa09647c643218256082c7ce83211f1a01f47c181271f120d1c066815b1f2a17ac3e3432182b63e540938f8904163e740958029005e08949bb8ed532f23e62095c1271f12056c7ca807d1f060334095832107663e842f599c11f220b241678f8d1f1665f432691ab1f321d0c3d490a730fa3e5c8f18f92864303ac0938f8904163e740ad8f9500fa3e0c08880c533ae66947cc8f8d06420b2c16281591f423e2c38f85eb33990ece0938f8900fa3e0c066811105ae0b447c88f8b03820c8c9b7412b824e3e241058f9d0a4e3e1403e8f83019a04442bf8f97014204ac1d98fa105ae3e440e093508767149c7c2820b1f3a15fc7cb8575024e3e240ad8f950bd64d2a095c0eb04163e7403e8f8302220314ceb99a51f323e3419081590e321ed41d94127824e149c7c2812b025250121d9c5271f0a056c7ca85750afe56847cb412787660b1c7c699a500fa3e0c1698f9103820b347c5809f024d0ece2938f85025600dc0108029005e00d470f824b049a1cc4bde4347805200bc03f80ef33ae03b42708f98841700d41058f89068e0b4cce2820b1f120d1c169807d1f06070c0ad8f950a4e3e140958129019a044401a8e1f28e21c843d483b32556027c05080131f163e5c21a85e704a618ac1a08678876700d4381434784163e2401a83b3068e66947c682c70e071c0c2fec5e704990d1e7c885fd02b63e54088807d1f060ecca3887210f524ac41058f890386149c7c2812900da033401a92ab3352004c7c58435059a179c1a382528bfb056c7ca811100fa3e0c1d994710e421ea4958820b1f12070c03680cd0bfa4aaccd499ca8bfb149c7c2812b1c3e66947c682c73162179c38143b384163e2418f807d02b616642938f85025600d4acc824e841701f47c1820b064617f47c8420b8e5e3e340ad8f9507663e842f5820b00fa3e0c0e180cd02221c0c99f92aa8bfb1cbc7c6815b1f2a0ecc7d085eb041601fc18f85fd1f1d082e03e8f8302220b141648f8b1f220c8c10594708f8f67047c88f8f07964c321d9c72f1f1a01f47c181c30a4e3e14066811100fe0b2c3e3881925560c7c1918f9107a206641d9472fb306669403e8f830386056c7ca80cd04b21cbc2f58fa1101e206604f80a11f16205e3148f96901f) (ReplayFast.packedGroup 6 0x1fc1068f9500f2049c7d084d51f2e4ad4263819104163e2415999a5044a3b5412c83830e5e3e442f499be824f10d47ce819104163e2415999a5044a3b5412c83830e5e3e441068f9500f2049c90444358322082c7c482b3334a089476a825907061cbc7c8820d1f2a01e403f84cd09b6134c7cc8fa11f2e0b5c95a4383841a3e542a58f9d099a136c1c18f9887f30c7c03e807f02ca053c9d643dd89ba3ff21d9c5eb070508361128ed52eee08347cc819104163e2415982251daa0964cd2956b07070ce47d0420d885206441058f890566089476a8259334a01fccbc8383089a132c7d086d10bce08347c580a705a203b403a8f8307ba20a41d943dd83820fe47c8420d84163e241128ed50322096415984cb334a113436885e732f23e84214838303fe08347c882d707ba0fe47c1941d014a02a47c28f9707da203c3a887b704d6062c24143f983864fb47ce43dd84163e2404f84cb044a3b54226819105660964cd283b380d64f6a106c20b1f1207fc04f84cb044a3b54226819105660964cd2806b27b6132c1128ed5089a06441058f890566096410682390e864a643759487001250d2106c1c12525082e0c8820b05aa3e84cce820b059a3e2c16a8fa1032266941128ed5041a110c1d28f8707ba3e7c7c7846308d23e547cd8f93262e0eca1eec44305aa3e84cd282251daa3e7c23184691f2a3e4c26c83e7008a55bc04343a58086096c04386eb25b2499a106cf9f04160b3416a820d1f2a1804a15893307f218d2106c20b05aa3e8410680eb0322089476a83a5048a3e1c94a8526874b089476a825b1f0e09161009472841b089476a8f930892083410582cd1f16064416d824526be66f47c34245844a3b547c98449008a083410582d51f4213641668f8b013e0b4c7c882af0322091412d8f8707663e3a122d9a5044a3b54cd19344841b082c16a8fa109b20b340758191334a089476a85e70bea09141d28f971ffa3e4c02283e708920834a2843a588f618d2106c2251daa096c7c38f8f28e63e4c98b8f9a841701dc0c899a5044a3b54035807f041a3e6495a8f9701420e947ca820b09a20fb412d83391f0e3e3c7d09399264e548419a82b70bce3e447c181c10db90e961068f9900ee01fc26f80ed00663e7c30084632855082e1068f9900ee06441128ed500fe082c7ce84e101da0ce47d083a50886149c7c3950f27310e961128ed52eee21b2105c2251daa5ddc26880a1041a3e640c899a5044a3b547cf83391f420adc10586d7268a179c02193991f0d082e1128ed500fa01fc2a481c503863e447c1820b02c61bac0b2808a85931f3c7c7420d9f3e064410682978bf64aea106c20d1f2a064416d807f333e09342d194f4841b1804106860100fe13b4a7a41919f1a3e7c21a82971f3206447c482c70c020e920c8c2971f323e3421a807900fe1f440c884cf09923e847cb82cb015203b20c8c8850fa20f747c582b9013e089476a8f8f052e3e64ceb8f8d086a01e40c8806b00fe4b1439e8ef9063e0b247d082cb0e36260c07642c99f1a06441ee8f8b05720a5c7cc99d7044a3b540358885013e4b1439e8ef90e161d54386878b03fe1ee4164864504d60e647c8488587ba3e3c7c693fd31491f461ee8f8b03fe0ae41128ed51f1e0a5c7cc99d71f1a10d403580eb098e13ac2768f9d1f421ee43e7c7d103863e0a3dcc09f0e161d547f343dd844a3b541ee8257212d0f7614b8f9933ae3e3421a8079032201fc7c787b926ba0f7426384eb09ca13b47c38f9d1f2e3e840fd80a12a3a0b0493c888504651ee67c782971f32675c7c6843500f206447cf82251daa01ac03f8f8b013e0ae48d5873d24f21f3c3dc80ed098e13ac3858f9d110b1f44a7f8f828f7302a43dc88848f9f3e2c04f99d7044a3b5403582cb05923e847c898a533c51ee62f985f90c690f768228f8c852f3e3403f8f9f086a137c3dc8f8907ba01e49ae8f8b03fe118c28883391f42568c0c882f930c609ec14b873b258e677a14bc2f9044a3b54cdc8ef91f0e0c7c14b8f8f2bde0d623dcc2c70c0253d21eecf9f086a137c2318e1f131a0ce47d0807f00f24d747c582bd2b46125c0c881ff05f60b241ee8f91095612d47cb8f9309aa0fa423f87b70f721cf43aa87cf1df209ac1cc8644886b665c21a498d8a1a47342884435a1163e7c823999b1f2a089476a92e31f2e3ff47c984491f2a3e7cccd904725c63e5c7fe8f9307ce0ce47d0843513193ff623499d2886b3e5482383391f4213647cf999b0322089476a807f1c3e095c7fe82f91f0e3e3c7c8829b052e47d428881f708d205ec7cd8f931f060f9c19181c1086a485c84d52e39f2a411c19c8fa109b206441f69295085e1e8496382fd05f20b1413d8f8b03fe677a4c6c4d930b626340ff8f8728763e2a94ac22532d54a4e18f99751f05422e9818f88a08f3e547cc84cb044a3b5422699d7333606440359997208e3e2c17e8f8f05923e44c5299713351411e03f953526b90f7670f83dd1f1d0dd6226999283233e7cccb871b1f4206447c485eb1f2a179c30b844303223e247cf99970e363e84160807f00f2118c22f8f991f26422c9ae90471f163e7404f8374a08f01fc03c935d044a3b540228f9933ae06447c484cf208e02a4076854b05923c7cca28084a08f3e6426799d7044a3b5403f8f97208e656c1f485b508fe))) (q (ReplayFast.packedGroup 6 0x66ba093c1eb1f7100160fe931c8007004400a8f89000600247c1800701de089476a806b254a001402192ad1f0e0c7c14b400380123e0c00380ef01ae089476a807f1c3e027c04e80c90006003c7c58f85010608241bc86eb13b61c5c31c815107924f9200ac009044a3b5478f8011002a0f347c7401583163e3400a801100123e0c00380d7044a3b5403f8127041606ec0e18f851f3a3b9c11c86eb25320b247ca99791f42560c18f83b926c2064a164c00700123e0c77381c31f3a004432687310e3908e60038ee701de089476a91950115082e0c58f8d00123e0c11291ad1da9049e0048f83000e03bc1128ed5013e02740648f8b1f0a142c9424015800e089476a8259332100460039991024e089476a801104b609641648f8704023e22008c00701de089476a806b00123e0c7c881c100224b1439e92b104163e241918239002a53ea14bc201000e083606b824a8417049c0048f831f2207041128ed500d6001c07780110fae1bac14b8f9301ae54841058f868023049c7c880091f06001c06b80d300fa027c05080111f163e5c1068f87040661b47c982c9052e1bac94c82392a423e2211cc32304710b2600380d7044a3b5412c824b1f110a5e00382251daa056c773420d824e00247c18f91044a3b5412d820d1f120c8c431420db392049e7c88127041a3e22105c00701b2082a119c15125066282106c0073322083404f8f8b000e3b9c7cf8297292d08360048f830382001c07780d7044a3b5403587d7258a1bac9608233031608347c68f9302b6096c7cf8f872a1a4e647ca85e7100108ce7738006841b00247c181c1044a3b54035800701de1f5c37580d901a6034403e8e1f03163e347c7832d066e06447c3820bb31e162c7ca4191840251820c5c10b000d049e18f80091f063e440e0800701de03641128ed500d6049cac9919304b23e1c7cf8f8d021e3e640c587d7258a4ab4375873d000a0054c2c808504823e4c22685e7253a3e520c5c007021e3e640048f8301de089476a809f001e3e2c0a89177242a3e4c3789858824f089476a8f1f0013001c0858f9b044a3b54003800908ae3b9a004c0091f2a152c7ce8f9b044a3b547c681271f12096400380ef101e1f040c58f99099a16e427c87c7201e19347c98f9f1f2e3e840ad85f90b3d062e086800680133e340938f890566089476a825900121bac3cf9299252a062c1d9823b003210c20c5c0090dd61e7c94a8f8d024e3e2415982251daa096494c807d1f32132c216801904720c7c9ce8f8e8013089476a8f8d024e3e2412c800701de01f403f800902c60594cb7808a8013089476a8f8d024e3e2412c800701de034c068807d1c3e0c7c34b80091f3a15147cd844f1032021c0458f87008a120c90694611f25002615982251daa096400384d71dce662c1ba842b001250d43a1412780fa01fc093998902c5049e00380d71c3e05740938f950a8e153c950412782ba05947c6800701de035c1128ed5024e1bacc509984824f05740b28f8d000e03bc06b82251daa1e7c7c7996d2a423e1c12d98a10642179c21984d9336a3e82003c20d1f2a062c00384eb05923e72003c0071f3208347ca8079044a3b540c8820b1f120964cd2807f04663e442f48f8b024e179c8d592990dd63e6c93a93dc824f08cc7c8818b000e3e640c881271f06070c38e8f9c824f08cc7c880071f32049c1068f9504163e240c899a5044a3b542a58f9b1f3a49d422b85b90f96203c7cb87c109f21f1c8074233831608342938f948317062c7c580a7000e3e641068f9500f2064403f823301da0b4495d4233832208347ca80071f3213b495d418b800e3e64093820d1f2a06441058f890566089476a8259334a01ac04f941f258a179c377815b1f260fbc0c595112575062e1128ed50322082c7c48443101d056e02284533325001e19c820d1f2a137c03c82251daa06441058f8904b2669403f80070a9217a47c5815b0bce47b47c9804503161edc377873d01060fe49b0418b886a08347ca84df02b6179c22083e507063e5c093936508fd056e1c18f97041a3e5426f807f00f210d400385490bd23e2c1058f8903fe049c0c882b3044a3b5412c807d23561cec96387b504d60d8c2868497090215d40c5815a800f0e0c7cb80a1041a3e5426f812700f206441058f890566089476a8259334a01fc119941f000e0d2a119c19104163e2415999a507063e5c05082251daa049c1068f9509be09642fb8f9f0bce1c0c7cd4007824e06441058f890566089476a8259334a01ac03e807f04664874003831f06464a949018f828a933e44293c1c1038a65da21ac20d33623e521c1c20d1f2a10d41068f950bce10ec105807f041a3e5403c92b503220b6c7d0838305b23e441fb80a909be049c7c482b3334a01f470f921b33823e0c2a393cd007600f47cf83831f2208347ca8127032266941058f89056667047c1854b1f3a1afc0e2854707ee137c1128ed504b201ac70f920b09062234952448380fa01fc0b28163065e3e3a1c1c20d1f2a137c03c82251daa06441058f8904b201fc2f48f8b1f3e118c49985e71ffa46ac7c99299008a1bac48b9486824f08347ca83831f32049c2418fa109aa3e5c21ad9b112650e0e21a8f9d0322082c7c482b3334a089476a825907061cbc7c8820d1f2a01e426784c91f423e5c05492088907) (q (ReplayFast.packedGroup 6 0x608293ac3992491051e0a0814700753dd60e28f74a4cb19f4b054f4384b63d0a92dc1cd283549461c695c8831b06f40c6447d89a211f2922c49923f917de1a985f68f8f01cc3e3521d89964fca90dc1072c71482e078989aa40700fcc6251ef82f2624a441c4dd110547360b4985ea35b01dcb4d40278066009a8d2c6c72b81465628d98cca3270e24c13518f8a465bb2362d2610d8945de16092be804f007c01345d78616175a89bc45d264544c60309250a19f017c1f884b10841432626e99d29eeb0b0c99d4f6b8cde4b3219cc3392d9e113c22584471ed90ce619c8f6b08aa11447ba4f6ba31e115c7b543398672464284dc6c70b8d425e0a481432175422e237846d2af541ce1698250a0df0b6c2788654a0b705dc93647778eee0c92470c68b11c1411e31f8f82a08b1d74146501185820902807c4f722f91aa630886a8a01b18f4adb4ffd883214fa7f5d4f32c8e4c627f3c6870c7e5774aa04fe18c7663927dcd00d0d393e8e31f91c89f3b1a0434e8f9d10293e8621d86930a3615427cfc2ed26d13e763ca977c9f3718eca3a4f998b965c9a782c9df0a363c1429d4f978312608219cc33923493e56b3293ca9f2762f428685c69f231cec37c87409f1f1a4c2ab4f8da57a058a7c5c185012d3e26b76849101da16c62d897fa8daf0b9c36b4f878c6618b47c2c2d10c953e0e967864e9eef18fc19b4f1f813e4b6a407c80f1f463e92782d1ef0b8d3bbe08581f69dcf155c08d978a997f58c44ba45a3843e58c4a7e43f585da452a0ebc5cb0b4505de28d89df0a76018c210803707ea0fbc2a8855703ae05dc0b1851729dd0c662c983188ca749141924319997e0c643298ba10c222efc5598bc10b963b9c3fa87db29fa2d72773c5bb0ca932fe65f855f16ba32fc2af8ab331be2efa76ac595175d387e2da965a9ab31d143c7825d078208d4aac4cbf8b262f0a401c30710050c662c983188653148ca4943198ca62e8455990f5172229f43089255177e2f045b885cb0d1608dcab88a0d16ba087ca7e83030fb21f843b98771065205a418c4a7d977e2f0c55998df16b9194e2da84430aba15ac2b497e1141a55c45c890f50aba16d42b484432fc215ac5069571172213dc53e8653178a2f0455982f90caa1fdc3ff87470f2a5df45b893151702499411a860104be113c8a24a7d86a62dc45ae8ab3177e087cb1286550dca1dba329d57117222f14343863f0ca61fcc8e386c30d8257b41c88599307e2dc2519c04b0812625c05749db844619fa4cbc2230fb64974c4f85de931b172432b94d30c5d260e1048673122905be036806b02dd245e2b69252910b0d4ca574863b1be2baa414ccf50b26341240cccf30b26340a3e8c3052f1d1f3e3e787d11649205e03195f50845203e0558fa320b60a0c83747f9815609fc4c947d1a89e1f3c2008b168f9f496ca2747cb8d9653c23e3c10529bd1f063d086ed085a031c04247b987260e64690478b89ba12521f5c11507d51d4e26987528e630dd4265956e8e5f018497f472d89be156238ec6392bfd1c6e31982ab09d2542a2d4c5a92ff51c3631b957c8e0700e413c82d12111162e10f858b06391b762ed82088daf18fc8d394f28da318e41398387055519fe3ed925d29ca177a2fecc4b159a2d7ca798c4c8bef1a4435645a3880e17722cfc41b0a7d162ea6185e08a9f149421e85568a93490c6de45278d0231445a0868131be377a285c0811ec9120eb978650886b0e241bd442b8152139c82b43f987f209fc14090d50946436a1fcc3f9050644c4251913287f3432425190ca80ff01fc7f58fcd04fa3f821d9c50109890e0e1848d5886e761341b9901102da3c121b9c16b02d23bba1a5ca7914fa157c5404341ae3218ba19dc2b724ed0ce6b6784531eed0cde2e5899686431bdc37587fb09e66312164d8c925ce099c396818e852f045c99b4239872e5b4a112c63931de0a9431e89a4841718e4139863284131234a07419381a65b24086986d0981064605e841b0985062e31d97d882af19fcc034151899a07143eb412785ae41ca065ca33197e0e5c1cc8a4280ff01fc89b828121c101fe141827f219d01f602f90cc802b192c27486328013028c1c48008802304041489054801302f4c134007890e001631b944c8007000c003810b1f1a0ad47c882b11f160adc7d082b3336e3e22001c009000e03bc1128ed5000601f40028ee7099a133c00a8f9d1f423e243978f8f29823e42002c0111f1a089476a82591f1200447c68003044a3b5400299728023000c0088f95000e036406b807f33ca3e847cf85f923f101f6003810b00060c7c03e8f89019600247c1800701de089476a8f8d04b23c7c942407d800e3b9c00ac0111f2a089476a84cd099e3e747d0860502ad004600384cb1dcd0016100800701ae09347cf950d0bf64fc47ca4003802200547c480033302001c1128ed50ff2205c7c34003802a3e24008800302ca3e3c19893c08007000c11c86eb0f3e4b640048f8303763e1400880151f12062c7c6800506760d040938f9500fa3e1c9338f8b0412276c1b9834680fb001c77380d701a6034403e8e1f040206447c985fd1001049e0038ee700123e0c0e18f9d044a3b5470f81570a865fca002c007000608e437592d900123e0c0dd8f85002200547c4818b1f1a03bc06b82251daa01fc0938f8b000a) (ReplayFast.packedGroup 6 0x1dc44585d323950b8e1a1807700ea0e44c79867705c5211e0148343118a0d4c4bb81b310d606ccc6f896e90770c0c9ac4825871e030431d82ac86870d0c0f4954686e70314042434386b200a2171c07900ea60c2014c2e306e600a41a18851108e4efcac783ff121e21321a1c1e902ad00a61b982e30d3e00a4097807700ea415c4288efb0b322154ace8391072e0d0c41d402985c60dcc014886110a100a677d859900f201d4a9c852d0b2621dc0f4807900ee00a400e814b10aa40d4814900d109a17acadb437385c61a7c070807500e6209447289e106e604bc0d881a32e5224d445c93ad11c522e603b8075068658bc1c8939d13b1209641280e301c201dc03a88b9063e0eec46a925f2101235607180e111720c7c1dd807500e60dcc0d181b10d3e01e403b954d0ce2238c47a816b1eba0c8c79b48b981c201d40398373034606c4097869f00f2235445c891b2e5223c447186772509235646a96792f5920960b2807500e6209247ac075123241fc1cb893a90c307a48034825aa8a0dca171c07700ea0b8c7b588d52cbe5eb2171c86105c61a7c47a81b311f657b441286e52f56194247dc07900ee18f431f960912e523d6171897a90c30b8c47d42ef8d1a1aaa171c0e301a60bf434f80e100ee01d41dd82ef100a184407180e50c96034c17e82e31226218431f88f522990b8e34f88050c22038c07083bb01ca192c06982fd08860e5c17142ef9236222c176892a85c701e403b8073228245c48b48f5d22160bb417182ef2ad5255e2e596da8d3f1a7c4b348678e1a19cca49469f90ce01e403a8efb2a721664aa592ab0d3d24fe12d8f3e90cf24fc03c80751df654e42cc92ab12c21b1c9d1886712ba3f9c4ab52aba01a578c4ae500d80f201dc80695e6a4d709dc1c0521b80c65c020ecc273292a0dfc33a830903b24d8ca33505780e601d40c34ff18c5a18cc16898aa9f8719f4bdb85392261181e2af8b5c887f12743fd425380aa024a106d66f3245078605295b282830504124820d020e623417d8093003e01cc21f81e130a908360a08249063e53e40c28605200a01cc106833f020a05fc0e58093003e03b426384df09d6094a301c6b10b8d094e8c3914b1fea40e48418253230a0adc04d811303864aaa129c2531fe203ec7f1425381e603d48a3420d828209240c28073020a024c00f843f20ae60fa0a0c1850c0a401490d814103e647843014141a43653e48029389312205040c2807f0546094c1068055229640e48b98541230214cc87a8b908c0745fc8c3864d2295094e8028fc332961814c4886030c0e094c9354fc381d60364a9342538a463c5a0a0c46100b20fbca1b945b028211040758253248664ca7a3c27d1f850506a2d846100b201cc1f784230c0e1814c7c851b1e8e0504935950f0075516e230984aa86f0164230809307de118402c98f900e6034406c97e90882091c30194368fab165c6b2440b8946012c22283e7100264342054013b28e004c3ea43838afe0e0a7dbc09b01423eda21ac57d09ce5f3a1c1c383086a0682a28d9d102a5513e1c3837aa6171a5c2ab95390cee50da264c4c9093a13e498580b0a877470429f52c387ce4b0aa1bd70d2fd94b0e03884d92585051e0a3853e881b14cc027840ca86b14ac294803aa307460c3269148825b19cc09654338c760ecaa18cabd05d22c2a9c4c0572711509ea1080eb021d507e0e685c6a83b4c5c7c3541b841613a4a33540b80ba08baa02c1ff0572099a9fec6390bb609c431753f3810e480c0208002a7e30e1c13993a6a00b119ccd686010072401406b824ca40f481cbc84f53814e3d4a9bac09d26e94b7e22692dea7df0e141bd53e58ac6157c5d2420d841a024a9eecab70b262aca9e5d63b15ae4f0610e821f16d147be02c84248f8f184c8c046e1956e1654558461f89224f021a4c1890f8e01cc08293c3279602a437086750cce19b430f83c9039606241a48185304262221a4c3c9039601cc08280ed05a60624c1091ef06925d8c1da46e1831201cc08287c727964f0c054812713061b8431753db9ba215846f853cf876a5adc47153cba786072c2c486730c6a0b5c093981103de4ffa9e1c0df0922161c2c492090ce618d23e3c10500e6029c3e384910b0e162490486730e1a18b4370c6bb0c721b840bf9256a783169c2c353b3813e0ac4962410f821e14429d6c6710cee01e42ab52f9a5f209829ced60f2b694e0e10f96952ae94de610f87d0a6df12340024989831226222d1c5cb0b454d961769650a6a3146c9a853598d0a4bba9a8c53b31aa4d44a48535389ea19529a8c3ef30054d2e28d89df31aa051c1f7853aa68f5fdc66d5341afd200ec2ed94eea67f637c580533b872a4c024c4c989078548ae2cc922aa66f13a424a50c785da4c52809c5ad218d3bc6778816b20250ee61dc983ea6030f0c98083b6a64f19d4ae8531d8c2a204a98bc64928994c0e03293b289a702742bd84d3019d4bfe07894b2a5cb110c04352e38212665296dc58f144549de93b89de97ef2fdc60552cf8b2634ea096c12d21754b362918554a57f16545a452bb966e164c5a452a587260da2950c63f2d814a568e3907aa2d745ac8a0864d22e136462b38d90a5270e54a9e503d826a40f215dc2bf057643fa942c6710aad4a0e2d296171f25470e8f6953898e731cc8e152778346)))) (q (q (ReplayFast.packedGroup 6 0x18f442a858f30f235d42e98370a6ef163c6bc535d8d3a0edc3428c94a6b332242c78c8aa6973254649930118ed4d1e323864901d91ee69a08c7726821ee46605341a68e0e4cbfb8c94a6170aa4906940aa61319f48eb52b5aaea2c6a959c63731a14aae28d9000a51b246429e528589e2638292fc1951e21488e10d821d184d4826c1581b6a2bb457456351cbacea52da8e2c48d296d41be837957a8dff3fd401f80f10dfd4706b1282132205464e2ca8d60a31f088c3e851718cfa14f429d81492f8610828aec223155d45369e688b8a2633094c718ba4a207595441250cdad86309285dcc250b2a307a852c2db104922e61c788b891cb335c6c28d1b11ca323a84bcc2b2c6e30a2840cc1f0b22308a445c88b078141de30c8ecc9f87084c4ba401d803a3f0a832c01d28753d4e00e8f5283c300740f05063803a4c2a82cc01d286904b600e812c828f00740a35057803a4d2a828c01d268140d600e9130a04f00749e1500d803a4f3a804c01d212d3e2600e8f88885700742155007803a42ea800c01d2ed1002600e80089f97007495a407d803a01f27b5c01d28c13d6e00e986c825700740954127803a049a7a6c01d3205141e00e85069e8b0074bde4f41803a650279fc01d32393cd600e98729e430074c294f15803a5b32788c01d30a93c0e00e955c9e0300749594eff803a619277ec01d309d3bee00e919283b700740ed4eed803a463a76cc01d21993b5e00e9812875300741d44d5d803a5f4a6acc01d2ee1334e00e97e893c30074b9c4503803a140a4ecc01d2d6d274e00e96bc939b0074b50497b803a58124bbc01d220525ce00e94de92df00749ae4967803a418a2f4c01d0bd1258600e907692bb0074a2b493b803a51ba49ac01d26ed24ae00e9208923700749c940ed803a03b201dc01d0075246600e91c0922700748e2490f880e29a247dc2df28cd23d62c98d1891e30074060957b25aa4acc0db48eb8782098c16d907491cb0e4cc28486390c62fea46dc5d3309123561c69876918b098c31748b98c760304155488b85da2c5a443c58f1ae52206668858f19a5215642a8d5d0b1e356a42ac5910b2e35a20ecc38703b12136139967b0415212e00e8389033a52dc24996bc908719f41c4819d296e210c311837e908f0e2446d97849087170ca81480f901e0de448a483589de4e5a407c637091a082431885d327d91c861c4819d06fd1a7e3fa96fa8cb30074a1a98710075120eab496210c46556a191c38929190bae16f867885c752e416fc01d27350996176848284674c14b8b96fa845b18dc8ec949283670cc4c48415981ee08ca0abc049050207f4056930904c9039608595ac81c70f9c20440e18b32574a069c1350cb101e612a8e0480ef3cf479682551ea901d611b900080e718e4317401d803a055a014d0271dda095c811401d83de54b400e80e100e600a4797888b2a6a3d5a014c02901c20964a9a822c8053007407080e300ee42fc986888b220d007600e80e101c654b49868029045a096412d8f208053038c070952d261a01dc03a807300523c0c034ceff04aa3bf2014c0e301c254b4407930d035e068c440801d0d3e01e403b807300d200a479a8f3b1e223b6479082eb05be02740dd87410dee1f5c26580e50b82558a014c0e305c60384a96880f261a034c0d781a3005201cc41a82551e2a056418f83231e023d320acc117037601cc03c8f5101c206cc0ac928d0e321c8479592c70f5242947ad86291dae50147a2483581c60384a96930d0d3e01cc1768f24901f007407080e300ea01cc82c8835261a203c12a9556906b05b40b582572011203e03a80732aa508b600e80e100ee08b40b590dd04ae441a116c07700ea417412b9064805b3b5c7e5816b101d00aec35866f0a79007607080e301a601dc039801d005600b417e8835102618e41164835908e0b8c42180e10d3e18444268835072254f442a4835805a18e441a402d85c6210c4238887072200b441ac84705c6212c014884301c21a7c07180d300f201dc03a8073003a00ac41a82f7045a0b9410e8813216e1a8c308973d2a6d221e42382e3109600a442180e10d3e038c069807700ea01cc00e802b110e20d417b822d05ca087440990b721a61a8c308884d2a6e25d419587db1ab1221e42382e3108600b633d807900ea0e3c77d95510d1e155caa386c723e6473c016488180520b8caa3836090f70e24828486b87222682430d2990dd6521a42bc4cb08590d0e2ba849481cb01e403b80731e82135c79d40e181c206cc07288810686221c308886a908f0b8c1b0802881cb0394070c84705c603840699222908f0d0c44340e58686221cbf380290cf61a9443d85cb108e215c8ed80e4908f1a7c03c807322ba211c9b4878f09e21f6ca40847281cb5f9c01486a50c72039406998950a1e63940164847a60a1a7a1a1c0290d320d84171c02900f201cc1a18353108e0b8c430888710f6220430a976f0b79222e03b807304b6095479f4861805600740148343045e0b8c1a980e301a601dc03982fd263921463ca956c85c700a41a182e306a61a7c42889cd10f60bb4371868113a5214634f885105da2144014834305c60d4c34f886111ca087c1e0878f10ef1f6c92e989f29f9218642882e30686637c34a807900ee01d4a9c91cb11d52146014834306a6221c171869500f2) (q (ReplayFast.packedGroup 6 0xbfe14c82fea7372acc1748b00a38b148c2d2962a94772b3c2af8aca946f28ec2af856d146d41fe365944a9fd34db4c4e4db7a0fe05ac7ae4c83882a13120cfc19f1906161c33b8fe89907067c2c44b8b9716320a6c9d64d1b2616446db4d47a736328a650cd470b2634d251dca3b0ace3282413c827238a368aa59cdcf0ace2a8a531cd370ace298aa57cdcf0abe37baa48d63518852a5ebe58a96a91f490ca38548d977216545eb54718d2610ec28d8ee713bd51beb7996f0a8d336bc2cb8dca993351a464c8597194151a62ca8593192d4b3e9678d4ca8c300dca2dc5252f15515e65a855f194d319e1c28c66a897169478240e18d320382a1dc63b31a150de76f9122a86b16b478252ab8cfa4aaa9f6ccff0b2a338a9e7c39716394f0e2cb8c1ea76f1a1418181350ace53329d6c56f0ac62a229cdc58f19554e4e60a8595181d387e70f974ca59b164c58a51d78d96475a6d2d2cd1b4a165c6e0537782425f025a2cb450b262cca9aec0d701d6143a809c51b20254d66601839518290d06a4b8340a69707449db52f38b1a164c6dc52cd8b2616546ca52b5a8d221ea54bca970abe2a2291ec4111ab9484e1399074a38b165c6df51838a364efc4ef91ed299116c629185b0a2fb084431851718b26165c591514dacfe2b32898c67d0a3a19e2866cc3b212f165462c5001b19a00ea7cac0550a7d35d633e89191e89358e1d783b101d933de33990090a79336e152940b055133462c7859319ed324e2cb8b2a9917159c2b18a1e9913465421093be908f14744234c8783ea03b24dfc15f20c5269697589bf2629218e2d384910b0521560a1803a908f19f47ca48278b2a164c6c9469b887663521cfc38730b90b26292900081c3218c1cf869b0592086407088272d3e07bc85d91c52199209e0f791310b2a16345cf91c51745038642a8827091a43ec0708846904f209c6af485591f25a7c42a48f99842163c61148559742163c5d14827aef221521d0d18322f90e7e10c82c910c61a6c9ae83bf10221b9441381ef11f2184c1d08509073e357a1d0c2731172084c9c59096873f4d7431c82732f3e490c04b835d1eca44f48bf809f073e35f427a8d62873f03e440491c710221f8c40587db2a8218fc2e589752b2a56d4266972700a20e841cf934491fb0d748c048f9b2562692413c36311f223f44138651239256dc32782b501f6512a633c3a91e29269631c827311fe5e7c4d2469b991e218c10c82c926ba202c92e8c270d365c845d3469ba6ba25c431c82732f3e1a6c6c188ff134b191c32483a901da0654c8b469b9012471c40886e52a825a9c2cc84f12ab6522434d8d7290c7218c6c3488191fe0ba45d342c9934a0b24440821918ce239468b8c0d2d3e2e3413985912716344c10988b898cf06741c483b718ce3034b4f8b8d190e0e44139837e990f0edc40491c7239256d431e88ff1a39319e40491c7033a0e24ac38599291e19dcbb049a591020b2468d88e5872e4c02164c8810432361c690935d1016205492e879511ca30b4c7192d1247a2eb4109812f2206359c2c882c891cb4d74405925d1ae230b4c71923d0b2e163c5d6812f1ace526c6bc4881991e325410c888111ca54ac2cc8be72b6e5a7c4138b6c91cb322c5f383b727165a7c408859104262db43728c87104a209c4d24881991e325410c8c8911022db4b4f8be691033254340882717ce4e2c7dc859704260b6c4128c86904f18f431f88ff1921200e2d292cc86d34bcc1534367892618b215cc5590aa610f449940d38ace034a10cc219057236146498d8d06ce30ac66c88031aee0c9c3b492b4864f0e648e392d3249216641938368900716340f78d7e86cf086492182b9076a33646498d8d07320d6c8b786130432146c34982b9185636144bc867d13be46549df812f028645c44bb83ff25520c4c102914d17550c9e0c491588593527c6bc42b984320ae41b38803104e218c1cc83070d0a4d74a5a959d1016202432185990efa1dccc6492e7064e0c940c481bf022e07fc1644863985a637c58e4827a6b23252401cd87191e309c1cc92132b3a06242cc915903de35cc3c1c58d1af50d9e4318cd6857308643dc88e526ba202c404877d0ee61e0c9a58685060e0da41b38327064a062415c81bb022e07fc401959d0b320b268ac959d06d215dc611969f0591200ec288d208f071ee4633985119811a6e2cd8d7a8a2b18f4c784219843233646498d8d07321a246b785151aee209c3c188808a2b163c6b7421999a214546b88d6d191230841cc83b724264e2cb4f92f7296a567440581bf0aee086408a86430efa0b2228accd11aea4ddc34d8cdb060e145434085970a624bbca92949d183d14561cc868124a6165c40e880b101216643be877325ce63240c482630b0a145440185cb272663acabb87f12db94e4e4c18c1e8d37334466d9377060e1a0434d858f0a624bbc61153779aea334466d935997ce63ac56e4d7599a2336c61392f711ca04d46b4c1e714e1336e64a8c2d0d0a0c1c97781350b2629dc0f48d8099a333446338bfb19b61a2418192ef0b2604d466a81e91489209e41386c32b6a165c31e8d8926de3592440d2e70312164cc108d7e8d374d64440869b07324ddc6b8469b8d0a1a6c405877d06d235d46b88d69133f15dc4cf4d75860e1a1434d880b0efa0d9c1319377296a) (ReplayFast.packedGroup 6 0x2d945a98ceb8c7e3e6251dc3b710164974b858a3b2d4633aa51dc3b710121dcc5e88b7717b20c0c51d8237064a0e444ef814910962f242cd95e2ae17314c5148b632e1630d2a5fcc5f197252fc5ee5769986a5a8c64d56db8c2a43aa5c3d2432ecd28ee5bb86e7170d181ebb4820d0c0e157c51d96db2d3e2acabb4c5e512ea5244a5783b710165a7c33f85331781181e106821d043e181a9f2c6992a4a5a7c9f2576783de5d8e8b88f3b83de22de41398df28dd22767318e7704ae386a072c2ab01ca0ab244cc8b711320e5444e4f29a97214747a244c981ea13220a3c51b028d22864508f3b1e515d86123834caea700840a4920884bf020412f424384865682ba6c3df0d795b1692196c5144d5d2e597858f16715cf6248893aae730ba487a573788d2171a5d8c58d17615cbe2d89251071e16bc7c48f1104da0a925decbbd0b2e164c5d957278d9a6392822d0450edd532e34294cb2d4556a66198569183d4bfead492fe83a7074c0765721a1ca442c12a9140ae2f086c9684a9b8abe2a6a1b3c0b701764d1c1b3570d8d7a07a436654dfa9be35c42b38a76ab8b57145805701b0524392b6dcdcf1b962cdca798bc48e3709c438d5431adb650c2b79cb4713fa158459a56f18a061312b76c5f32a71531e9d292e3097d427606880dd05fa531a795cf2b21394d869b092c9a5925012b74c5d331e13cee4508f3b04aa3d42b6dc2ed2db55b4e24380ec9dab0a14baf96d2977b3b545de42ff80ba0bfab66d6cd2e955b766d38d970ac22a02b6dc2e7173504b633a812cad9f19cc3165355a6aa66aab66c58d0b2a2c82b64c5010f1558d690496352e055b0e6ac84c0ad6f0b5cb5b4d0f9a1e37dab5ec62f0c62176424a56bba92a06a4368437580860dd2a40c5c929015adeafd982d0b090d9e79780a705be0d9c01d56a18b9617bab4dc4ef1f0d5a5631f96faad034a94b3791ba9307098c4c1563580be58d2858c307072642c2979c59319fd37566648593198933b62cb8cec9b834bcc682cdd50b1e370263fcd05328631fa82fc5d320bd59ee24698371f1159be13181891305596e242848d1f0d59561ff9594aca31664305c63d10cd0eee2e9837123aa182a0e8c37b07760dec0e88380ac9f24ec366564d92664f14316564793be4ea2b1dc0bb2411243e535890f14e1186e2ed861aac7358e41cc8397198558e6634839518f1186e16f861b014e3cbab1ad209018603540d05631881e18dc2458501097958060ce8529092616226a6c0eb2c011c0e2ec87032c1534166828d4d072632d2b17c0d701b2192a30dc2df0c4e186c06e920e8eef1a243618777104556c6c7e98fb2b615886c9e95c1af7e0e541cb8c6aa20f18dca0791070c5946d68da95c09b6f36dc8b655118c6e13128bec4412a2224cc075917cac2f073c9dd837cac1f17ec31750478d0e411a907c5d91e5e483c325560b8916503a54dc567153558263118380ac0b1e2c8fb8470a7b74f6c55245af892216baafcd6c70d39467e30c919eabcf4efc1f78c88abaf18dc4b282dea33f2a1c8c0519d89c214327c0c25722513bce77998408593174c8cf82c900753bae2e992649dd33ba412a8eea9ee33e047b8845508a23df27b8cf7108ae4672ae9d7951786159450a55d1806e108aae4c0e1163546869a388da9f0346848d884531f0157066b284f51afd568ead18f3685df1b2417755b3a22a05ac83355ada2fe45cc2518ff4ab47443c2269112ab43005431755618216611a883c2d104f142fe79791f9002a17649074f2f8c5e18c405482de927f24fcab08f2f04b2437249fd107127e42faac5c0630845561685c8fcf050243fa779cef32b1545d6ac28f649ec345fc7b2845322e53d7e8ba8f6108963d7a8bac44f22e9566e0848096ab333d948bf844d22f1564e05180a9097d5646086850eab1f1d141305583915e55f628d89df0d1e4efc22f8ee6aaef1a5c0ae88028fa71f4c34e54a38ade2a82803d45f200e3d12699ccf72cf1349e69384071a654bbea5192eeaaeb029c05182aaaad755ac2c985971a4d55aec0a8d329aaf355cb9b9752aad30e4c978556396ba164c5b0555d8b2a3372aaccbff0b26300aaabca250b222882aa8ca230abe289aaa6c21f2c49552e567859315952c1658285931601551e41280e51171551627990baaa6f18548c05535846e3062a98d7e3159554b6b27993b043a2d5a837d06f104927864f089a0aa4f13dc5d95359a6b23162a89d8e316e13bfe0758efea82b03c4a0a50f3888643caa1ad01328694dde29c9376909b0e1c426525b821a496a7dbc09d1f6d543628f97668e371c6c31741938172064a36dc06f0db53c0ec218f0287f700dc1fd505b8d1e416a7a6c0a31e993bfe06f8efea82b012ca0a47cd837e1f327c4c5231f111cc622687308ff30b6c3fc43eb82da0faa2d0c4d70b4148a612b9228a57303dc95c5501821a63fa9f2d3e52fc13c56b5d8f14a7cb5fac9f28569177953ee6ce9680a9eb46648ab864d234553c61f98063084929e6202840314f153961cb916ea9bf158c2b78a8ca9a702f403354cd9b96164c6f5545b9946164c658524ba4962f426dfc037087a516a675cc9b0b2a32c2654cceb0b1a33b264fcca9193d355eb9b8dbe8bab164c5a144378baa10dc20785291aad5306c128acea2e345c45978595163d512e62a85931885))) (q (ReplayFast.packedGroup 6 0x1854c608ea3230a32f41e48ae328ae63a280ac9ab29a9181eb6390150c0d497e844837104ee00ea928d34725c1470e0f78d91120e079c92f91c30ba64942a67c5db0bb219d431b93ef001218ac26154cb8d3261ecc718c3faaa2159c2b68c3ea5c318dc1b8862d04ea5b4a2d9c6370b664b84ab24835891a1c3487d819d033e20d28e1c5d30ce618dc2468915034a073ca6d91c30981497e0f581dd03de364492f822d8c6e12343868209268e3d4c7908f87045a161c0d293f6a4bf532caac964124be327a928d2512997638c70f5251ac82590c9288c9e9b23364484b80369b2300dc10995a50d3a202c3ed85e507fe4efc6c854c18c72232c90482950c6618bc27497cea7bf00e4ae64d9183de51ba1a5c6991b220d2a03ed3df313201f2a5fc213072252364c685de94ff29fc62c5391a7223beaa40c19d1096052490d9464a8af073c0b1831113394f9634c93e52dc94fb6a4f819d2c0252dc0a489d92c1149c61158036996b32d4a2b856927ea325240ed2712ca22072080c38704e6410c3688b2f014602fc4ec8f151a9a04026d1c2131b454f0605f8422a76b57b4b289586a72309dc78a4b7b8d021a14ad298e316f5213631e88fe901f1234105884d0ce6203a98ed3b10cd24b7e3339294a57f147494ac70d292618f4be8525f876e202c3be94b5319218f41318370a4a3310cc3c8bfea30709cc47f864903a143064ba92950fb1425e109938aa0cb08dc62d50278612368a7d0d3bf290253ba7a6c2632ef53ceec6f8ab09bdf59a497b4da3a8c6496482146e387220b6c3714d758c7a63ba645c5d31e8930be13197cc967318e4a3a4a89ad4e11142f64a7fb1c62f5a53ccc8b2f2d29c653f8a89080229c2487ca79121d210e421952a91e30e3c4784b2384b22c8a597c5d92c15147e28f976a89a706fc2694321807e0c82486cfa1230519664868658901f203c87d4b2389964b7a373c0d9204d0e9607b83a4820304047a646e18c7264ac8608f108cff087c9684037806e19fc59196670dce1b82591c67f165e2c8c595859124ee2d02597c67f2f0a2c8e01b98df0cfe36bc6ba859124ee377a373d8df257d1b86c6f8b2a8cff30bc0f783b710221b9440580370dc20e2c31c86e731ca64bc5978b230b2a19fcc75972f2d9919fe31c98e5325e1f6c576821f2c6e179433f8da319c92c8e01b8c2f165e1b8431c86e731ca64bc0f783b710221b94405838b164637bcc7585912e5e2ce26f7c63931ca64bc3ed8af3043e179433f95cb1b470ffc097822528ca14fc13885212c762462597c6e10c721b9cc72992f03de2cbc6d1972f1b392cbe2ca86e10c721b9cc72992f03de1644b978dd28dcf30bc0f780371aea2cbc373859316452cbe2ca859731be2cba6bac1ef104d30be3708bd18c72410c3689251014602ec5da83a9283619d416f819929292c8e67098eb1645232e105941b09291b9e66e98eb163d123e3428ca6806f00dc61d90970d9600dc61d86e10c724c242cb8c46806f07bc370946f185e1b840f7848f28de30cc4658ac90c7249441db8809238e0e2c34c9043054a0ab45fe8271017624643738bd1006e18f43149347319e5eec61840378ba635d401b944d1db206bc83246e795921a645f498910dce52d461b863d2dd1123e37081ef28de123c617c67d0c7250ba5dac273109a645c1cf84e924bd123e31c98e5325e49441db88110dca0e2c34c9043054a0ab4136827101762ed4247863d299e5b04adb8c25159e16647d08bd0891f165434c8acf17a2174c6ba944d091e07740764bd1a92e18545e898c1069e4e925e8d49726392ed6c488bd10c7a18fc2ca8bb497a30edc40886e52d824724601839917dd2ed634c96e918a92e1e33e97a0947718e4b9746e194761b845c398e331be2afa5c3c6e1187607bc84b46e194761b843408b87176a5a7c5e88ab131d64e445bf85c92cf12f460f7969f17a2165455b4bd1876e202c10f8edf0cfd2ed65c38a3b176a07bca6083b710161f6ca654bb596b607bc2ca8b60970f1b8451d8b872d3e5dc4b4f93c0970f51bc6f7831f2a620edc40587db043a53cca6b85b510221d243ac94bf185e14bc17396e12dbe4cf498d82610c82206c9da8ef8947728ec0f7966694771b841db880b24ba1d6451d81ef170e2ed410d96ff27da26bc13196de976b30d42ca8c5294772ed40f78bd08dc307bcb8b8a3b0dc232f251dc1ef2e2e28eca468f3b2e16638c4088c3b0dca5dda79dd8e318b128ee51d81ef1e765c5cbb4969f2f1e30cca4795a92d7e4cf2bc7d717076e202c3ed969f2ee61654a478c24aed307bcb8b976931be2d6abb4c1ef2e2e1654106938b16c15c5e5c39717076e202c92e978f2ed22ed2bc7c3b7101649742ca820d18a658946584bd18b2a2f42bc2cc93166d3cee79d953119795dde1739352aedf530cab95531aede5dc4b4f9530aee32ac42cb8ab2aedf2c942cb8b30ae2f317c65c971717b95d9ec718c46ae171a74c7195a4adb7101c2018d70a9975c8ca6b54bf843a1d6425382e705194f06c6f8def96ba165c5ad4a3b83de28ec65e8b870dc31b84b4f94c0997b2afc5a798e315ad2e1e5a18aa38b2a2c9251dc1ef170e28ecb6394bf278258dc6f78cbd18c62f84551856d299528ee5c381ef2ece5b1c1db88110fc61a641ae8a3b2ede5c2c10e96daaedf1a6410f96daae17) (q (ReplayFast.packedGroup 6 0x42faa64c61521c1530617c861921c1524e1ff94da910b2d1c2c98b34877341a406f80dd01b602a405288850d6a4e5c79183b8a923087c10e8b58a8fb087cc7b5433ae961634bb253e5917220941ff82c5284255ea9ebc4f12e594c769678b050dae352669b85931a914c5eb428b64a5fb18f49b7523d841a164c97e821d24794bf69ee821f2ac5415e28d85d720ad45368a6967f043a2d7a92fc6770616181a91ec223159532f665e89e5043e28028efc5e128f9470e0a182ea8c0f37c430351c18292486c29f4ffd890e12f26f8c1491ff90e766f885931ba10e6e1cd839d0ec1467e20b80bd29b5422e31b848d004602f488384c10ce64804a4950099bda16546d843fd8ba610f424583fc9fe718dcaa889150336186a1fec41307f9057e0af90509ec3147caea8d5c9ebf315c2c98c449a9734e42c98d4a9e6b13ccb964f158612518a77dd6db2e89364631b9493091a1782698c8d90b1a234265ec2232e692f5e34c95250e1252425c5cbd70b262f124edc7db13b659b4ab94b7b8286414240ed6d110392a6eba38c5895234d1c1b840e3b21a038a123c69513be10ec0a490090c1a091c30345d984e21762084c109098929e631c8145071e5a5cc04946d0832104433985211232530438d4a6381765d4a52fc0bf082e50ca45bc8b722e128e623484c2942310142018d22852b2cbc209848b052a130a362c3a72a35181e91e8f348aa70e2431b96892722141631b8413091612f21d9c2df0e190e8602c842286b708b431b869906b60e841c783b30a021864ca591f48767551c84e86372af6062c2d6848709164dec11782df04e24ff410283b320ea3bacc4243b38c6e59140ef893b301e533a1d0c3a106b608b434c82f90766154c280850501c218642b7924306be025c8a58f6504561b144ef90eb071206d412d83b5019660344f2455387420ecc1ad822d0c6e1a64b44924306be07b494b8f1501c218642a98f611ebe06c4b2343b3845a0be41d0835b0d3234c41af83b30a02038430c97950ac65c548a545ad817a56f21d9c35b03da077c1d08d310b5a477c34c8a110c0e0e241d94a118ba64d1cc78989106e11b161ad867d0c6e47d22a9c51f06b618dc95989df0a364a1c0d785c30aa613022d6d79531c629e21d9c22d06b60e848ef86370b5a077cb1883b30b8e181c4ec8a9b11c5181e1168b7b0d3a20543ca8809238e202c3ed86072b2a14bc77d96212b69181e5318b8b078516b605e95ba87670d6c1d085ad0b5608b4a4e91df197a08b45bd869d1012471c2cc83b30b1e159c52f8a951472559c54843b3845a2dec34e8809238e1a6477d96210d890e861ad822d0c6e1a641d0838f01824274aa3959f23b6181c1af8d910a020ecc0c593f7082a105c9bd848d0e222842303c22d07421a640b283590c0e4602508ca1124110e861ad822d0c6e1a64698835f0742364478ac415084e06bc1d943a18d3208b4698835f05f20d6c8ef8d910a02077c0f69537268e0e826c8c6992f1134c60f4835a95371404b188637034a06641d993f7082e2a6a65ec9d91536066447140b98c6e1304316940f01723d4a65ac19907012b8eb00870295370b7c92f93d727211786b4d862c8a07122c01d435b845a18dc34c850306b61784aa3821315c62a6c9fa8c3f25a228da571d727233d2a6e060835b15c61234a6d8a9b03152b8eaa3937b01824fd41c78711036e48240ca8eef27e12a6e2349180942309cc9f88b2f12c23c5239ad3212405178611686990a060d6c2f0873527ea5e2239ac5e10a064fd44ef80e1277e04bc2b7856907fe5b149548a108bc3178428194cb0e6920d60cc8f2e8a07490c28180c1071e08b434c8ae3106a1234a6d818b0d9a476c98e994b08d25b9241acae3153620d42814ae38a061a64116835902ca181c75186cd23b5181e060827b092e1864221908b1fe6252c7b1450395c6490c31b85e127ca6044303848d262e16c4281967a95c7490c39a85e095371a0465a48358d3a08b464f92d7102a1e54405925d238220ec298881dabe634c239ac22d0cb2470c40e95c10b2631fa32cc389290619cc41a45e19c3e638c96b45d9af5219622d9ca9b2dc508b665e822d170e364465e867d045a18ec060838d2a62202c3ed81dd03d616cc1ff841512ca4ec4a179075104a09b410980ed0bc24fdc24385c909c618b22d9cd91197a08b496a957b09ba4fd4af0422d997a19f46c8838d045a18dc1e499250b6619cc2ec947f272116ce33e81ef0c6e0f24c928ae2845b07ac0f381ef03ba32f433e8d91071a1a6448394d5082a104c20d809101c216cc31b93b107be146c97e94c90ba61a4c775822d1fe21cd425881b6a993184c8be9598a5fb18dc90084b721925784a49920901d6138c01a82790c6116ce6c881ef29aa32f420d8413082a241c0ee814303464a1c29c863705be24542d992fd29921a4c8be5561896a475aaa8c6372cb553569df8cbd9b2232f40f7869929a954c61db86a10d3a32d63428cb4a9ab0e340f394bb03ba0d748cf94cf05e63c4428184870315533e31d80c120ea2094138826d045e105cb7852e1a7be40d25dacbb527e1470e53f85931df75d9c5e24cbd83de36441c686990c6e470c0f3835d2976467c57186670bb2176c1e48efb082e533a571c69903ce0d740f581dd045618dc1c688352ac216cc97092512d32) (ReplayFast.packedGroup 6 0xec03294da9bdb3414aa38de184061b726dcc2ed0182551c24694db0426062c1ff93d69a4f177c2ee821327c9341641391711a0a36a41c7946f043e55ac87d8ced033a0c24139838099db349c6768ce09a4f164caae4d059b5245c464c946f043e5534b4c876f0fbe1794c0b8d268bb318e41c782ad277a02ec2ec4cd19c3e2074b208cd11a0a0e441cb8f15193d35d610990a49a0b59046c78d57018218ec368827327e2084c16d83c10f1e1e343ed91c72919334633d8e1f071e363c31d86bd2c8220746548395286633442c9858d05da4bc4a9e87931b721b94328863d2a8e3784c774cd1903a387c6548d8f2c820e54a19867b071e18ec35e954705da54f46f08d051aea33426f0c26d2f6640748a086a522a1334670f881d1b1e590465483951aae0e3c060863b055641d410992cb1a0a174cc0782db1b1e355ca10957b07fe46a2654ccd1195137365c08593170936c634483990d8620843be98c92cde4b9a6aac2e92cad343611582f921c132ee3ff8c618f2a4c625efccd32579246e0c5891b0b052776136893a93b71b347f0477f83b2556a14acded18c21dfc68683891fe635544ee82950722276c6f08df9072e32ec184837b0b22163c6d88dcd16f709dc7b049db87221dfc6868ff31aaa21ec65d83971bf10a563bf8d0d052a2f7c4ed8dcd0b1e48924edcff31aaa0ba41e0878f0a36276c6f94295a9de36c431d80c11fe635543bf8d0d13ba37e4acc8de10b1e37349f886d105b6084c14a965716f632eaaccc77f2ef23432a77c77f1a1a1644912d7791bc11dfe3bf8df8a013084c4c4c795220523ae4c4812f25da1da492e92d30f1e23ac9f4498981820e3c4c481b68eff31843bf92eb24ba1e3c912477fac3e3fcc6aa877f05d22f7a3bfcff31aaa0e5480493e92c3e1dfc91a92ed025e084c16d88252b314026109961f04c609f45ef88b9201236c4976812f29dd587e7f98d55072a0f044d2878f24ba1df497693e9025e098c109959911725dfc6f955999b6253be2cb94eea44b3fccbff8d54a01336c47f98d55072a31843b492d3244a062480485912b3157ae1ca80c12ffe1e3c92e877d25da57ac9125599b0423782acbc63928c609cc33a95a0a08b0b9cb51821b20893fce0f78deda01237b42c685931bc2373428e947f1fe553be4ef8dcc96f7277c8ca8b7a82bf146c0af94e2935726ac9a34f8b820a3e2a9e7d3cf15b944a6894916104b23dea9ccc5fb05aa4e62a01c57f30fd4d561f4849f0ea65d5c057525194523ddc51749af982a0ba45b049578d06255cb144785813e500a362c1150af61f32310c1eb01d90afe310838524a2646c92a8615045600dc15f8e6321d60f7c9d842bf8d2e1884c8d822b006e49549288615057e0e149d889af04ee0c24acc86c4857f188401b8385135e09dc18492512b3209d4c96991b2c3e0e9c18f8eab1cee071c15f94ef0f0a1cf4acb9667113a4d5474954ef874e3aac3338637135e09d41b183bf063e0e8c0e28ed10bc207ac2154621a4a2646c92a86210c2a08ac7318d9bad1a62ea310c9af0612630c6cd86370c4253bcb714d9b870a26bc13b830924a25664ba68d9a8d8b0f7c362491982922462928c1ef2c3e071c2e98309325a5ba40f59250add3630c2e9830929de363ab71c1ef1b1d5a36b7198b92d1a2d9ab71cb4d31722f6ab6dd4430b4a608cbc985c6ada70dfc1be862332615b4618183972e555b1e76f97289b1318fc6c45531aa621dbab62c213006d5b06173823731ce5a8a470c39911c10e6eaf1863f0c9e47241cd96a88d3f265c34f56bfa7be232ab4dc21f21f51f7610f96df0eb648d43ee96ab0cbe53f2b4cc2ed2cad5696ad296988cdf19dc3379760ad332c1c1738b96ad2f086c0408f24ad0b04143f4567fa77e537ab3dcd8d1a3e0e5466c560bb06630329edc3570d220d8251bd60b146e32942b08cb28b6716cc9ed4ed79dae058ab3bc679241a04a47ad566d80e2028426892c4accf0acc12a9596acb71bec96099271001594635984c49f2307ec7c882553221591ea96993b182e086c5cb564388da612ab1ecbbf2c7a3102b1ac4c1097a02f42114521a93e14f42a085212c693cee79d967716b53ceec718f3aa92352448ae563b814602a4260542b8a363dc633e947f19153bce7b8942b1de558c665285931965520e0cf8658a1f70bb44d24c2f8cbe30bc4c6419f871218dc246948321f6067c334867323e602e2253c7db0eb2535c253828ca35f06c44ef4c838a02320a5a3c51b0a760ffc4ef8de9168e04bc62b821f235d583e5168c570ac23112b05ca37147d4ece147822a868303cc9d94243a92e090c1a0560985ce0bb4503500b82da55540b5900aa69b0bb41738b9095cf09b4155429b85360be256ccad915cd3b561728ed49e0f03ac9a64ef1af8e3bc40b681691e0d57ce99c8eee96332bf458c939d1639574601095d0abab18fc11955cdaf6a5782ae5ca07143a2984b4f8a66ab8303c409d873aaa4f13cca9355bd89c6192aaddd8f514293e5604889951f2956a621d815d1f1d569617682e91571567e4f282e913d95666a4b980506f55596a7c84bea2cb415c8b245138c7e1a1c2cc85128fab1f546b7555189c63e1aa9bd6a70b6e5502282c50520a14d4682b9350aa631b94b87551b903a0ba470f54d58ba64754b0754cf9b0e166c6b950bfb01e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58ba3b6cf37007e01ac880809b021a444c266868b01de035c24e84c909f24f1c13d827f0f7a54cc87f937502a2406c84c837922151a2e0869113222a115c228844b1e6e44348879119020e0ef4880866d8c9a446a318c10d0c9a444a313d32b21fd16ce88c83bd221d14ae2a5910e876718a487f439d9c821af211cc5b30c6e189c1d9839d04f608e432c881d2c820e5c3448d572a3614ac1e096ad1b821e3c31e85d32866182e3ac8f4d0c5d08e62d986270c1619b411c8631299908e611c866d9aae182e1d98627073a182c40e8ca907260c1c96b82230ed918c62468637073236c431e88670c621664131924926226322305c66d0473189c2d983b3073a37543058829047254ec9da466d8c4e16cc1d9839d0cda4b3c1748393249e5a02336c6270b6636c431e863f10ce4dbc33685992a7e2d12336c3b31a91189e2d9849707660e74313881d2c8250cc345866d2da91a2ea19839d04f60ecc17c868b1952207417285b30cf6619c96b821b045643443528d0c8eff0b9465d86508d170ecc40e839d072a5ff496b46278b660e7432c83b30c4e4aec3058b0505d24c543c9878d0dca471cb7d97af0c7a4dbc5a24627876616cc2468637073a189c34592cf1536086c9758cbb0ede5bec3ae863d310246da345c6270b660e7413d86590e060ecc3458ca1043a4c749b785d30c7a0824b8782630fea1d64b6f468b8336123431b912d072a1e4cb9886e509e25bec91696350c7a105c9b7861b0e19189e2d9865910521dfc1ce83b30b6619646ea86d70c4e4dbc31e869f2ab119b633692d6835b4ec4a6d80ab035a260ca9746278b66370432c86268cdb086c172866d0d3a58a432d96ab0ede1d243ae97f504c20a141468ef9007e5702336cc61102916ce1ce91710b66086ca3745b3a8de0e741d9956b22e20b946c785b31932175467689a51b5117561c48309033a21ec1c0839104c63b522d9c39d076655ac8b882e51b1e5a8cbd293e10ede33b41c8875d07120674baa837e8a571a2c1cb863f2d590ece1d997630b650ece2d9852b073a09ec32c83b30c164aecaa598e3297a1754b1e43b38b660ecc295839d0cda4bf4b7043b38b6614acc0883b3073a09ec32c860b168a1a0c31b848d0336221416f82090d3a1784131880b0b0e1df40c4945d2a950ece295839d04f619642d988272dc2604431e819b110a0eca413c5b3299a0e74c6f821d2c6e512a336d4cd31be2a6a2d9c5b31ebe16cc46a946e8b6716ccbae88d5104d16ce295839d04f60e342d9882b2dde19640f588850a560e3441596ef0336604416f870d0cda0822442d19f211519b629580a705a23e22313ccf10b263402305caf30b262bba2d9c5b30c6e5bba2d9c6b3073a14ac1c688d50b660afc0ce96d3090632641c885991b524924410925d2d4645c22d9c8d5073a088c6768305132e1f44aaf91710e8a1fd46d282e72e1e1a342e9865504c2097431e8453046a56fc6af452ba866363c29588d52da914ae96b839d04365904a5e92d119520afc64f439d8b660e74b6a8dc51aad0e761ce852b0c16030431d838d0336536cc088347116e1af43138209110a19b245bc0c129b6199c1048a3b110b09c4a394819891a062c1c6865930220d1c27180c129b6066c31d86bd0c4e08247c382710d2619b41898f6a8cdb0f8441246278cea19b42ed86271ed622e21a3c0c129b6066c246863b0e1a4ff431886730cea199c336826d122a246c7b583468eff4bcc677460b8b6633449ee956331be492a2d9c52b11aa0e72295c39d177a1c74b77860b101649742958ced28de5b14975452b9b1e630c1168826873b14ac1ce85b28c175bbc1db8da88b7706dc13195f68b6722dcb774485833a09cc3bf439d8a560e743058d4b2daa12146dc8884873b0e74295860b090a0d6c06085b30b76084c9c5963710322f5c61f48198d4247444c445bb890a164c2dd8c1131be2c122ddc82505b616ea2d9c81d25ae4e2c6ba85ba873b14ac3058485073a0d6c6a5963110321964b6a439d8a56182c24285b31a960e746818dcd1ebd0e761ce8d4b071e57ac7af45b38a56182c68285b3090a207460a938b0426209416d92cf0d9a5aa48ed863d0cce1c32682c485061209cc6824dc5a5ae637ca194d05871e22e41c08213033a4e2c96b45b38a56182c24285b32ab2266ec6f8af28b6714ac2d9860a9313524c2f245b3a6761214b208dc51312202c92e85b3133631622d9d6410b6614c429792ed0b7a2f5e291815d17ad262635096290b665b94a5785232b511216650975d090a26246f08cff1a0a314a6f0cd5710f653341c893009a0b0e3caf594cc93370c1435095df201220524c4c4851942355ca2d865919fe34146294485aeba32846f088b9104a0b1424286a113122052242c59313365d746ab8a97090a076a6f0c593194218ec6f08df28b774da42dd93129be72cc411782ed0b5a13c49b44de19bc2355a6f6c82505b6615a6e6d6ef2daa526c43d812f07220f0c3c7925d063a087c442481990323d7c682c39311d52e2e82c97e50075182e2958cd11c3e2ef432c8dcd30322e2c1ca8d050b32182c8e44d058a56334470f8bbd0cb23734c0c83952b3933465e1859317a914ae682981919a2558c9ee852b247a492a295cbbd0cb2373487d8b8a8337066c29589149a0b334468298110182551c9ef937b1bda) (q (ReplayFast.packedGroup 6 0x442cbea818d1dfe43fcac88f2127ea446c38890b92a660cea0f8c1631e6e44540b6902900320594ad981c9034642640fb9287023603547e7803f01e2003488983ad1f964c3c88891e9222e24349aa97c12219055e0b18f372b66072400691130032055c28084ff12de501c00691130b82445c2da81631e6e56cc88a816d20524a1c06a8fcf01e201ac88597d52fae0aec06cc0d90b0a47dc84c84d32221055e0b18f372b6644540b69029250e1a5c08d81c901aa3f3c078800d2226059400c943f0346442cbea90991dfe25bcac890ff27ea055c38890b882c700348898375024711bc88c40d5a54e0352006c00d02ca4e9400680d583e206bc814400d81aa0034ad98f3681ab048c88681650032429a006c1c9024644340b28019001a058c9dc80212052035488a816d1e6e118404840d59f9e07240b2800d277240a4023829302c600bc19e802101ea13c400c910f00e20354888945308860244ad140d5839205949dc9029008e073c84c8163022200d41d9910b037a4a4487f82c528ae03521d9c1c902c600bc1e88d4d12c10036006911886ef0b2c274938c801b048c886800d2052059400c899503e307c479b400d8526048c8868fcf02ca006488c899507060ddc05280a70152426487f91111e6e00fc07a84f10eea003437d911b25820ef488795a32a850e0e79b803f09e20fc41f79111221e568ca29437780c6501c5ef4293824644347e781650032429c79b803f222a115c0b6902906ca0a4c88c436587f60fbc8889453221d0a4e00c8165024644348538f37222a05b481495b3250e1a5c031811b08ae3f3c01f80f50526117c8879453222202a46699377068302a40318e6b05d50a4e0318fcf1e6e00fc735958b084214e424b80af0df61bbc901953302a348dc970412382ca0064091844308a6025c79b41239f9e128c1ff84f106820ddc09180dd280e0d949864123867a3cdc03584a302ca501c1c1827b28821c043e1881b0b6a57cc17983d907c209eca2086f722160cf473581dd1e22048c15d82930d79048e88580f50136059400c87d702a207040de911720ce42642738123039e3bb47c6830930550e0e0b2940722160cf479b806b01ea026c00c93e70dee1e5c17d9343055e0b143eb8151038206f488b924520ce426488881230706073a1b2d10b014a029c0549925213243fc25f836512450dde1a08f3722023f3c1bb84a30df61edc3fd864d04fe446c87f862923fa44421bbcf3707fe059496086ef240654cc0f8902900c20ddc90e910f2b66151ca8c4377a052046cad943419f9e0d0488c437582ca0b721a0c1650032025c23391151ffe443a19ec4cf099a446c77e91168643128c51942dd8032025a06ac09b04f218a413d911b015a0b0c39c401981aa00620f8c16d22290496990944081fb128cbac93e681b30f2488a40d5821a444c07e910d01aa041479b99010dd61e7c38b921d221e152c83381f1054e442c84c99050765035608280fd221a04348898f37024a443c90e87a10df201141f3873101b2035406b895d1f9e128c1a041258a9656ca07ec10d222603f426784cb0b66446a07ed11505ba0c8407e8f3706ea56cc0b6833d250e40a207ec3210ce219dc068805901fa155c1f789d919a649ca07ec0fd1f9e016419086710cee1a2c086911301a20cf4092854b2f16443c0ba9029008e514c88883f113b249ca1bac2dd1e6e07c6190868b01b2035406b895d1f9e482c375871703e2419c153909906ee07acafd41f186420cf4092941103e25e0216ec3210cea19c433b868b021a444c06c80d701a239ac88580ff1f9e04144b38f3722020ad488a8375037a070484c90670a96443c1e4920b0dd61e7c42b954307ca4444a019677092e0b721e4c16d0767068c81443759e6e00fc04d83210d1603bc9a29533040a51ca190c32101fe3f3a190c1051e6e445400c810d22260dd488683212b663ffc295432186ea443419080d101b2006406b89672202041479b868b021a444c905894b0dd609fc3cb90ff0c9a446c314924522210dd619080d101b2006406b89672202041479b868b06ea252c13d828304fe42e487f806526550dd619080d101b2006406b8967020a3cdc88a810d222639acad9816d2052046c2a6854b0a8a0fcc81a82dd221d0c8606880d90032035c4b39101021a444c336849700320434889849d2222128c88683f128064264c53843501a2036406b89672202041479b868b1cd618a4312861d21fe0ac413f837504d21d4496c86ef0642482ca9981652b66511406a80d100c6046c76b43759cd60d8c1b2910b07925ada1a0c0d101b2035c4b3910105ce1fea16ed10121720dd49909418803304348899117003216e488a4019821a444c88b84cd0d161e3488780ff1f9e04140858f37220200fc00c9111093a1db426482dd278d00660828f3702164404318810d2226133434580ef003213e43df86f90ff609fc1d94019821644040828f37013601c40869113099a1a2c07780d901aa03447358497094618a4312910d21fe0fc4a8482b100321d4496387550dde1c14a7f920b06ea06fc833816500ca42640918ed6803309fc158807104ce499c0fc801921723d6c7868341037e070c84c812320cd18c688d86310f792076960998686eb3cdca99837521711e363c687bd821644023c6c10d2226193488d91190bf2) (ReplayFast.packedGroup 6 0x4c04186f10f36011c2e8910c808f00641ee911880273cdc00c801307ba4324bef982f08ba0bfc8878fcf015a094c84c40138b6a445402590290082003488684550a663922005c00b22020cec79b8321057601940068175100e09ec19e400b867605d419d823104f63cdc19082bb00ca012c8148013022a4264052811320ce002c088911301ea011c006801902e6482c24b849d0dde44441f88ed92806080c88b90ff099a0ddca14911b221607143c2433b86420aec00c93a122310aee88c82bb064200643f442bb857608c679b800d02ea201a009c04b2052011c0068321067606fc0098f3724161bb493f81390a5a201c13d8173092e08c415d433d84fe189a15dc27b0156006415d90552b09004e190801932fe004a057c3f11ff647da009d1130642445419d81bf009640a4023800d0026125c05781390e1e1c5439387c9067a445c2dc8570867b0fc402590292806629c84c85752a0e06f41a4910a815f0cec19083f10026125c02c852d067a107a009d11306420cec07a804b2052011c00680af0df61c4c09c852d00260cf62369118867744541909113009640a4023800d0032444424e833b1e6e0cf42219938867b0c84006804b2052011c88991152222127419d8f370032514ccbf910e8677115c0b94321a2264434190845122290c86889910d001a012c8149115002f4f9c37d871301ea14cc367801706410b8e054804b2052011c006920b02e6125c8fb94030aea038c84c42bb9e6e42e400691012a66428a093c04b13be017cc854013a9523f3c07a82bb07e2443c265801900b202440bc910f0152003400c90670ab254e4273842b055e004c94581c12132442c2bf8973024e3c5a15dd10f089644520dfc44307e200640df82bb2192444a15dc4f10886012c7e88174837f110c00c84a9327205d2071c04b2052045437586ed0e4e1be40c78019037e06f488b910b09ce25cc4b080e2852f15d48f1412b8d9e033e9f1870e815b13742da80a9009640a400c8047038e078415780cf018a071488582cf12c243fc880827f015a43fc88a804b0df61bdc96092d92fba44341f891e30952527c933995f2171033e88a809b09ba02a402580cf01e203cc79b91010256258488d910b0d7e1684886829387e2478c254949f23dd033e26b8071258a033c96085752fba478c88642538b6a44540fbc04b2052045426b800d0f9a15d48f1910d03e35f74b8486ce831b12ec20e415f88aa4452025c04b0319045e227911481c743fc95b9100809705fc79b803f0096443403180e3001a07a40d19099022e419c08d9287304207c4889838302ea05cc24b849d222202a4c53815f029505d688981751e6d07c60f480f100d616d400685c123c6445c88a911101b2134c2bd910f055e212426f893a822f00340dd81170b82445c15387190e5262b42ba857b23c6444208bc117037600349ab91131e6e0034375920b02eb115c88a404b809603c40bf8f368097012c88a408f89be4bd2025c01902ea419c0d1808f0096038c006845502e6505ca0a84972226444426e85c1250e1a5c798982123ee1542047c08f1e6d05d6071804b001a07c43d286fd02ea02bc8878497093e44448fb8575034642640dd829683e300341494175af725f7488985c1222d05ce90580f12825054e3cf8717085a005c0a9415788be4462071c23902ae444c0ba8f37222a07c4071906702e600340d19099054e4854378920b031905d60f8801904a505ce00c845108ae443479b80630125038e0f8911502ae444c00c80e308a2115c88691191e6e14e40ba8f9481c744540ab911301c6443c0f8800d0a96445c2dc817314dd038e0f8911502ae444c296800d0896146c15d811b03ee16e488b9219035e05cc943854d1e6e3f3c42280e3007e03640a4910d06ca444466983408577055c88981f120ce0aec90c8f36857700347f28293a42a0a9c0d1909883ef44540ab9113089607c4296800d14de15c40ba879b1fca3cda0f8d119088644540ab91130a5a003400c8e6b0a364fd40fb910f28da05240a193bf132a104479b8fe5242a1e6c2b885b9222e06bc0e681a31f9e426406c82a72222419c05481f105c63b5a071d21d0096128c07141f788be4efa0f8c49530fe03a482893b90ab1058ec80849907d255243764157a77e055c00c816309ba143a0b1c16308d63cdc0ab8019226e443c88a9111001a03640c6c1af1f9d058e28481578032055c88784df2d65055e88a800d277e12dc20a84a91f9e444490c8f3701b3113c06ac3ed09a255bc905400d80320594006911302c63cdc88a95b302da072481492870d2e036406a81f724aa2a1c28d8eff2bc10356006911302c63cdcad9911502da40a4943869701b2059408d81b11cd647d40ab81a33042170488b85c5213203547e7803f01e257d4be0910d26aa4444bc9878a82af17142e093bf0a3612d477f8f9281b3058c79b911502da40a40d181572202058c79b95b303920034889818d09fe006406c85e921fe0ac42e091170b6a44540b6902901aa3f3c078806b02ca4264c1084d322220fecb6440d9801a444c0c685c1222e14042da81572202058c79b95b3222a05b4814928701aa3f3c078806b22165f54beb82b501b1063600c8165001a444c06a8fcf02c63cdcad981c9222a05b4814815722024a1c34b811b03ee068c1df909903e2))) (q (ReplayFast.packedGroup 6 0x110c025902900163cdc020800100264444006853302c6011c889401980163cdc027910d02be013c8868001002644440259029001a006488a85410a6629ac029849703d21264991911280a70034025804f2052443488a85330016004c8888053222e0fa479b804108121e643ce87970dea1d4c90580cf2131014e027910d00163cdc000804b205200342a58543030e445429f853308aa29aa027c05300163cdc027911301f2004c888800122320ef488d84d507de012c8148041001a125c88a8457010a1bd43e184f90b72445c002980280a7012c4ef841c809f000400c84df0a1a39ac00c800109be004c8889119077a446c26a804b2052125c25a804f20ce152c88b85110b6a47d436281a72131013e00c8001009e3f3c19d800b1e6e03c40259029008200340e182a102761c62027c4b7203d002e00083210002002c23391188017012c814910d002644440059113093244542998451009e55946ad404f80961502005c001001607a48f0400b8002119416e4001a21e0004005804f02460242027d10f1e6e045c02590290082002c0099111221e0fb403880a1001a39ac06a95430f823f3c3d4927f034a1bd484c80892f8a045407b86d3026e440410a942d2172017414e400b8016000488784430122568a005c00b1f9e444c000805301f2013a029c0132222443caa187a90dea002c7e78001009640a400697c5009f4e7c79b4001a21e004c88890670002014c05687190f6a11f4aa18443009e00649c390b9015e15e484c40af80e2004c88880a1009640a408983ed009a1b4c0259029009a49fc37c800d034a04dc7e78217016902b60099111221e419c00080532a86110c1f684d1009e012c814811300e2028400680191c520a9cc82831f2132442c9c390b9009a11fc3db86d503fa4ba487f4053802644441f684d132b21e82027d067221e004c888804b2052003479b8041009e014caa1404f9e6e045c8874001a0ce004c888910f0002443424f804f1f9d014e3d287a9242a1bd41b982a0809f012c814811300264444268800d034a426488a81bb088e1b3c0a9870e8003419c0009113092e443c00c804f1f9e014c79b846b233a1562029c0132222003406c9114809f419c00091130026444488784d1009640a40068e6b034a42640dd804f220247ac79b804101ee4454227808502a61baa027c05f053a50b2000c497009640a408980132222443c1f680710142003400c849d09323f3c8869459034a42640dd804f01f644041488299222a43fc85c800103fa1b62027c1bb009640a4089910f00264444027871925621ca4b36818f055e15ec88b81cd12ba13bc88d82b7057a440414890fe809f06ec0259029001a0a82009c04b019a3f3c0098053015a013c88684b108c202ba027c01301c642640279117009640a408a80cd1f9e445400686cf0e1e1c5c8e6939f20cd02b60279117222a443c025902901c6426408a80cd1f9e00340f881272219004e027911701c642640668fcf222a11ec00c80132226137425680ad221e643c0fb404f809603347e7804f096215042598e6b1e32170c11c404f89ce012c81480e3213204540668fcf222a003400c8139221a013c0619835004a3cdc36783eb092a1c3c062857527d5013e02590290272443402780e32132045404e80cd1f9e003400c827b0252014c02e8f37217201ac21582af04da43fc0fe82670ea21bbc36a990107ce444c056910e825304e48868129009640a40719099022a445400686cf0e1e18e41c790990152012c00c8e6b28ee10ac13690ff2802442c49583d30c5e3cbc99383b4827303340938fce8253038c0668fcf222a012c8148019025215f40ba81390a664434258945900be05ca0bac1290afa038c0668fcf009640a400c803d009e4434258945902e73c0c0ec4139809640a40719099022a003439581290aea0d8c025902901c641b484c4129803210ac0259029222a03347e784e72a164434299804f06c6038c84c8115001a0abc13a90ff02721c3c96c812904d207e40fe827b249a42e2094c2af06c609d413590fe80273cdc07c801281c70334067c1a51f9d033688a80a9009640a400680cf1e6e03c4066910f089e482c094909907d6038c0058297221904a60678f37001a4454066910f089e482c378879b0dda1ccc375879f08f605d488b804b205215fc00591e3221a14cc1f3951f251e15cc20684d912ad033623d80cf02ea445c79b911502524264066800a82530fdc078804b20520fac17181bf2219033e88a804b2052003400c8e6b05260fdc190910d0a66002c23291e702e608c412990670252426406795288253174c05481c71e0204a45488275305504a649980a9006a008409482c886430064cbf429380960c84886829300150c86887911506420244833804b20520aec005833ba402445a048d115009640a4006801902f2024402c910d0a8264fa190c12300150aee8e692172fb9094e0bc82dc846339ac00c817309561394288982323e905d679b80f1002505ce272850c815b647c023c4632231004e88a9111009640a479b8041001a004c8898457010a1bc43cd85b9009640a400685310ae1004e88a8f3700321374009850f009640a4020800d008d004e88a804b20523cdc020800d0026011e24b84ad09523f3c886845502e5004e2da9115009640a479b8041001a) (q (ReplayFast.packedGroup 6 0x287c27b812281b3036451441179446045c2cb8a20822f08e408b8a228247048c51393bf037e0ffc93492511455048e0918136837f146c33d88390d8e56049df919520b60ffc28f92511456322c46a83568247048c0df9277144d048e33d868f290a0ffc9288a2b03ee146cc6688390722212c50d8123072a416c3648a1c83ef146c41c9485319a0ffc9288a2b087651c4006925f200d06fe28d868f0b6a19ec41c85950b1a4efc4ef98cd144228941ff8413028649445148a2b139a289c51780d9145a19ec41c8779143e13dc8238a2b0d1a048e28e85d30c6e12341048f6104e23fc206cca2f01b216d441c85951442163411c8127144903665178a270d3203640df8a1d02464c020dfc69901b218e40df8a250d9607dc1c5921f239e4b7a0dfc575037e555a0fbca21006e28bc109822b0d02405c5c38407144506fe31b81bf0d964c2496d41bf8d32287451780d9037e4cec50d41f1a9b61474a3281a9122904de2c68a2481b328b40f88a1d076e202c3ed8a01026e03645154137845a174c34a81371442555c2cb8a23108e00da09bc637026e19f495f8a250b1a475c51341378c6e288c11c858f0d9604dc51241f1940228b40e1c3b72e8220520dfca2d143a048c8e483b70c7a202447f91c72b6a28aa0ddc2bf0459063ec079394830f3e644279594822f527408b417d9f9a3f5412b8ee282eb45b48b4844f1eb905ce34396ac82c762dc5608aa904462b920afd3cb169e2f7410d8c5e82bb366c72c40ad997a02b20abc3a927dd05566cd90ea82a71af4335837a827f147c800413b8ba6231209cd34711fd04de8ec929482531a5c28d867d13be37c492f91c2824f14740cd92bf28fe0b7a091c391072e0e5450c8f151435045e2c78a2481c7527411c40d9a9e6279a06ac77d019f0e3c06085bb1171033634187d30bdd031e05d82a8818b115422b972c815f0b94046c3972d5901b658a85611621014e17c822b005e014c02e80af31c60314868836105f208ac02e80af005e014cc7180c521a20d6418f94c108864384a64963702ca01b42f290d5202e46a4b9687e108be11b434084cf0e96435c7928ad7086603e412e87a70f520b0493c86f50e0d01b6c7180c500da173c8e985df0d021f843a5875f15ae09740ff96de80db05948688359063e438472b80cd0cae177c3f087db0e961fd432886550c7a01b4792826108ce02340be885f018d03360b290d106b20c7c8708e571f72271c31e806d2a1e3c94233808d02fa031eb3e9062818b0ba41738ac4815f00bc029805d015e08ac17c80c5018e0d8486890e9269a159cb0440c7805e014c02e938b045600bc029805d015e58dc17c8b5716ca0bb486894c106b22da498d96a90876057411a863d2a7263c2062c22b005e014c02e80af24860be41b090d105da2d5c76f831a815f4e2c553405d845600bc057820d2c8e017417482ed05f2216c02980c710161f6c062835b019a43d428f80cf07fe106c2de8cd31dd62aea067d64700ba0ba4017805305da02bc10680c710161f6c06280cd277e43d2066c0cd080a524428083ff0b1e48bc8a640cd954e17742c785c9229a08240cf8263279657945aa40c5954e2ac4062859721e9031e1db93ca818b202c3ed8591229a5214a4f93cb07fe04bc34092ee815f591c02e82e900a600bc05785930b2a43d49fa8f3a815f16d4029802f0c3252442b4918106c20246921823880bb00bc0299647279601741db406d8bce133c07c94493202435c37586012532404485b4053805e08ac17c95a500a601b430a86190bce02440b280cd06b20c7c057932502f60614811905d1e4a044c02084431c5248543788085018a031c84f945108c6435a057c02f00a601b430c82f92b4a18542f380912c8e0f143c78791101a0edc34e865b015e14c4921963c815f497405740cdab4a08ac17c90d12c8e0f143c7879124ba20341db869d0cb6033409780ae819b08ac86881e9041a157cb1e8427293e3672048c22b06c24344b2380ad078a1e3c3c8925d101a0edc34e865b01223d2c0b680af862e317a048c44308da4b8c2338090815b284c514821b13f102468689143228e4514028840b10020f9c7f187a127b260d2036c2f92b4a452c1ac831f06c2059411590e12c8e0f143c9932502f60614372903320fa3d64026811302aa4854378806d1572020c07c91bc80db0be4ad2914b06c205ec83e8359005e08ac87096470122179c18f81851eb205941e28791101a4c94819811302aa1c7c93c820722120cc48a881c1256201b41db87930dca2f7410d8233237a237407c99e2812308ac87083c50f22203434e868317b25cfc62d4053ab4a00bc02993132c8d01769b3881480a75694115804785f24372017c2f9045650c46cd94c1299200bc0238b67157a2e6c027c87700971e3cab64047a8620be48688359063e0d840b284430bce011c5858c1b132e012c3a287f52532098432a86eb01f26404be292a88097265c3ee87451df20972023c03521ba438472b88e9248631142c785970a6214bc6278c39204643548d4843700c604fc22f863d2cfa00ea01ac9970f1e4c12017d4310456366c17c90d106c20d645ed8c5d169a35446fb924321f63724684858f0baa377200cc1f30471004e27684e308e100360178035137d002e457823880030064000800b02ae4432005d1150032) (ReplayFast.packedGroup 6 0x3b7ca584341a99e3c146bd42bd847204a40f78d1a84d704a468d826b03de35ea135c31f184e361c2da82bd19ae49d4410925d04d6581a19dc9df04710af60948d1b063e03846c286c90cf6619c8c94129962e0cec6bd82bd191e04a46c3953f0b3251eca67433b984e0af40708d850d8e19ec6c38c8f072e04a41818b172dce2ce45d342bd857a04a419d86c70d2219ec1848971068235b4a748cf70a3619e21a0c3890b2e4ec46b042bd8252361415e833a825304a41a08cd68253335c09482391b0e5b1c613412999ae04a410c43419b0e0e541a08d850d021a7440a879511150d066c3833b312a2e9c58b922321f6309a094c129115d0cee1df833b061235ec4b882390b1a165433e8d731ac2067428e94b70712619cad5947f09120e049ea8d5c867735ec6138d8712e2335c1ca82390b1a16546b98d610a3a23aca3f819b0e06414215ecd870d021a7440a87951012471c18482bd07220e9c8e495b51a3618f46c1888107810af64b88389134226740ca837b1ae6163c2c88d6d1ac2154c13a8d588253361c1ca8129174e2c5cbfe8c268253625430c407d857a01f462b8129045a314a094cc5700fa0cec62a8c53068204a219dc07d0bce0cec62942bd857a1c7403e4187830e094a03ec23918a60af431c8351186630541bb8c252a8a100c03e8c5906d61954b9687f50fe6084c3ed877d238e1b442ee821726b230ba03ec2bd0c72639436682bd06a230cc1bb8c2508060d9462a88d90d1a01f4b4580bb0cfa174c31c851d22623ca42eb830d09265eec1b3407d98b20d442848c332a8a0af431c836518aa30545f78689072e3e0c31e88ff289a0ed403e918886ef0ddc15e83838c725c9a1bbc2bd06a2236453c836518aa1a3430886ad048e0d5a1b9d3f504710d461b28c5506a22fbc62c8c15057a23641b982711ec208e21b9d8ef20ea18f416d96a486d75f2460a435198b20d441b98c5706d618f460a8265159d0dae33d836518aa174c60a82bd11fe4ff4039821704c60dac3be878f25e22b3a1b5c36518aa1a5460a82bd11b20dacbe68189060219e41c780c1036e0dd648c823886e70d9462a85d3057a56748e483b70b3218f4405886711fe01cc3be8c49042e098c2bb836a86cb316460a836517de559c41187e718a633ac567436598b23054567953d06a30af41c88f1526b10af615e8c5518a62d8456786d718b10af619e8c5706a20af41b98c24857b0dd41a885d318a626bc60a833d18ae2d8456782f9041a08ac1b290dd21a203143528261057a1d1435d860a86eb0d4460a8c590ba62d8431e89af2df608e43f987ff238e1e54af68bef262a59e410b43738c220d964d782f9041a08ac870435198b20cf462b8b610d922b3c1b9821706ea0d445f793a307323094173833d18ae0d5406c86c9041a08ac1b283c707aa434a1bac33d18ae2b3c5b086a9041a08ac61282e72ae2036404090d1326e3c9a1b9c33d18ae2b3c3648b61070a0b9c1b986a9184a0d94ab88a2686cb0d94567437396c20cf462b8acf05ce0e14364835501b24e8c612836581020af65678b6118a6083413087450fb65dcc15e8c32867b2d84629833d17de08b43428c1518b20e5cb75433d8d32314c19e805286773154b6b88110dca58dc109869906760ffc094906f04190d0634c833d0d320e3446c81bb068208e4531867d0a360ff4645412998ae31641db880b0fb608e46198c5711b204a461284032d8a17921a0cc57068208e21a4c48d26de4a140c5434184f606ec10b83bf11a6235c62c834918aa174c95f834086930edc40886e50b9658dc1cd82070c7e095406643418cfa14742eb80372cca08ba19ecc57067a0d0462a86950ba6316411c8847257e00da1a0cc5318ae0834b1b433d98ae06ec46c833d18aa172c19d9629102208e43f186e518b22a240948c24867b236411c968b0e0650aa19dc5bd18ad0c8628d860686370624a5842e385ce0ba458642c9ac12567a133cf0728110426a8a809730960422118c2e704364be4b55421795e633fc14982670592340c10b96af04610b7610f961b0bc90b261498c6f0cfe300a149c26704724fd411c8cdf0a3a277c0a181490cfa099c496869724be0baa135cedf0471099e13582671a0509ae1358c0319fe335414982dd149a0b245c28223132e1d14ba88af285bb55c414942c987161b2415ed2b304710a4e6018cff19aa33241498a4d15e60a860408297843e0bb413088770e890a4e1498297125a19ec82b8238852f33fc6018af31a0208e4b918296853b087c17289972b1d0a5e2e58edf0b150a4e1188af284d7099c6818cd519fe300c5798ce10806087c2f287db0fea637417682e719921c745c242698806087c846954c84cf300c4cd8cfe842f085c5794253ab2a1f6c3fa87d9238e18fcada8f772a82559cc378650846333fc6378cc918fe4d9460142179a02300cbd88946842b4974aa642078c7e5aa20fbce1b1d7a112475940fd81ea03f20dfc0f1269e4fca09bca1516ce04d45e14123a5a2036208bd7c32ce1036605c80d9145902e64f38117145e1a3c09b8a270d8e5604514812309e2426c2cc8fe7145649a40bb80b913be4efc33e81b120e102e608b8137144e56043478a2f1452279c09184f1213616647f38a2b24d205dc36394350ba602e209bc117145e04dc51084f5024504de08b8a2f27ea)))) (q (q (ReplayFast.packedGroup 6 0x105492a8a3101aa08dc527825312bd10561f2826924d2294452785cb01b2290c52a863f01aa53f4205c2ed234d09a652780d904d20f5420583ff080a4efc524426984d20f92205c0d92ae61f843ca840b07ca2354521931901a9103609792a88817291c2cb8591149249dc52543e5949e294c1f280d887fb100c79a4269b12a09a21f5c6c7295909a636383d5197a09a41fe83ff080a0faa1fec67b0fa2619c502426987aa035465e8a0b080613ccb9682c924aa09a450143eba77e28320d6c1ad01b10f5606c83d514ea04a41f2d8df01a90f5ea70831487ab0f541eb925514690f5e06c80d507ae2824b60821b2d460b9c539876f0ba61f7c3ae86e5050a098c09482e72e1e535c32a863d09420dc453443d78e3a0f5652b83d51412036406a83d702510f6631f877e87af265c02543d581aa29dc31c80d914ae04a4b4d83d5070e29121eaca5701b25a6c52295ef14de16542c68a690cb229b2129c21f01b106b610f80d4835716d411c41098fb6087c3b540d593fe06b406a867b1066042435986c713ee16542c689f113ea14743bc81f103361234a3f84132bae477ca078b8b0d1a4f32084c1ad01aa042434681ab13e216542c889f713ea6254c35949f015a04bc1eb41ab82120f640d68637035627dc0d680d50cf603647f091d730ce02b44f682c9134a27aa0d5c0d5106616344fa8fe111aa2b8c28e8f7106ad04260d680d50cf60f544f88637276204244fb858d13ea147448a81ab13bd042606a89f9035a27ec1ea89f101b220c4416851f07ca01b430b810929d200ac77989e907fe04bc954825287cb109c0da8c8287b306b493680d4835b035411c86c713e6165c4f8867b0b1e27d48ed80ad13ca03644fc986713d60c1418a876f0ed21f7c3ae91c725a618dc46a81ad13da0ffc1ca8c2f0bc503564fe89f901aa27ec2e586832c6e58a42de8213015a202c40483ff07b20364330853b0a8227ac33b96ba87b30f644f940d593fe27f406c89f9076e4e2c4088213015a1b9406a89f1006e16441c789ed13ea089424282632bca27aa06ac0d913f227f49c580ad04260354aa343d98a5a165c2c7823913e252744fa43d781b20c74a6189f90bca25d420183d681ab27e446a89fd037627ac06c89ff076e52f497b880b042604bc06a43d793f6184403643d58cfa125c419859513ee1b1c45793bf232a416c22f84112b06003482840e58d660392057c689015d055ec968156801b008400640c7871e031a1e9c63915cd0ee61a983b8879b0e24a4043c9ac86531a1d3c31f06b5001e323800686cf18e41b3439b8ba6483a1b5d8452de10d2e31c871a86370d2cb6e42ef8ba6186a0e7c4432ba5053e0329882829b148c33d86c72db64a0a036c14d15fa053c036839106ca1a3c33d886d163a0e54575838910f60c24589837b07364efc28d853d02920fcc9e68d5c829f01b40a693cf15f905361b281ef162a165446a8b0e80db0e9c036809113dd01b61b28ac710da01b40a78b110a3614f492a812f15fa5cac1828aeb1a662c62036cac702ca01b458e814d162204d42c78b1328f651e418d8aea829b0e9c58a8ac715ba0c0c1b2868f0a3615540a681cf227251e41b5414f874e4b32036cac715ba01b458881350b322b1c58e883f249101b60368ac715ba0c0c0b283650d1e4efc28d853d025e3b9cb9583ef30062bf41e682ee80db0594b8f83c915ba05941d383650d1e19ec6db8ef106ae0f7c0ee83d703461af403693bf0a36050cbc5817709d612bc9cb406d9de206bc0d18b1100da42147b490b51ff2053c90186eb0e4e163cc5643c982ca0e9c1b2868f158e15142a58ee70a7a2c44036903c874f0e9c0f78afc874f0e9c0f489ee874f0e9c1c48aeb163a2b1c0d883c8874f2c7456383a715d60f4c097972887a70e9c5758b1d158e0f264ef8b11076704d4b9443a7877e0d94ac0816506ae2c74b8f83b307920cbcbbc837d1626068c1d343c9958e3bc409781a32e52242457543b3877e0d94ac0816506ae2b1c58e8333076604bc1e383c92e522baa1e4c86d075e24ea1e3c5ab0e5a426a1d9c3650d1e200c58983a793be0e6a1b5c59b16250d961d3812922ba0d945878b1b074e084c58e836b15fa0edc4048815238e1e541d98aeb2af24c542c8859905b6176458943b396360e9c1098b1d06d657241db88150f2a409c57e43ad872a30ba1d3cac716364e2c094436b958e2c6c1b2803704260dac57594bd16390dae58d8365158e00dc10982bf25a22b721b2c36b06c90e6e2c78b1086d70dac094436582520d9411c436b963a2c6c1b586cb158e5a7c557838b239e4acca3b8b110cce163c94a8b1286d72c6c58e839b1622163c589836b033e2baa1cdcb1b2b922c741db880b0fb60dac575837786123e821b5d33b15f90d96ae48ac7162a0d942ca8b0e86cb2c7458d969f155e0edc405877d24ba276c15f8aeb297a0d069768213025e033a15ec04310c2599a135cd1f05d22eaa094c1291a3609ac64782bd24aa361215ec2bd1ada221c6c38681057a35b40948d1b184e0d0466b80d31ad10d061358c8f0252630c68d42bd84d6323c0948d1b057a0afc66b42bd9b0e04a468d826b191e49546c282bd1bde309a15ecd730252346c0f7878284d704a468d831f01c23614364826b0b320af41a082bd04d616646138d872a56456466b81890732) (q (ReplayFast.packedGroup 6 0x3c640d38fad1f6e3d4c8ea8fbd1f5617ac7da982323ed14ee31b85550d8e14ac0f68501283e07a48d2926906da19ec04e809b013e57bca818f19034e06c429d8c831f5a000c7a981351f7a18fc4d4452b8a5615564608287112257bc1c485551179157e95288ba8ab316444c8452b8d8e026c04f852b092e165c82d8999114625b4201973a8a571b1c295905b0ab114ae29586c70cf64ec22acc09b013e261c4bf889f12d61014b9d452b83d20e2429d852b026a0f542c7814d125114ae1c4809b013e46bc4a488a30a5624922aac09d0136027ca35875725a614f6a5388ec8a77026c04f8841106e20f4295d54f0f021d74a35450d843621c2274c09b013e250c44f84c9a8d65d7c9824483abde1b1c31b897f0b22120c4c8435183de0d4224cd52f2cba1d6a1d5d7a10cd6518a1a8c35107560d5420fc58d13610f56a4c954e87570d544e183ab29060e4a1d5c9cf11ce026c04f89372a9e1e043ae952f069622c21c9c595131d0da62fd971886a30d544e14337847200740e1822d066e0d6c1a88b9516ea2e94342869d10221b94a93865505da107a1a8c595038608b411c833706b60d2c5cf8b6f17661a1434e880b10121df43b9835106d21664a958bb086d3070c116835b06962dbc342869d1012471c5c7958717710d462b48685171e2dfc91c89b9254a0e4c858940529ee0da21a5c01d04710cf68dd89b92ad21fc219bc239066e070c00e93bf291e277c1ff812f0b7a2f845bc96d116c90cde11681c3047200749df948f07fe16f45cc429f806208e20e1c239053e070c13d98e3067a0cdc1ff858d290a314219bc35b31c623bc33e85bd18c61634628851d0627175c7b0429f8386638c86641c383860a7c01b827b04550a7e14f81c3045a5a7c13d8239067a0afc1db8809238e2044372858d1a621c0ca9b942b18990a7e11c9811024d070e11c81c32d3e0a7c1a888c30b1a049c609429fad3e070c9c942518d32014a10cce3d1c6e193472141d5814e02a406e80df27f105d601c822e81970fbcb3840338b2a2a0200ec51b0a7a045c92183e3003a0d740ea401d87c600cc33e8031248613a408b838f0a36470490c853b28ee18e40a182ef0196241c34981752f86007451d41d587c600c42748117071e146c8e092190a7600cc31c814305de593410c87c70c2645d20bac3e3071e146c33e86931dd60d2c18940cb86be1b34c10817503aa1ee4065856f1ec6020456c41d5876a0d7c09781d501b20f9497b883b148105d61da835f0c72321412883d501b229941f2817511d6593424c916e84a30ed464281d5a50e36da019c51b0a76050c08b838f09d24704921803107c607540f58f030066274c13793bb075607bcc1c91348067146c29d83ff248648640a180330a3e0fbcbc586710d26585c26486130ab216ac270833683ab0e3c013826f07de5e2c338899d03aa238a08bd3bf2486277c1f1851b0d1e3b9c1f7814306aa0e3c27491c1006219f414f86c72d7209441379035279a22e408b43378b7e0cda274c1a313bd0cde09480e11b1a36248da83371fe50d2e90685db06950c8698582a4853f0e3ca1d905b00630f8c9219471053e146c29e8143277e106420893f5007200c46ae429f8a3614f414f94b9064216c41c786390b5e3c440d78465a6620ab214fc465071e18e44ef93bf083210449fa814305de00c4190827127fa0a7c31984e923f260840d493a688cb11941c145038b2a30d2232d3bf24860f8c28d83550d1e277c773845f06ae1ab21cdc39717ed00e601c829f8c72176c23240318c7200c405380dd29720e6c14f446584e20a7a137c03b13b209ba1fcd663045d0f8e28d824b06160c344ef919507c602a476c803b07ee6354a8c43e3849619d4185830d13be465431c86970a3618b431980a704da00ec9df83ef29b2155c2778161127618e433a862d09de068c9cb431b8152140a14fc62f266e18ca125c24b13bd0946b5c803a8497050c34b8639071e146c33e81512aea632c175413784ae43ba02cc059026e0414853413784a23de4286838d2e3e4e940828763252e008c14f83e32ca24b8c23289130e1101660bf81370636092c06e8058826f04dc18dc023020a4a5a09bc35527123de4286817f31224e941518037026e0e34125829f01ae0f8c85386cb2de614ac51b831b2c1e4d741fc90448aa738e435e454d8d2636fa09bd037227604da295c1370a55094612782510046623a02cc54100b24a32295d87b206d14361aa835c89ab596ca2044d38402502a264c3a906f912fec489425054912cebb79626895b530caca44aba7f6301a23ec39900e90d561aa88d508f912767998f2d0c9a3c92014c029127d12662e985f923ee18b223ec6c92746416c23d435586aa11f224ac5971b5511f6364868f29cd0d563f694a124aa0d54abe847b83de08e2009c0131f0911c62ca8c9a886f625411c4435a74a1d341564433a6f61c420b4d7a72e1d01a69ed986a805300a4805843302d201a2014c0291dd2096c12c90208867402caa9442d80da0b9cb89442795620ba457f44218a363b9a20fd6f5156d1056975821684d336b42c88ddc84a70f941348a4304a6085c2ca88d5148d09a606c8253042e0354176826907aa13dc11c865513be146c29d87f7025e0ffca688a4e84d3094c10b859504724fd4523425394aa0f94134926914a2) (ReplayFast.packedGroup 6 0x1df404c83bf0b2e0cea04dc7590132026c04f815902ce05f4451850d119905f60b3859702f9059e050877d0eb2003c0cf88912a9e58a444b869d06da1a142e9967911290566a3580a124ba003c1eb88908143028404c800f077e0942064c67706020c5c097950d0b3e2762050c01d0efa03240be80a112fe059c492880f13320284064897f02fa20543ca88cd001e425c16240a1819205f440a8795001e026c04f858f06660d440ac89ad014209cc1c3835b2cd6030483a91fb1fb10566109880f0512203c246877d24ba1f6c18a81590cbe5d0c96a43518b1e1df404c83bf06750cce2c7877d01320efc199833b93021214490954f11910cce2c7828b135a0b1600780990142409c1ad428b81320efc24680c1104a0e3c0c583d328410a263be8099013a027c29e88bc833f529404c417d8eb2026404d817d033e228c4e28870833f05f43ac80990136027c0cf952f138a21720cfc89f1122163c452877d2a9e520c44b417d8eb2026404d809f033d0326064817c833f51ac455417d8b2e2662064c4971012471c3be87590132026c04f8597019224044d491bb2bda249431e802b11460a2c10e8870805702641df863904e60e7c242802a8193165c4d48597102a1e543be8099013a027ca538925256a156204cc00f01321a74007868111da003c3408685123a05f40cf80c8850f0f8c11c419f801e1a0415f893c82fb0f5400780990d4204bc340853113be26a20b3d54f1199056646e954f125d02863be815902ce553c05041678efa2494aa781588143163c4944099819202844058167001e08b440491c70efa026448889d50d0a067c497827302fa0e445da83ab018226ec2ca898682fb1b0cada817c833f027404f836e82fb18f4c77836c82cf003c11688ab02ce003c116880b0efa1d6404d809f2a9e0a24173817d135a067ca418864833f003c11689870b2a07bc4dd417d8b1e16442c68987125e26644dd83850d964aca0b3c00f045a23720acc8cd0b1e233a050c00f10161d64064809b013e05640b398e3014221720b3c80b019205643be8167057e202c0be801d0efa553c49282390efa553c2c78929001e5e843348667127a4a542cb892082fb003c00e88cd0b1e233c11c97a10cd2199c47692950b2e23220b3c00f0376225caa7889082b3202c3be88dd2a9e0afc49740c99182032444d809b013e059c405875909fe0a2a064c0c9001e059c40491c712d205f478a8391239256d40ac417d82ce202c3be848282cf003c1db89688193230447b8167113603244ac4167801e23dc342869d10161df42418485129e163c00e89488193026c04f849881430b9c144402b9a9a5af2007c00f005626c4064858f13461d6c9df89df07fe273cba488e6805703243ae87930eae4b4c1a8800f12c60284458802b013a027c4f194a7126e0ba40cf898f0b2e268cb0a88428193003c05088b106a252944b140a186a20284242800f019226c20acc84d06d90286007838f06a2258c04c80a1013624dc06489b113c60e540ac898f018212341a38ff726963eda0acc00f003a165c4d140c9801e163c00e89a28057003c4e1841f06a2003c01588b10192121449b40c986a2003c4b188e7005622c44e1809d013e553c91f877d04261e3c88183928057003c4e1841f001e027404f88e7005624dc91f821b111100ae00789c30cb20e4a007c3510056003c20c828701922724454890b00fa0e5c18196e710f10326143841902fa003c2c688a5120a233c06483032dce21d2064c905072e26d2007c23913be0a1c264800f04ee03240ac923b06a609d40b381a31f6d059e097809d014206a499493a521523c6c84a825b0a55056604e80a1013642bc0d48fee819313240078277013218ac1ba965e801f132418483890702068c143822b09920e24184837b058a0ccc1a9960d07020c7c00780c90136027c0d280031f4a3efc77798891fae3b6c0b38158858b0c241c483810136027c19d8fd882fb13240ce828729060e24290830910f613a41c083b106620d4c13b96b5247662240be88790b2a21ba0bec67b013a028404d817d0d4a1af417c86231e5505f640982c502f914ae04d809f10b22174aec887c8a43132404c8239079b0674b0083890a3a0f348e085b1201913a6184809d0142026c4d0819d07620ebc8578fb10922257220cc953099210642c6894e8833254ca418418858b0b1499444c989d20a1c04e85210992225cc0088908a430a1c44d891f013a027c460923f09ff086c43444e9850e22d449e809d013e23b4574888c8993026c04f84c8867706a419d4483923e553c46044198b2a250a143c117047104e605b80bb018212140ca819904e6410c09c803905de42fa015d89506a2027404d809f0a5614ec27f802b0aaa07b436385c7050e150427485970b2216944c842878d760264050809b013e5c0ca2c98a90006400c7ee8531050e25fc2c8944313210a1e35d97030a4210642088379272100ae27f852b0d8e17042b882870a825cdc015428789fe14ec14384e90b2e170435d809d090625244d49801124915c604e809b013e15560d181af1f5a188c7db44ff8a7614ac934855509fe0264af786c70cf6027404d809f0b823c640d3893b1f763eb47db82cf058a18a47d98faf1f7a1afc45a82e912d11556af7838906da1b1c33d809d0136027c2e3941f03da))) (q (ReplayFast.packedGroup 6 0x472440896670fc61b9439e85ed2d4e132c07d824a866731ec608830306a20ccc69b436f87124e421a8c3511a2a31ec1b78d390d0a34d41ad8d2309e6271c1ba971517210dd669a83511a2a0dbc69c8c7b0d0a0d6c69184f3138e0b6c5089017042634ec34e8809238e0dd42cc85d9303d0dbe1b78238870b5d3c52d436fb12a34d458083511a2a2e449a6821d07fa348c31b836f0c7a63b413187dd18210dbe5c8970f0fea265c60843519a6a0d4469c8d3b06de34dc2e98c7b0d0a1a7440886e506b63044c718b91071e2c04c758cc5090a09cc46593df04490dd6adb92610c7a23fcb10436f98f61a1434e88110fc633ac580435186a234dc1b6d26904710d4669a8c7b18225c74580433ba5d63042199cb01128e34d217bd53517c90b2e34e8683076e0bdc1f182cb17c2318cc718df485970bdc9df83ff13be04bc1f1869d0cb6195c1db82cb17ba17743f0877107c60c5c5b442cb85ee1a841db82cb27ea490c19998e3294604a2199c0d90ade30b2165c2f705960edc19980c52f0e638c2c88dae8667510c8e2967485bb15bc2c8924315050b2e17b83e3076e0b2c19982f707c61a841db85690ada0b7434d8a1703862a82199c2f707c61a7434183b717c2070c6fa42f78d3a1a0c35083b706660bdca57433384720edc19980c50b1e372c59b98df188d0cce35083b72aee4714a6f42f78d3a1a0c35083b72966373cabb858f01890b8e29283f731a50b7609481c317590b2e53f8dea801f003c96142c5801e670a15dc00f0db50a2e00793448513003c3b04281801e3c4a13fc00f2559092e00790a08037003c00d4231801e1b4a107c00f25890826007870a83e30b8c5ce82ed157d076e1e08d1e83a7087c03641d1ab8609320e4d35f097d067ec768294832349b41aa8356830f4de459f417d819e1dec8814167a29a34320accddb24d2374a0a0d7112e0a2e4a095c78f078903160958de5018a0d546a240c598a203146f18ddf0b962d04a7e82ed26ce1f82084d86b047103166ef80c51af204ac6f292690c2231441df8b4105da55b410f878f1a1a4da408484f12bd25a0a095cc510282377a062cb41018a37946ef98df18a103165a080c5152a02046ef835502b1031633d8b4106aa3514176812b195e059c3638ddf18a2031410f97a507fa33f47cd8da082cf376427b8b4106aa3e7c6a2412b96820d546a282ed0256110c834835322923764a13900e82b3351414b8c50828f0e24af7412b82b204ac6f285630a9104ae0ac8b41028e32bc6ef812b1b7a314418189df277e04bc1ff82dc828f19ec4db9069028d05665a08443152a5e74040856f0ad636f46f28dd906aa377cac08d4516820d5c1f18c51053a2f3a0a3c5f71bb215748b28dbc818b314418183bf179e088c5a082f904565c4411880c521b904ae0958de518a20506c6f8b40825731440958b410a5a087c0a082390a6a49a465f8de2825714b46bc84050256088c5e78593312a3762095c67b0fa204aa0a0c67b26f204ae67e82392cc21b1cc33411382260a041418e7a8227395413f8e568203264c3fc828121a1027622e84a90195025e0e48f2081274ebc388405588864a0200bc105012e024cc9c805522e640e400b9185013a45e48c082bb02f2420a04ec01701264e1c012801f012e53e404e8441028243ac7fa85e700023e448a581db02f20b2c90340178126015481c993922e64e1c8758025003e008c04b8165002e04048bc854b300620140a390832302179c0a0811303b607a400086cf055e5494ad881fb0e1e087cac64101a70e64e40498055207245cc87591810a66111c2a0806d184202d610f8128802f13ac2709179002e45fa04ec09300aa40e4c9c9173012e059404e90b3022a05e48c0812b210502760758093327245cc9c390eb007a007c04b94f91fea04048bc801722fe027426e918522f6127c0ac86fb016a506413d914b03ce0bda0acd2c12fba460200bd93922e6024c02a9039012e0594a7c8ff5088a005c8c04101898e45cc7fa84e509be45ec8bf95ad07d24f9c37b879708fd028669a8d3b1fce34da04ec4e103a5026e04d809d1501027e31b809e813b18dc0198a6510a6027433e91d715321634549809f891a4fd40f8819b0a3a064420995d71b224aac5c5820f041102760198a650c6e214c54582390b1e1b2c54991d92466123443185a9283a07b4076409b806629942ca81ef153102660078186811b4bac129403380665e0c0468253154a03641ca88eb142a5ff44fe408d80662a4c046858f151502360198a93011a163454c408d803a2854add80d910a62a946aa8a3f16f60c2431b838910a65834b3583811ab20664b44850480672a9404683e52ef22a6404683e50cb200ca046c9fd01b25a6c54f402b8ba60822007c00f0056202c1db89d5111a637c476402b8136028400781590426027c04e802b076e0c2412589a880570564109809b013a1b44821809f020202ec0b38099077e121401c82db070e09cc015863d0596074433a820b12f6240404689a8820302641df8100813b1df404c809d02fa067c2af88bc833f05f4050877d001e553ca5588f282fb0564109809f013602843be800f076e05f4aa7893c82fb0f8c46641678136003c342801d12010566050925d001e0edc34e91bf11d9027e2c7809b0142003c04f828b076e26d204fc58f0136) (q (ReplayFast.packedGroup 6 0x3b32037c06f0cce1adcc0795a10252051c3148ed3029a525c73b85eb1d7a24cca8086291da617ac75e82c102c6074c0dc426ba766398a0e9c2370c7e2d3a0dcc63f1971058e764844307ee1adc18f80111c5e03d49d98e6302c6386ccd5846132321314b02416383f6095ca119438829b1394273855b1d7a17ac73b91b9066a3a8a0a3c6670d6e199433485e11f0e4dcc316406f8cce1adcc0786650cd201bc769864b13164dca037c5cb0d06199c33e86b7301e568409482db00de58a440587db028e18fc4e39595188e366427883ff132e13141488bc4828f19f4c5f80351e7e08e2037c59700de202c19d406f8d6e199c31e862d0d06603cad082db0fb6051c13d8291051e38bc7318049292e39dc03782c10bd63af4272863f138e5654278912507fe06e426299ab113a2caa0a3c7db0c7e057c4ba41298cce1adc80a40e19b3638ca03acec91c3601d401a40bb8cf608ac33e835d1c1639640008d9b02c602b412b822d16624edc56840b598b62fc45688c5f11c2301203acd6b278a114c759406d84da603c9d3404b8c760304244840f098500d60708355006a012c070806d00ea051c660407583a609aa036c0b500ea09ac036969b025102d6135806d016a4bac3b786e50eba01d407080350d8e16d433d81290fa252b45c6842d051901d6070826b00ea01b401a804b025232541aa8d2126ca051c9a04075806a01d4070867b1b1625f40a680c50b1e16446b880bb1acd09ae616803501c209ac5f3835500da053460688f901c200d43638f050b3254fa135c26b01c200d40a688f884d7038403a8c29006a1b1c463867b20b602ee28d8312806b02ec01a823900ea30a4070867b0a36175c4638f61217502ee01a807501c2074c05d92551a3902ee05d80e10cf600d414285d70472074c4a0826b0b2a3d8468942858a3608e20e9c1d300da013c094426b825201b401a807d04d634646c080751afa08e4b4d829306123baa135c035063e09aa0bec12f02f900d605d8129050a00d41dd8351181a31dc68c8d21079a33041e183270ed2589c00e8b8c879b0a1401a83bb06a2250468c83cd0787163468b43bb91ea00d601a8c2d192a36041dd84152c4a497411c858d0f1e03141e1839113c24d0220ac035185a074e0e98128877700d46c085951acd00d61dd8035072e038411c807d0606045c5d296e700d90eee01a806d072e54fc17692f10f261b941bbc5b70ca900d61a58b6d025200d45f3428580ea362c64881290176347411c801d072e01d45d4969d185109ae0709255191901d6070835506ee01d46908075175a01b47f5812880eb0a1403a847d00d901d6142826b0096038403a8b7d2c462e341cb939c80eb0a1402580e100ea0e1caf7834a80eb0c7c02580e100da01d4aff87b8850b09ac0708377050a0d545c6428584d60a141bb8b7d072a54f4036437781c219eca5680e10d8e0d2a1b2c63f0d0e5dd2142c26b0096038433d9623050a2e3463b94750d8e0a1a142c06d0c7e0bb432888510ffd09ae03686d70251012e025826b0d66038433d98668097012c60f88c704d61aec840859727da3082135c63900962d64135806d025202ec216804b043a2fec616912d0c6e1e3c2538c1e84d702ec606804b825202ec135804b0c6e344a025c639009609ac31b8b9e8097265c025806c84d718e4a48822b00da02ec17c842d10ee1fd432a84a5093612847e090d9219e4352034c0690d5d076e359905a81770d5407040b7816e02ec78a83091ac65254a0d819905bd03860ed812901c209ac11c88c7185a01f485d858d024e308a070c1db01c20b2c40886e502520a140dd806d0c32637c61680cd18521a542e9836516b249c4b87863d07750d9631c921f170e19a461088f9252a4f0a142c1db050a0d946168c0d2c164c021b2c1db04d604a2142c1db01c20a140ed80e10596202c3ed837702510a1618482cb102a1e54094828504123084c71938b1b462e82142c309059620543ca81290b1e5de447c8d1731c64e2c6d18ba284d7637c1b241db985610540ed801d0fa9076e20a8d6503b604bc2c887d5293e35da0edc41904d62eac20a8d652db20c742c8876f24ba35dc3ae878f050a076cb3d826307221c8220ac41519b2106420f8485083e35dc2c7801d1add107e20c802e882b363420c8d1f072a23ac20a8baa883307bc6bf89790b1a165411c8d77013e3592146d70f051a195432080fc882b5ff41b243fd81e60a0c17843e5a462475478443d7814e02a4a07430f861e49aa1eac0c124110ec60f494ba83eb084c2ec4101932604047a38fe282ab08ac0aa41e383ea078c6ac96c3085652221d5d41f190d0e8e106841500f90e4e2719306870b277c9d643758d3223f219dc2cb2bf10a269648ef884970e5c9c742099a6a3044050933f1a71028621b82091a6a2e440508d3706662c0417c9715043a30441158d0d132e4344308874506a60e1468a42099a6a2e44bcd8d38814334d469d85e7049608240508b0084971a1c31f907b2bba2c02104c63f0412092c32742098c7e0824328824b8fea1f6c60896111601082626681c506661a1c31f831f128a0ad407d82090f1249e41d1824b0ede0cec4af96a10fca1f6c60882232c220a2219dc333063e599c19d424b8d0e18fc2e587df0fc625d4b3385ee819b18fc2e5831f05960334af182072c6e) (ReplayFast.packedGroup 6 0x12470d84691c1e004c0858e110022382422185e70246381480c9912824738442348e0f07ce01c470684430bce199433480ef8bf6387426c842f258215440088e090cd2138407795051bf607344ae994f04924a1c38440ef89c21adc0de8e01021a47a42e0857f0a1e653c0d784c281670124221810b0026179c008804301663a2c75e8ea704b603dc15a80870dd64a64c898e6f0bf63afc1d281471cfe3aec05382cd126902ce0218013021601240ae84430bce00443338665016611a47498eab0c1a58fc12d80f7056a0b5404380ef021a1bac768879f0856627476140b38086004c085804902ba110c2f3801108ee02cc744825b01ee021c375879f2532644c73685fb330e3ad2077c1c5024502ce22185e700220f9c0e78e870166095c7428e690bf63a5407782c309b200440079449038205b47238e3702361faa059c0430886179c00880890dd61e7c94c842f01e6136473485fb1d2902262218011010e0224059816d035e38da0e7c3e70086110c2f3825b01ee021c375879f0861057622185e700223b3470b8e911d7211a4021825b01ee3ac404383e70dd61e7c94c842f09b23b3c2fd8e7501e707eca8b4049821600cc33d803502ba41dc01a8033002219f40b08e091c1a384415a8071088e383c20e84a9096e125c7098dfb09a201240798283244207149008e1882c300d400886b90cf619f435b8455089e3ab4745841d096e096c24b82ad1c560a0c97f8165039d05767018e5d089e3982085c013021619ecb65410b9c363b3421d80978d721ac435b803502160584031802f827a0e72009c0330022025c01797db1c363a4c7318eab1da203dc15a825b008607140098501006a3b34091810b23da3af2009c09700661ac401797db1da23aac0e28e1b1cc6010c0088e9304b60ad407b8ecd02463af426f91ed1f26042c0ae801302a70e947414123889e135c14540ef816606bc09e8e36805f025c019802f0a124d7422195bd2fb60572017c03300221ae435b802f055a220c049402f892e1ac404b80330d7219ec35b802f0246054c7c280ef088618540aec0111c363a4c7318eab1da23b4c07b825b00860ad40a3c1c509b60a2a077c0970066004433d85110c2603bc0818e1b1d26398c7558ed11c5e3b4c0358043056a071414195a6824700bc333867b0d6e3e1c38184a9024600d4309917d03ed048e333802f0d6e3e1c44184970066004422197db1c363a4c7318e2f04b61cd4a0c40b3802203dc0788e26805f125c04b8033002219ec26384df09f600d4309802f1c363a4c7318eab1da200fc079828300d60ad40e29220812f1ae433e84e1012e034406d80dd07623d0204bc4e10066004404b80512fb63acc70d8e931cc603dc12d810d240217042878443092e021c37686f90e66506471788831d860fa420486b90d621adc7668533035e0e72028c0b31c1e014470140978cf6025c2348612812f00cc0088e1b1d26398c07b825b0086480449a85c108864d740438497096e1bb471786f9283100ce0ae80328127199c35b95510c5900ce0e98443028e084c00886b90d6219ec33e86b7012e118cc848e1b1d263b3402280f7051a0e74c6b8e7704b20acca4386eb0de61c5c3b381810e22024c08d811d04f6393472882f102d64a6c0918032851b074c04b846332a1025e0e9809708ed0a1666d822a84d7060421940978cf6051c30a822b03a6004433386650d721adc334826b06ba0a1419a860f012e0aa4b1585c123d2220c0d2930e850b19a4384426b8cf6051c30a81d30cd205ec38442438456004435c867d0d6e04f42188dfd0f4a10cca2a921502ca119415381a91c01074e6e180351c36042c76641638cfa0fc42548424828f051c0ae8e9882c319f422e93a882bb019400886b90cfa1adc11593df045e109425b8464828f004433d8e851c16011475186190c2a118c22185e71d363a7c0a38001290e0536375879f251d051e0088e8501ee1ae435886b72732635c752855309b205b4a24410b88aa3aca059c0450086396a017ce2f275607da00cc36b006d004605980190cd60044332802f07b60d12017c3d1016500460088669005e18047c7802f0cf6186400c833f01660cd40858011005e180474d85fb1d4a3a5c0b082c7063e0efc2f38443330e0bec3d287871eea1b84750402f805e02ca074c67b0456057200cc0e9016619f400c40e981d208ac059867b0cfa0d7472c8d9b015a08b4b1e85671d3d03a60a380b305ea0bcc21c867d029a03a42838238829b02cc21c81dd1e21051e059867b0c3200ba07ad2d118bd02ce35b8667301e4c32008c67b0c2a0042037c67d29962a5a008c011005f0f6c75140118cf6652c99c8011005e199c332866b0d6e62141219467263e36d2008c06f067620543ca88110dca202c3be86670d6e603cad08147002238bc0a685b5292e39dc16d86510caa133c0b180b301ea2d94569821d04d503d60378c631d46199c35b980f2b420b6c1398c07262a0f6c60c40b381ea133c16089970b2e02cc37d86f70e021cf43d987c30c8a13e434095af043e54720b1d4971cee098c33e8dcf18865a7c5e08291051e09cc7178e6319e203d40fd821f28ba4fa4c64927a829b19f411c414780de0b6c33386690676204437281471bce16349a98ddb1b2236aa0a3c12900de199c35b980f0cfa371c79f80350ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x39a40fd8e090086004c9ad8e8f0cf6014401985e70c32110ca1c86eb253208ecc8a85f91dca3a2a024c67b001e014401985e70026004435c86b700b6017470a8e050c9a644c70d8e1d0e86186402485f90f52110c15680759c226274400996280bb00cc33d800f00a2016c2f3801300221ae435b935b00ba39cc3268e771cf2186402485f908860ab473794390dd61e7c9a488011ce26574736405d806619ec007805100b6010c2f3801332261cec94c86f90dd6521c22180890c323b24091815b32923aca02dc5e7001e004c7018e531cbe2c8c3268e5d1cc617e4732405180a2016c70182591ca5016e12d807880a300447048e5704ae39a2024c0330bce19ec30c84430092003c009801100a2382472b8e6926b648a4a1c8d9b0d0a1bac7dc92992a3901462f3864d00a2380c7298e65164617e472e405181f619ec6cd815f239256dc15a84cd038a0a047028043058901260078013002238547398e8f1cbe4d6c12c9227322500ce0078013002219ec33e86151c363a4c7648e7726b60acc12c864d1da601d422180330c523b0c0248e63057a50e418f86f332961d9c1df82f104f608e40f980ba809308ac996827b1c5e480c990843e806719ec30a8ec900223a4c12c864d1da60acc9ad86b90d6219f435b8e83006607fc02482130456014414a8b4d12ea1f843b8805b063e4f24cd3804102ca10cc1ce405b8cf62b540088e9332960efc975874e80a319ec30a8e830066199c33586b7002a0cec16b946310121fc49b087732c6e0c7c96880b4809300cc0088e930d7219ec35b8e63054a1cdc6cd82bd00a60c7c116400f8026004435c867b0d6e08d40078615292e386c7498ec90066012473182a504b6366c55d8ab90c9a255a024c0110d721adc1008284806709ec11580111d26398c13e8e82801f00cc009805b00ba02240248033002601440074089802619ec22186191ad5014611585e700a217ec7648ebd1cc6096cbfc40518cf6014c1df822b0bce01443268e6504b6010c7728ebe80a33b2c75b8e5f056e096c021810b0dd61bcc3cf8767313a0ff4760995d1c59003e33d805d009208ac01985e7002602242fd861900a2110c0078eb6811335ac23a803480a301442f386670cca19ec30486190886193475f8eb51cca20049b6810a80bb00cc00986010c0a3b243268ed2809300cc009804900b7386c2fd8e1d0c9a3852024c0330026012475b8ebd0bf6193475f40498066179c00980110d721adc02d85fb1d9235ac01a8475048a0ab4731995d0086042c0248ec280b709ec01985e70026199c332867b0c121864221805b001e017475a804510021e843d486f90dea51040858e3109a6399202ec64d0065003e008935b0cf63b2c75782b709b2512400781651d3a0d7419883351d520704725405b80221ae435b8245055a657402d8e5f1d82010c7f4810a80b719347328ec50086042c024d36d269100ce2f3801300221ae435b8e931d1e382430085fb01f23a2c74a844d0092016c713805d054a624474281b3066a3a1c72382c30382003c40f80331d11017600880130bce382474986011d1617ec74a8e8f00b6389c0248e5722be199c35b815f1d0a0174744995d0c59017603580f9002219ec4009449258205941ae8331066a190c7438e470382083a02dc0111d263a3c07c80491cae010c22686b90cf619f435b80ab055a014c6cd8037092e58ec02d8113059a078c11c405b8162207437d4049802219ec12284d304563a24713827b09a900cecae8e8c803300440898e271c4209f471240138cca19a477f8097006619ec0098ecd1cc2118c0ae8614802702cc04b8443002600cc008805b0206024c23480510032017402486eb0112395ca438e528113110c008810b1cd2095c044404980221e7c94c80f3009203ba079c0111cae394c72a8259235503be7458e691d120f9c12b80f28093096cc898049251e39b200cc033012e004c059805b0206024c234805100320176086897280330b4c234844300221ae435b82a500ba1bac077867b0d6e072c4ae8d9b0032014a085c25b2241017600886b90d6e0a9423484430f3e042c02e8e7d251e39fa085c4431cba4a3c72d405d8f3e110c008805d1d164a3c744405d888619ec12d80f7056209f404386f30ece0bc41df805c8127110c0088e931cc6096c07b80430125040e05980970886004c019801108c611747498e6300a2096c07b8093810e1bb437c81531cc60044749897302061d04717405b812e110c019810b08ba014405984631cc60044749825b01ee021c37987670bce004c35c86b10d6e04a409e839d00b6024a091ce6300223a4c35c867b0d6e0ab471780531b3649c424b941880b7004474980f704b6048c73b82b3057a0c7cca583bf05e20ff413d805b1c5d048e1699500821702cc04b84430066004435c86b10d6e042c7498e6308ee3af412d80f7008604f4944839d1d86018c0b1410b8bce5f6a059c0130cf6386c30a80970cd2653c384932f1c15025e019867b0c32386c7318ecd012e0582024c0111d16644c73740138026179c019810b0092110c0598e031cc63974730846900a2396c0a680ef8022395c07b867b290e0214729816502d639641ae83351c8902ce02484430216004c2f380110cca19a40598e091c363834708846900e2383c1f3812304aa03bc70241238166) (q (ReplayFast.packedGroup 6 0x8627d8ffc8013024c00787f5018a0084004838f0c764b54837957b09e25e4c327863d00464ff413688f100c20c6c0a185c504710026007800919f620843fa80c5179a313c111807f25d61dbc31b87df0046177c32796fb0cae350c36085b723ae375a03fcbcd04c6313c3ee8b3e80430ffc0048cfb030e313a004c7f513660e2404386b30042002403f80ab017a03042588bcd012e2cbca0789d9196a0bba04bc3ff04c65cec627407f8012025c04389b301624fdc03f827501da0774b27407f818a021c3598009012e4fdc26080b10da22f3424589b300465bec3288d4305b607740ab8c6700fe03b433a84170c26192431740b1810e07ac0f686cc812f0ffc06284f123c6193c7bb863d000a0a52004c0c520de2f3404b8277016218f431f9089052a001c00484f12d621952004c0870d6626ccb2892630012358c1c883a9195a350cb4e8c4e8163021c35989b30c9e5bec2788d432ca2498c25e80bd0916121c1d4836e812f021c35980c513662cbc011864f2df613c46a1965124c612f405e848718cd008e31e863f033d008604386b307121fd40628097004600842d680bd0e5e01942788193032a130c3278fcb0c7a18fc13a819e812f021c35983890fea26cc04b8bcd26562cbc4ec838103323cbc31e970f167d025e04386b31366030413993f1165e0b6c4ec8651292a18f441a4093989e016c59f408b82fa37b2044c405231d021e007986680f3101401a407582b257545e4406fb1d62e0a02ec00f1f35016e10f887680b32d7c0e18c4a80a318f409d404998fa33ac6a0403d8d960eaa019c21d301500be1398639070e0dfc00cc1390da100466f381c317a5003e024800f0d721ac435b817f005e003c008803d0cca19a47274011801e05e40078667003200f402884670cca19ec00886b708de1854307938900661ae49d284c5055a014c02c9271066a03a2028c049001e1ae435886b702fe00ba019c03d0032003c008846d08d600ca024c67b20ee006476780111d22003c766846f0c9a3b1a019ced31d2619347644019801e00cc9c08049027a0064019800f00221ae433d86b71cc2366c9c282ac809300f400c8033001e1994334804908ce4a7c00780110d7219ec35b93a502fe0ab40704049801e05fc35b80110d72012415680190cf60382024c049274a003a024c033001e1ae435886b703060e7200cc033001e061408280110d7219ec35b8019007a10d49d290a706c249c4262846f1d9900f60198f8b001d006600c8033001e06140248603007a566a024c0190066003c9c081850022199435c86b70cd201bc9bf8551055a0a9427682d112b900f600786650cd249f430140198c7a1664adb80110d721adc019800f270204140e68f53054a061433e803d00924e1400c4049942e159c5e2403d807a003c0bf8e3e807b00cc0079381020a07347a98599030a00f431e813d1f5100f600886b90d6e0a9433e813d1d223984740827d142e2f1409a8b68806707940078ea308ce003c08286650cd2654c2ab401388a200d2007c00f0026004433d80330bce016c02880491c1239ec734935b23564a64375803d08861864749403d802219f4a1c80870116395c01e804102ca4dec0a58e36809319ec028805b0066179c007801300221ae435b804904564dec13d8cdb004607e402e935b00f239cc15999110e7a4a643b286eb05e20efc03a84430c323b2203cc01126b61adc35c822b19b607e4011827b26f6179c358867d011201e41df8093010e022c0208165029638d41ce8219164617e471d40938dd61bcc94c876732220bc41588e6680f3022401a867b0d6e004435c822b19b607e401182a927be4dec2f380750dd64a64c88800132ae01e2044c67b0886186487940758cfa021c045804102ca052ccaa405d80b61adc00886b9009208ac66d81f9055219ec02880330bce003c0098e151c0a1934c888e1b1c3a1d0c30c85f90f52110c03a405180b600cc2f3800f0026004435c867b0d6e014411582a900ba022470a8e051c16381c70d86190886024c04b80b108763842058c3ff085211ca04bc4431c1e641ccae8e111c2e384c1f6824302f637fa049c5e70cf60d7418f8ef90e861ea43268e1d0bf201d2044c6b700221ae411582a927be19ec33e82591ce639dc30c807902ca10cc71a816d1ce901e62f380791cda6404375879f100210ec73740798cfa01e202ec05b0d6e004435c800f00a208ac15493df0066004c33d867d1d1e382473d8e691d0a4d6c749861900ba3a2403cc0c132bd01762f380110cf610ec74584cb100251243d3816524f20d7418f8ef880b7004c008805b0456080c996827b045e0194030805d1d1e38247138e891c6e128c229894b02da3a4202ec05d00b6080c117806100ca08ac13d932d0066003c009867b00f209647398e231cda38d473b94410946114cb2d894b1cde05b432685f91d9d01e6009805b265a080c1178065045609ec019867b0111017602d932d0026080c117806500c200f4115827b0066003c33d805d00f2022670a8dfb1c1e1934a208e1b1c3a596c2fc8e1080f31adc262867d00f238b475787cf088606fa03cc5e70c9a01e47598e6d1d6a2c8c2fc8eac80f3179c0ad86eb0dda1e7c37c8801288238bc71885f91c5501760088e8f1c12389c744812502b5016e00880491d2600440248e57001e) (ReplayFast.packedGroup 6 0x5e82006c00f045a00d4568800d1882158c00b807d09ee16342ca933d001230d440c8b62802f003c1c686cb28ee4ec4938400d845a2b4434c8619001a005c0f9807c802f08b462f88df0b1a00240938502801b00d434c835d01b2005c2854009801e003401a8097009234fc0048021014200e427984f71a4a34f43639867198e52b45c980891825008604b80208073025c0248d3f00723504004800d006a01d405084050ba62c0c609821f26f20264b968cc705b6050446593df2085026602480971606087c9bc972d198e0b6c909814080eb025c0248009022e4efc4ef8c1317260ffc20640398012031404b8049007201d47bb409786aa002203ac3ff277e028201cc00d006a03142028f768043012460993bf003a277c1ff8b93025e4aa469f400d801e0124004835512a234fc0108b030072350430892690876091c2fb8d3d182600340508a5d026a087c2b090530e2243f201cc00900920d5469f80211606031436b8b9307c610da010c00900920d5469f80c5129a31f4344807504f600e431d80c1012e350431f809907fe55ec01084f11f060e441cc8cc727e247e41cf409780ea00e4060863b071e00241aa86110ba6551c493806d2a4100e60048355009234fc04b8d3d1a4a13d40628075022e02842038f771a82184463e86890ba6417c01c89270c7a192497d8f832a420e648218cc6812f0024c4a807580120d540248d3f018a2e4c03a8d410dae2c0a03ad269291e08e2024c04918960124566807517da234406283bf05da025cb7e87f50fe61ffc3ed91c70f2a4c546008309015601f405782f9045645340b385fd21c617c49329706815f0e2431c82731e2a02dca5f82aa8157003c0248acd05da002406280972dfa1ffc3ca931518021b1cc338c31312a012456680972dfa1fd41768b5f229a129a04bc00f00922b34176807517da002406283bf0c7e313404b8611006a02ac3639069295a02e417c822b229a0204b8f8f248157002402480c50c7e313404b8611006a174c56682ed00ea2fb403e84f70b26195461e87ff0f2a4c54b3c8c00812f012400480c50c7e313431e8acd05da01d45f688d1077e61d411a8167312a01f404b8035048e5c1a04bc00909ee19543fb85f70e8e097c05c4075818a012403a8b5f159a0ba41cb80af2dee19041e0878f0eb227143c986e50f221d1c3ed837729ae5cc4019845301f901d60048117001e00241f5823880df016c17694dc809f087c02740498092490c024805d83d208e2024c05d012e012403780c4809308e402e80090d8e01241df8f0e80bb017413d83bf0282265c095405d80ba0d2c03a4097809232aa049c0b70da101fe2b5803480eb003c004868f00ba2f1c45380c50b262eec4ef851b277e04bc03181432da25ca45b98b8306120baa02ec0751792031402e83bf00fe2f2c8a6822b156a050417c8cbf12be0a5c86e812f2aa901fe03a8bc900120174934803505422ad203ad895001101be76f96d080bb2a3c02e8a0f044601ba02ec27b071e031402e8a7b018257ac54782530da2084c037c04f01a901765078497003a29ec2cb8a84809301bc0248bc9018a017400e8d9280bb0e3c00486c72bd6017467c406f80920d2c5e44049818a01246ed83d91675012602480c51676086c87d8cf9061201662e992650471012617480090b6a031413d83bf05f2012403a8034809300248348a8f04f6110cb8f8b3b04565a5a017d0430dc600ba004c06f0126016403f8141213a5c44004806f06b6149c34e80c51016204440488150efa1f8c8e387730f2a025c63e8b0319d6012405585d30c7a4724a5a8391198e5afc017409785da2b84af695670c7a0cf4059407f801201bc04b85271f721a7431e88150f2a01fc062820701564c5405880b395e223fc59e40b18012031410385271f7218f4c6f80b111fe3132058c0090a4e1a7440a8795262a5df463640ab8012031402c8b031a8223fc66398eb1825025e037809399560024a5588151956016469f824b018901be02c807f00de002416588150f2a34fc59d82ed07820e4478a8cf9072a031203fc05900a501be02c805300de084c02c9547003a01fc10f964a80ff2c842cb8b2c80df002416588110dca1d2440587db00b2014c31c806f00fe304c6268acd0d2a174c17696fd0caa097431e85e509e208d4316860f07fe55ec8fb407fa7160022037c009266a0b2a02cc00900fe031402c806f156a5a7c566406f801e002403f81bb2f422bc4004807f045a0b2c405877d018a2b3404992f7042604bc06796cc80b3025c007800900fe03140dd92710c6e475c0e1806f00b1025e00797a10695024e00480c5159a52f4578407f83de01fc67c8093057e32ac5e48b3b00120314340869d10164974b518c4a812701fc67c82bf1956312c00480c50d021a74405925d2c3a2f4203fcc4b16760024062807f1792086ca5e407f818a00241db92f7297a202c09782130efa033ca7d4051876e202c3be94b500a26322004c0091b7601fc00e8bcc80ff01fc6568097001236ec6278ddd1b3e589cb8d876f052a1f7c04994710069024e201957280ff01fc15f809300a5025e00492431b7501fe004807f189e33ec18280092d2237745e68223018a0c5492e878f167e44b40f78d428127002403fc01d1b7500260048ddc80470e241848d6306f6267413a819501d9))) (q (ReplayFast.packedGroup 6 0x1944abf917903fa167415880fb099a01c478f411584a208b4938822b0596202c3ed86990bbe43ac2e48615057e045400091d50bf60dc208ac251045a1a6411590eb0c2a0b2c40587db0bbe173c2e485e512ea061440886e5063e08d41448115218a1cec3da81670c7a18a4327924521cd059e34c98f0822b0b2c40587db12ea20443728749063e08f412082e102ce1942026c04d063e00049b0945d27d2062408a839105765f542e689150cc6146400441bd8b0600220c2c25124e2070c31b808880b745640044051863e08b434c8185063e08b4342869900a61a7413d86391016202440a87db0efa1dcc3ca805b0cfe06f41098975067a30640288c1c837b0c7c34c822d0cfe0c1c342869d102a1e54404877310221f8c405877d0c720d641da9619183a5e8ca5a8ceb064a18f460c8235037e63ba02dc685063e08b434e880b0376016c5fc41bba956203418f822d074e1a6402981bd071e06ea0dec31f0d320efc1ac83b50d0a1a74a72880b15f6302c10a8d0a83770c7c34c83bf06b21fdc31c86850c2a1a7440a81bb037a073c0e698910449073e1258afb043e342a0e6c31f077e0d641da8c0b15860e5c11281bfae425c0413687ee837b0c7c1df83b521ca4b441cd41bb8d0a1a7440587db063e1a641df8359076a208c3fb821325a230146058bfd1586405c2ef839705da1954251898d265a3fb2071c23901c606ec7cb81bc837708e407181bb072e47241cb863d1f3a0bb4ace859910ce606a0dec6850dd24b9a0ddc0272456067430f955b04ea24ea071c2392ef2038c18f81bd047206ec7cb92a483771df43c781ba837b33d42cb8ce906b6342a0ddc1bb0b2e2cacab48ce883772cdcab48cf4836732dc6a7824b1be9064e00485911b26592c2c798df163d05f6200803481eb03d465c409f813e05f46a881ef2d1d05f604f800902fa0efc029409f8376317404f8d511bee06cc6848d0f11d6064a0d9d7790365064e5ed809f1aa231741ca83052dce2d3204fc09f077e064a04fcde92eb6274404f976c83273544365838d037a048c6d685b50b2e064a0decd510d960e34091826883775db46d685910b2e00240c9c1931b9106ce6f4976d29065a3a0bec01d02f9067e2c88008832737a46fb851d293e63340978c5d03261da49768d0907120674a5b830f12f5064e62e92d32ef26084684818903de60746a84187833a09cc242991703d61b9c1d44185871e014a0bec58f1b9105e631d80c482cf0adc160825c82c717d42ff80a082c3099c1aa861882b70bb40ad415d830653aa0add73325e1056619c84730069055e1a092ea82a721ec004400f801e0c820a8c00f26a10536007882e8297003ca564147801e05420a2c00f2ac105060078c8a827b003ca3b413b801e47c209cc00f2e1904ae00782ea8253003ca784125801e4842091c00f2761045e0078ff08227003c3e5410b801e5fca082c00f1e89040e007858081fb003cc5740f9801e628a079c00f23b503be0078f1881db003ca7640e9801e175a070c00f2a05033e00794748193003c4bb40c5801e487a05dc00f28bd02e6007942e816b003c1f940b3801e47ca058c00f23e902ae00786bc8143003c33c4099ac6658f204bc00f0d2e5fbc33c4089801e475a017c3b7091e1a72010cefb006900360088337006a003434c808901420d6c20e80ab004210142cb858f01320022010c035002202ac1db8809238e202c3be87db0d020d6c0068089004202c404b8beb1206325c31c98bf27160eb4109802f18d502c605588e5004102ae044801101420d6c20e800d004259fc350880b102a1df43ca80ab194e311c6cc98e3271616445e28213001218e41c784852c3233d2055d25d0b2e327454195f11875028600881e9066d025ea898bea8113004419b81e9002202241db880b06b6008404b801d11ca2fa44cb8b6e812f00d40088089076e202c3ed835b0042100cc5f85e50cbe164400491cb003a0edc40a879510161df44728097132e2dac980409796a62f8c98a827d2f99022604b800900220d6c34c800d06be00d416e8088812f00441ad833713be4efcb3994428043004401a800d0d32025c050980906be0d6c01098090111008600e8020814300d4008800d041210142b18337012e0d6c20e85971a5e5de41da9639231502661af9779076a58e48b34097801a002404b858f0411025e0088035001a1a644ef814506be0d6c00e80210113579c64494610d261f1a010c56f2b950046008800d04a1004600e805d001a00d49d6801118be003401a93ad00222fc40068035275a004460b8035275a56e2008c0110d0202240108ca32b720822044c089102a28f41258a6080430224405925d01a657c463885971a8e520c64d400d801a11ea008ccb915424edc6e5400d83ce00341168035002215bc1c28a3d025e20ea008c011012e0034a1b86cb045a00242c88c9b071a4aca008c22d012e5a1c11681e7012e0024b018089101600442c6877d1bd6085c4cf92e6802308b4006802103ce025c0049603013204bc044880b24ba16344de8deb0a8253eca8680c908363bac1b7801107223e8a04cd123045a5a1a04bc22d03ce003483f96030112202c92e966925da448c638822d196219642384089a4a63e9a03ac58d0011012600b82388073163c004402183ce005c11686992c0618641ba4017801e) (q (ReplayFast.packedGroup 6 0x1cc00080390022001c31b85d307ae003c34c86930876236c32480490a0200f40294073801e1a64039805281cb174c1eb80d701ce09d454840738c6e044c024c00100720dcc008400f80e609cc2e9820b28360e1c31c869301ca03b47988311001e01240a393df05fe0c8c4654049806e0122072c5d300e6082c1c3992b000200e4008848b01ca297c0bc89d9230501ce31c8073071604ec072c00100720a7c00840bb8c72174c136980f0c920b62039c039000231cc039863d2392012c00082651aa501ce34985d3007201ccc488001002210ec30740398176045405d803907c6064a02cc0010b22338a01cc03900b20c24c958639061a0c2c1808677059620543ca880b24ba012c0628139029616a41b380e48273000462f8c17218e3012072c38f062a084c07240bb8072016433b85d3009604e40bc8141252a02ea0a0c059007204e40bc8309061a19dc34a80c1071e551c0a39208827304e401cc05906160c24165880b24ba174c01c82870746441c2468074820700045ee96ab18bd00e602c830b0cee1a6411c803907060452076c0a12836082cbe78387041609cc081405981da05040b3814d00b1059e2e983d701ae039c1368a90829b03b400385d307ae24ea0a0c0ed0ba6499411c81398c6e1a64044805281db174c07692650325045634c927100a503eea23800881c74fd400640cd876e202c3be925d297a055cb6240bf90d6002205dc2cb102a1e54405877d24ba00046a98c5f25e2055c1c8887b1a1502bebbc800880a30f8c029404b80960004551804b00ea014402585b50cb1014602585b5047200045a7805100022bd4057880b24ba636a057c04b0002245c92189f880a30004568404d8b320ca4004404b8096000434c8ad1009a2c1c0298051164a16440048b4f2676121457a4051859620543ca880b0efa4974000815701822bd49f892591e29012e025804d800207bc5a1404b80022b940008b0711ca2d3a024c639054a063c155403987f200da017c0bb02810006017801d000100be02480010c72075405f802f009600e4116804d18f2014457f404d809200bc01c80010c7207541c7804b04f6013464e86850d3a202c40488150fb61df43b98795015e33a419e8fc32c3102be0c39648809b0124000863903aa02fc1db88150f2a20243b9880b0efa00bc01c804b009a5ffc634404d807208b4017804b2c723e8c3ca8681000209ec19e81ba809300bc01c8001045a012c13d8333192e366434283b72f3218fc4058809102a18f46ca877d0ee61e5447f833d19b900be000863903aa00bc0c3819e805f165c0248039045a588401c822d066600bc4058809102a1df48e387950b220f0400482db009a038c653404d800218e434083ad2af2474c2cc81f4809300e41168597066606ec6354039809a165c000863903aa1a6402480af009a0b2c405925d009603ec08a838f00720c045fe8317026a04e45234039800218e40ea81150072012c0668ce50ba600041c78cc30c72075416588110dca1a6405586cd02ce187c0a6863d13ba01ca0a6c04b0299059e2e986950142330c0cb9091289a18f40a6d6fd15d9045605f800081f7000431c81d5015e01340258ce9017f061c01c404980920002057c0010c7202bc0628238815f0134165880b24ba012c057859718764bac10f8b2a815f01342cb80010c72075402682cb1012471c40886e51016497402582390b1e0024057838f019a34ac07d8225017e09b4abf863d2e7a513207dc21325d6303a05fc59900020e3c16588110dca08942ec826d261902be16588150f2a5ffa026c04b009a000476e82cb1012471c40587db015e061cb30404d80960134c6f981b000208e400b8209009a637c99d8b36809b00041658239002e082440a8795188e5ffc5ff404b809a0d6c165880b0096084cac48fc7025e0ffc05f8001070e09ccb3588f0817f0004026804b06b60b2c40582131f8e0ffc038937b2b1204bc1c783d480e301c4a6d80bf045d012e02595470001034e31d84c1278212f2025c00102f20a1c1ad403ba33e012c138819b007501c613886dc809b01341ad82cb10161f6c000863b071e0304aa382131a4e17942e483ff00da55ec478942100c24cca026c35b05962044372880b0fb600040bc80c1009a01c41a494db2caa318a038c07500f90136000817900fa01d400081790c76075409382388003094411682cb10161f6c00085e507fe177c2e4927110221b9402680090e1a4a14917404d84a208b49388637057e0b2c405925d0b1a02241d1400184a208b49388185059620248e388110dca202c92e93cb019a0afc31b931700024754c76802b0c7a00242c6864f2afe0e8c2788599291100060c28251045a4f2c066931724e218dc3408001069e32f424b822b0d32013410f8167111e01c430c93f528fa159c2c78009091a05341e4893e80e308841658809238e204437298750c7a193c32891c92afe0ad47a180fb038a13349d292211fa90136938863703aa0afc5aa8703154e034ca158ab2800309441169271030a0b2c405877d24ba202408a93cb0d02033415f8b55262e01c40008167154e01349764167830a094411693cb019a4c5c2e982cb10221b9434c82550a2a1942038c251045a045415f91d524e218dc9e58185059620248e388110dca63b4a6a802b0c7a181489e80090c9e) (ReplayFast.packedGroup 6 0x1a5c1f1851b30d6560480981430456016c0bb841108be0be40d181b10aae4cbc28b89d3018e04aa02dc3e300a21b1c11589df02864efc34b901300c60ffc1aa812f0a364fd404394e905f2016c05280a701ba4ffc063c0b71126230c45f8fc511dd02de2c594c510b5016e2098cd30191014602d80508123044c954807c80b74efc00889df02860f8c0a483ff00da016c208905080b7016c4ef81ef0346146cb3981470385016e4ef801107c6050c0f7805b07fe01b4921809b0a364fd409f819f00fe03a43099201039e46c202dc1a300b616340cf406d800201b40c987d1031d00662a18158802f0ba43ca875f002d004600c80c70122004415f80b70c2a036e1ae8154816f036c31b81d501ca001c05b40db857e0d7400880db057e153407194711911038e063823881b718540aa40c783de0062044c139072e050200bc9cb236d0026008800900a5003e2cb8a7c801307bc11c80110206005c0048637001d005e0088016801f0e240bc800f23820e240bc80b1061e215492b400982f2002405480d101b6037406f8027038a02247a04009871202ac06380e3001219dc1be8381059e24ea004c5c30011038e0ce820a818f0e2405580e3018e06ec0e281c309de5b3a071c38904ea0e041bf86752cb1031e36680b783ba1882058c15b0372070a00cc01100a5005e2c6811280230d2c00b80b1032a066400c8011018e0ebc05b930d27e1031e31c8027079e4d8c0634019803a518c1a580b1061205e400b801910460e7c31e858f01c60824af68114803348d41a5802b060202c400b96130c72009c00c40b1803a0d2c00b80270712076431d80c1016206dc0f495f5098a486c4ec949483b307642c8820683b30764105c127001107661a5801703b1031e06388fa840f163c0c241c582f20712039c073062d08064878a70813b1abc04d820123ca3d948c081e702da45e42e09039230a14e404e81a322f606f42bd90b2840345fcc258f65039246020a3c58d0b22051a002c1bf000907fe0df81c4810b110c042403588b200d20fbc45b006907d6225803483d7112401a41e7889e00d20f2c4530069078e22a80348103020401a41d38aca00d20e7c4f70069073622380348393115c01a41a18aea0682004c585001107162c380088387162400441bf891a00220ddc4910011065e0cb80088373124c004419d8b4e00220c3c5a5001105e60ce800882b714a400441278a460022049cedd012502de05180b6821f0954c8940c58d26153a01ed571077100ee17183fa805706e40dd818f030e04ec31c803d0c7a019400080c1091a536c0c583ff09e2138c7bb81b3005600ec32787f50fe61f6c3be91c70bca177410983ad104a05040bc810e807b0e3c0dd8065031e18e49fe818702760d1c0ab85950b2e01f409380c50a3a05043038395006a13cc0ad803c83770074004858f024d06e60ab801d01eb165c09340ed896603d2039c305060601ca04fc0ed0b2e038a000c001013d055600081548137000404d41b380020a520cfc001168d066e0008c8483270004c5a418f800223a20c4c001199d06160008d9682eb00045db4157800230e20a6c0011a59051e0008da68283000460d413b8002302209cc00117e9049e0008c44822b0004652411380022f52081c001116503d60008cb281db00046d940e780023442071c0011ba103360008ce680eb00045c44073800231d2038c00119e501b6000893880cb0004632405980022be2026c0011651012e0008b66807b000456a403780022cd2008c3792bf9003e28e8008801b0c24050400180e60004006800f00960cec405881524ba1e540088139002a00dc004803d1a164bb4097949f28d100f6039800f0096000401e8d0719960bb4103403d801a003c00092eb2676084c6a795e3040e166416d85d8806f003c19d8809238e01cc00080590b2236bc6d597af1a5100561c780c12a8e00549bd822f00ca018403892088023003c19d8809238e2044372880b24ba00340398001002e004401b803d00da0334683804d042d01b6007800100fa316c026c63f2bc6633c026403d8efa497400680730002342c0ab8c5e806f01cc0008037042600f468592eb18bd00f6006801700e6003c000806d007a03340714011801a005c007833b10221b94039800100ea00dc10980f500da038c0668d070022085a071c07d2542316a036c00d00e6000467180cd1869005631c85db27fa09c40368014801b1a640068053022a01d631b80e300e9003608a8637001a1a640298075811208e2006c69900a60b2c405925d00e649c431b800d03aa02240938075074501ce073807305f208ac01b83e1010d01ce007807302061a6430a80e7009603b41158115010e0f7cc604103b122093c83998d881db1a6402980e784e618e4007804b0d3218540ea8187067620443a480e717a203b483a80c702e903b6109827304f60b6c179829904ba0984acb83cb0dfe44f2073c699001e000419d88150c2a18e403983890392012c1ac81b312aa06e46409187310a0fd2039c0730c7218dc08a4073801e01cc1c48f2306120afc2428273012602dca4a966b27e20664ad098851e0e508417785ad2d7901ce15f82508093163403e400d809600049fa800d057e040c62f83051a1500f614980111a0d00e617382ed173100469508ce2801f004400781148023)))) (q (q (ReplayFast.packedGroup 6 0x42f402280a5a5ca1bb437c80a4814f060400a40a58e8206bc7e9406b802a03dc0358369300a525c126824f00620abc19a8095014a423c8c690f7227e46cc0e081fd04fa4b72052c001002a0d4c06a816b0a5e421a042c00101ee005412d90f9217a43bc3089805008a43dc12790ed063e0cd4830816b0382548c042409f8006027602e97248137000c135801480eb000435186a528aa03f41028074800700040018057002a1a940a540738a5e3dda001c00f0002000c02b86112092007417c902f2b4a08ac812805f2c8e4e6c1748597262e2a9c18c8ab12d264694289803080bf003c176964680af007403982388007413482480032082079c77a968500ad000e0078057209a027477a800301360074981902500be096c783902e80bf003c000805707de000cc01904b002a413400e809d1dea026c1de904f209200c435f80952076074c6a6835301a9000e00e800f209a180481585e700ae027477a83bd209e0fbc2119645083a017c81284970006095c7c8951d205e1cec17c86f904f61fea04ec3ef003a0e8202bc015209240fc0f18ef5240a0274817904d209240fc0f18ef529f2000c0e69041200a40ac0128057215a409482782551f2218fc018409d801e40fc82481e31dea53e408391ff05f20bf41c783d2813741240f181e7207e4a748204097801e569204ac0951662003c7cf8208812b08e4032806f80021b1c007820900de02543fa899702962aca04ac00f0caa052c9cd40918612022e4ce858f02f101960d5806480eb04a48ee822a80e3003ca1e406da256005412b82551efa50348b14065801e000400a807d00ca0d4c06c806d00ea01c456581d3312a0be455382e922c101c6000807500da0054032835301b20204038800105da020432a87f70e8e1eb4019808b312a2d72045c1d300f207da038c0d91882074c0384075800201b436393a30b8e16647cf98c715a501ce457800080db003c0008065002a0d4c104800f158a036403681d3010201c6b8f8f7a80db000400786c72746171c2898c1880cb003c00a805983d20d5a029c4bb01dd0126007822b02be07c417c8049008f003c115815f03e2011a026c58f030d00c6018803799262d3c56b8037169200747ef403780021b1c04380f315f64f2c18283150ede1f7c00e8b370fa225d403c93a316a100c600e8b3680570e5c823402783ea228200ac0012b020142008c01d2e49003e1aa8000801303c4972400585da299a000c01d08f6000404f8005004e003c0028009000200540a586cd004e00442cb836503660e5401580370f1e00c201bc6390efa4fa40f681df04c626acc774031872a4bc401b4027802200140048001030a055c066817502961b340399728800b0014008c2090002009a002c001000a004400a83952ffa013200ac0710b2e0332002c0310003014c31b81d5000a00ac0a5830500021b3400a82132abe06cc003816712750056060838f0c6e022c1e982090b1e06fc0c596c30a02065c0324005802201c400a8011031201d4174813b00da016465d858f000a1942036c0e7036618fc34f8000802b004400a8001002204ec038818900da02443fa80592dfa163c00240918fb64974b16406d80020044036813a811306fc260407f837e18dc0ff81c30ce61782039c13503d2026a002c63d0009013601b8597009901b610f805880d308dc3bb4065837e07fc05880b301a5016e00e81aa80a3007411c404b824e061c15c81bc8077049c0c394e2806303d40ab40278b2e053200ec01d04560074921803b0062012c013805100ca01b4000851b00b60ffc29f812f00d101b60e7811280d300ec04d80310096009c028806500d200044cb92a90e46004c0f2817080d3073c03e406583e6186406d4051a486007402889de80b7073c02d4051ae46009c01d835f277e0044036804b09e20004018851b025e018c0e78091013a066c1da861322da1a4c2a681c91dce35747ae937d077a45aa025c04b00a200ec018851b003a0044032978d277e051425b84a92bc2480407584e3037a084498480b907be1634080811280cb00ec00e8052809700ec0138069003a01cc032814101125cc4025407380764efc1ff89df025e00c46448001004e490c008854d00e612b40d9406980a200c40f7850880a3490c01d802706ba01448bf405b80fa03b4089405180761864018c027291e00ec01886150076009c92180da807700ec4ef4049a1b600f60e48f2480771a3c013803b248610849df80cb004e1a3c921842100760d5428d851f319a00f41ab8191012a201435980fd0c2e2594092860113b200741da82f92a66035456c916d21ca01fc106403d804e490c36381908077490c3478355004e10849df845f06ae2012013c3e300a20d5401e803b11be22b44ad89d7004e21fc4c2912f126100ee4ef93bf0286018c16f8051277e1a5c4ef851b001a00ea01ec9df00a24efc01e83550d2e146c02485c9001a016c0349581202600ec06880dd01be025c22f87a3077a543a01ec03d0149016e92186970a3601242e4800d00a24efc1aa89df2d7200ea024c3e30456016c4ef8051277e018c1ff83550a3601240a180a70077050c031869707c6146c82882df0e0600ec20881db022d029e16f965e814b63542fb845f02a1012617c812f014a02a40e180b70091016e4ef8051277e018c1ff8355025e) (q (ReplayFast.packedGroup 6 0x37c78480190b8e01c2000c9df002a035c115807f0136036c0688239083a077c0f680dd00ce028c06180250ba600ec0008343260e3e4c4ae80230c6a05642a1824901f2024c01481071de1019e04d841d01ae08ac03380150136107406e80d7047208ac03f80db018a5bb400093071f2605642a18601020a024c01488728127005420e80df03a6039404080cf01263dba072c41d0f9e53d206ec09b0bf20e4c0ac40d7802a036c0a540cf9dee40c412c902c8193151478440b7824606d431b81bf14720222053c2e905da2a9a037c0e900de03f465f80c88127080403c817d32c901b61ca80fc80bb0074063403980722aec174806e8017033c005806d00ba01ea032c003012a04d40324077803a002a03ac07500ee3d5c0f5915a80ef07340f18f5080eb3d3c8a981e722ad01ce06d8014804f01cc013893e80e744a445081e700ed018619681628007000c0284009964a088c55840038012029c001807300c20354018801d102e025405b81d3233101ce00a801d02ba205c0ac80d32bea600c2e34061803a034c06680dd0bce00540ae8433102e056403085f90c02035c2e3807300323dfc79e807b024a0b04049831f03460cbc78e92af00e9018600a80d30866033406e815d02b2180403080731e7a3cb412a8f5500fe0e3c07240d79eda44740308259022a4552053c0a7000502de04a87cf03a601e4abd807f012e4582049c1f903f6515479640759e16078c847407383c63e0487b40218042372a007c00f018d01867b681372239003e03c817d016d002600e80090017034c11c4009801600c402880e90b8e1664c63806f003a002c0188065001e00240288f7b01d20254030859700e62c9cb94808715ed01860188b4b0c7e3dfc07a8f55005703c404b400f82fe000a005c01d000605fc015800f000600240058f3d06c600547be8f5504aa3cb4030945527be4dec91b822b00ea09bc0fc82031eda06a47a482291dc1002e015800f00060054005807f01ae10cc049807a81af044c04d91f900fe0444015801501be04a41cf402b801e000c0048015005606042198f2d1e7a09547aa811d01e201fa015c00f000600540c1807b002a060c9e980d13116046c08f80eb0699004609580ad21b5003e0018015001e060c9e980d7003a622cb928121023e0934085811b1f1d003e0018009003a00ac00a800f0136033416398d70022624406e86b30d6a01fc08b82aa802300540078015065a037c04d8010801f0b1ca12824d01be5c92002c00f0009050600796f88073003c01c413f801e491a09dc00f2b8d04e60078426825f003c0f84001878e0002095c00f059104a600783ce824f003cae6411d801e57ca08bc00f27290456007829a8227003c7834111801e4ce2087c00f2a5904260078898820f003cae24103a1360002080c00f26e103f6007964681eb003cc4240f1b12a0002076c00f24b503ae00797f081d349a400040e7801e522a072d5ef0001038e8d2800081bf0d4c00040dd8d4e000206dc6a50001034e363800081a31a4400040cf8d1e0002066c68d0001032e0078ada8193003c58340c7801e0822060c00f15fd02e60078d2a816f003c69440b5801e2962059c00f14c102c60078c188153003c56240a5801e305a04fc00f183902760078d4e813718440004085801e320203fc00f05f101ee007835680df003c584406d8d560002035c00f16ad017e0078b9680ab003c5564045801e281a021c00f1aa500be0078ccc8057635c7968f551efa017c0008611292e0e3c9de400b802a00740c0843300da43e2004c0010012002a008c479001e491c0319377005d0026000800900060054308802b00860d4c02298d7292e4dac19a83310022436c899914f00aa02b4a2782a304a606a48554011858e00441264055a2c205ac83c40458002003c00a80430d46441417c804501fa0e3c0d783d323f50116000801506a601ec9bb81590a8e501c7844043801e00540c0835680570024001802b0086000400782570c220054352804500aa0bdc03586550fea1ffc3ed879512ea2fcc31c9569019e12aa035d06517e10156000800f002a0d4c06c801d086601acaf990da808b003c17c822b21b5010e015825700125624a6e402b801e00240159369160d00ae00e8001002a1a94015823900de163c0c385c680570194018400981ee011412c801d0012010c0fd805525ca1bac37692990dbe01fc007810f063e0964159801506ae05940188065044600ac95c407f801e089c13d95a480170074005403f82120002004c01d008a000c02c800104b200541a980d500d65c942198001001e00541a9831f04b203dc87b816b036206bc0d195c720c23f24997832f007e0024937837d0dda432c37c89a704f101ae000801506a601ec36384330b8e43dc0b590610236152cbe0815880b3003c00a805900a1015612c80f700860154b334045803a000c04e800100060114031809b01ee0b6c00a806b04b643e485e86a30c22117c1b492a3292e4dac12790f721e243b486180b5063e0cd40e89061022205ac0e0827e80d70004001804500c6026c00a806b0d461844042936b006202d4094809503a204742c7807e810b03dc042406b8006026c07b806b010b42f402180a480d70004035824f0d220422035c36d0001011603d84790002026c04f808501ee000c308806b223a) (ReplayFast.packedGroup 6 0x5b4023400d800e00240068059026a003c03b80032706094c04385971505003e03b8059000e003409a80090c7e003c04396110fb61fd4b7e80030b2e02d2007c00f0c7e1a1c02c8003000e003409a8009043e094c01d92410ede594c022400f80ee03cc31f868700b2000c003800d026a002410f800f04a600ec920876f016a1f7c0eb400f8c7e01640038009043e0c2486083910115003600385a30011001e0048007002a006a003c00d00b601f42f3801518be003caea8395000e2d8a00fc61700ad006e0008c5a800f001c6024015801a015c009801f002a026c5b48feb18c5005600d8079001a007c00980a7008e057c5b4972d0392005200fc01b002601fc115800d014e015c03980010c2e01442c78597003e087436b90dd186e14c405b9022803f015c30b801316ca2d6c7f3859901c5006e00e8013001a2d747f580011885002e0058056802b535c9e88032801b003400a80178136015a00ac0a90162004c03580a50dae027a006c0a5003a02a40638079002601ac08785e50fb61fd43f0874b045601fc17390dd04c2072432a400980ae01cc0028009001a2a9a004c005002e00c2002c057000a016400180130012007c00e803100e6026c00a8223010e00fa00ac0fd157257545a54009803a004c0028099000a165c004400b80e603ca002c01d000a0c7c0054005806200540028aa7002f02a400082330c7e2b4a002c01d002e08e400a80570036001406a813500de007e00086168037007400b8597002a01fc02b807300320ba409c8aa9010e000c01f4019ab9e0c74298822b21b9005e00e8031002a031c56f802d15662b2c4d28aef07120c2400b87ff2d2a0004599401580ae01cc006801500320e1c09e4019803a03ccc0d400d803a2b2c2cb800c802b00740188073307a031c2cb80f30181004e06b80568023165c05c400f95a2316ca9e80a4801b03cc5644007870e034c09e40058196000e06f80148003007400a8001000a009404d8f8b083a05643008007001e0044001800d1e9e07248aa4011a23a072479c4003802a001c012809b1f160014000841d01ba000c7b6864d1ee5000e00a82b3001e001c012809b1f160014000841d02b2179c07b81c904b2000c020816d0106035439f86eb02f6485494c9087239a08fc7b3919b2312006408c8124801f0054003802501363e2c0028001083a056430080dd1ede447c00780e504b2455a007c015004a026c7c58001083a00140ac86010019001e00a802501363e2c0028001083a0564300800f000e00440f2800d1ead004600a8007004a026c000800f1f16001420e81590c024584006c07f23f604fc08989610175001e012809b0002001400980030a660254010400180b2005400e80250136001c06d80f3029e01fc0028f8b01be205c024800d0022000419a802700ca01fc0e7801b005a00a402681028037006c10680fd02060f140c3858f0f1e2b2c59889971565006e86b81f521b9004600a80df00fe04ac0568011007a4372006c015004a026c06f8007003a205c06d80532ba2001400684c100c2021c0e381a1003603ea006c01501be001c1f7801d004a026c9d4801f0be617e4300881701b664d4079814f00fe00147c584af01c263b491882790276040c2a580c90002003409580ad002200f449f4007800a001ca88401b830e08e2003c01500b2009404d8f8b000a056421e85f30c02564c06d80ff017a04142a38022800b007400a80250136001c086808f1f16058420e8075001e4c1c26e8509072648040f4800501e200b2002c01500f6026c015801b000a074c0d680d90fa2094c2c781c4800b00547b7808104b2001488f83311fb5006e00a807b063e035401b81d323223f6c8cb91a3066245dc88f400f8f9e0bb4007400780aa0054012906b013613c47c58007006a08ac00d90dd03c63c9201ac015000e41ac278822b00360054012809b021a480406d90df21aa0f7425a90d9015603ec2bd81a72125006e9b480fc800f001c016822b002a009404d8097025e41ac08684df2bc2180421484971f16179c00d812b02f6163c025401b80f213c40e9893f006a1eac3d887af0fb61f1439287fd0b1e17742f2816f0c9e19742e685cf0c8214dc09981310462006c39d87bb2a3a120488f83dd224d015600a802501b603ca003c10d004a026c00395e1002a18dc2e983d7004a036c06681df010e03cc8d0403f80aa00c406a803f154d018635d818d036d00fe55583b3156500ee04680d8804b0074012402dae72031a014c1cf02810096066803e801b005406f80d5019a0284082832f00c6000400e80d1007d00060068015004a000406b822b00fe026c06d80d10cee00ec02480291de20d3433785fb010e0f940168101010212740368b5480530054000802501b6035c00e822b00fe0cc40e580288077005401280db01ae000400e822b00fe026c06f812703be018419880298052021c01d4061802a000404d80df024e13f40ef810d004a035c115807f01b60344778834d049246b449d81e130d200b4084400d802a037c00680ed29c500ee01880e7005a2acc02a8aa707662aaa006c0d70002007406880250aae005403f822b00c200a406885f3024a00341958ef1020e18dc2c78088804b005406d80d7000208ac05181a501fe014ca6980ef025a12e40ac8601004610f40824023802a))) (q (ReplayFast.packedGroup 4 0x7403b8057001e031c0068007043e004403c809b029601fc11580390a5e4372008c077000e003c02b8011001a4de4000809b010e00ba000c001003d0046000801f003a015c063800d01360042007c00d00020272006c01d047203c4007800d17ba0074009800f025e000c004800d000e086c5508dcb008604d40104013801e0024006800717ba5b0465c400f800e001400a80070026003c31f8687001a0064c5b8b7724820b9463881730722006c18a83010115006e31f953080330054007800d000e000c00d8391072a025c00c813500450066006809700fe001c05680188047001c010821b01222d52010d5cf0639006e31f868702e61b0c17288211046284c92e87e7026a0c5c18e865f2bb50056009800f0c7e0034003805f01fa021400180b3026a05a2009c63f001a001c181823713825b0402f400f803a18fc00380c70012003c181839700d1003e00e8013018e003c00a95d51701005603b80868027007494980c6801f18fc0068007001e004c00e80c70c7e001c10d8b712e7205cc1c883950b22054c5c04013803a031c31f868724822efc6518cef05ca0c240098172801f00740638233175d003600e800d018e003c31f80070012102cb0840138b2202fa007c01d000e003400480c70b96004c5e2971d053a53146538003151a) (q (ReplayFast.packedGroup 2 0x4bc412b8652801f002402e800f009e001a002c013001a01440028007026a5ca4000858f0b2e061c05780e319c9004e0068df500120046003804f0009002e000805b00120014003800d002e004c14b800f026a00445ec800b0929004e00482971bce07a454e401185da086c010400f803a371a002c007000a) (ReplayFast.packedGroup 1 0x1002e002c009800d0012003c0028011013a2a740018007196e5a641818689072e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40008 : (runProg 6 (evenMask 217) (s40008,get4 s40008 0) p40008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h78 h80 h84 h90 h107 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40008 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3833,Z7019,(R u1 Z3 1)⟩,⟨(R u65 Z840 65),(R Z4768 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,(R Z5332 u90 90),Z1723,Z1723⟩,⟨Z2649,Z5966,Z2649,Z2649⟩⟩,⟨⟨Z161,(R Z4170 u84 84),(R (R Z7253 u28 28) u108 108),Z161⟩,⟨Z1082,Z4857,Z1082,Z1082⟩,⟨(R Z1895 u53 53),(R Z5437 u114 114),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u57 Z3019 57),(R Z6478 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4331,(R Z7578 u28 28),(R u71 Z363 71)⟩,⟨Z1235,(R Z5117 u84 84),Z1235,Z1235⟩,⟨Z2067,Z5567,Z2067,Z2067⟩,⟨Z3380,Z6752,Z3380,Z3380⟩⟩,⟨⟨(R u80 Z584 80),Z4523,(R (R (R Z7764 u28 28) u52 52) u108 108),(R u80 Z584 80)⟩,⟨(R Z1498 u125 125),Z5225,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2339,(R Z5692 u127 127),Z2339,Z2339⟩,⟨Z3594,(R (R Z6879 u52 52) u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3882,Z7082,(R u65 Z21 65)⟩,⟨Z880,(R Z4788 u90 90),Z880,Z880⟩,⟨(R Z1761 u114 114),(R Z5353 u90 90),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2752 117),Z6046,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4214,Z7332,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,(R (R Z4893 u114 114) u127 127),Z1121,Z1121⟩,⟨(R u46 Z1935 46),Z5466,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6558 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4379,Z7613,(R u65 Z422 65)⟩,⟨Z1355,(R Z5140 u84 84),Z1355,Z1355⟩,⟨(R u121 Z2119 121),(R Z5597 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3430,Z6793,Z3430,Z3430⟩⟩,⟨⟨Z651,Z4582,(R (R Z7813 u52 52) u108 108),Z651⟩,⟨Z1572,Z5248,Z1572,Z1572⟩,⟨(R Z2426 u43 43),(R Z5731 u127 127),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3644,Z6900,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3999,Z7153,(R u1 Z37 1)⟩,⟨Z943,(R Z4812 u127 127),Z943,Z943⟩,⟨Z1814,(R (R Z5376 u90 90) u114 114),Z1814,Z1814⟩,⟨(R u56 Z2833 56),(R Z6162 u52 52),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4263 u90 90),(R Z7499 u52 52),(R u78 Z293 78)⟩,⟨(R u7 Z1148 7),(R (R Z5073 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1974 u110 110),Z5509,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6654,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z470,Z4424,(R Z7688 u28 28),Z470⟩,⟨Z1385,(R (R Z5171 u84 84) u127 127),Z1385,Z1385⟩,⟨(R (R Z2188 u108 108) u110 110),Z5627,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3505,Z6815,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z722 7),Z4666,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5272,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2489 80),Z5769,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3691,Z6948,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4130 u84 84),Z7210,(R u65 Z69 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4832 u114 114),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1848,(R Z5410 u90 90),Z1848,Z1848⟩,⟨(R u57 Z2947 57),(R Z6386 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4294 u90 90),(R Z7520 u52 52),(R u71 Z327 71)⟩,⟨(R u56 Z1189 56),(R Z5094 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u71 Z2012 71),Z5535,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3328,Z6726,Z3328,Z3328⟩⟩,⟨⟨(R u107 Z538 107),Z4462,(R Z7723 u108 108),(R u107 Z538 107)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5201 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2255,(R Z5657 u114 114),Z2255,Z2255⟩,⟨Z3545,(R Z6843 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u80 Z790 80),(R Z4730 u127 127),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u80 Z1652 80),(R Z5306 u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R Z2584 u52 52) u58 58),Z5830,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3783,(R Z6980 u52 52),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3858,Z7039,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4772,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1734,(R Z5338 u90 90),Z1734,Z1734⟩,⟨Z2660,Z5986,Z2660,Z2660⟩⟩,⟨⟨Z165,(R Z4183 u84 84),Z7273,Z165⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4862 u114 114),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1902,Z5444,Z1902,Z1902⟩,⟨(R u57 Z3031 57),Z6502,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4342,(R Z7586 u52 52),(R u71 Z367 71)⟩,⟨(R u121 Z1274 121),(R Z5122 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2077 u120 120),(R Z5575 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3386,Z6757,Z3386,Z3386⟩⟩,⟨⟨Z599,Z4534,Z7771,Z599⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5233,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5700,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3611,Z6888,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3903 u84 84),(R Z7097 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4793 u90 90) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1765,(R Z5358 u90 90),Z1765,Z1765⟩,⟨(R u117 Z2761 117),(R Z6062 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4227,Z7347,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1126,(R Z5058 u84 84),Z1126,Z1126⟩,⟨Z1951,Z5481,Z1951,Z1951⟩,⟨Z3119,Z6582,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z430 65),Z4391,(R Z7623 u108 108),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R Z5146 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2126 121),(R Z5602 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3443,Z6799,Z3443,Z3443⟩⟩,⟨⟨(R u78 Z683 78),(R Z4587 u127 127),(R Z7825 u52 52),(R u78 Z683 78)⟩,⟨Z1581,Z5253,Z1581,Z1581⟩,⟨Z2431,(R Z5737 u127 127),Z2431,Z2431⟩,⟨Z3651,Z6910,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4020,(R Z7163 u108 108),(R u1 Z41 1)⟩,⟨Z961,Z4816,Z961,Z961⟩,⟨Z1822,(R Z5390 u90 90),Z1822,Z1822⟩,⟨(R u117 Z2864 117),(R Z6194 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4271 u90 90),Z7504,(R u7 Z308 7)⟩,⟨(R u71 Z1163 71),(R (R Z5077 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),Z5514,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3303 126),(R Z6682 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z484 78),Z4431,(R (R Z7693 u28 28) u108 108),(R u78 Z484 78)⟩,⟨Z1391,(R (R Z5177 u84 84) u127 127),Z1391,Z1391⟩,⟨(R u107 Z2232 107),Z5633,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3512,Z6824,Z3512,Z3512⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4671 u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1635 80),(R Z5286 u114 114),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2507,(R Z5777 u114 114),Z2507,Z2507⟩,⟨Z3732,Z6954,Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z88,(R Z4139 u84 84),Z7220,Z88⟩,⟨(R Z1047 u53 53),Z4838,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1856,Z5420,Z1856,Z1856⟩,⟨(R u121 Z2952 121),Z6406,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4308 u90 90),(R (R Z7527 u28 28) u108 108),(R u71 Z331 71)⟩,⟨(R u56 Z1197 56),(R Z5102 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2019 71),(R Z5541 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3341,Z6734,Z3341,Z3341⟩⟩,⟨⟨Z550,(R Z4467 u127 127),(R Z7734 u28 28),Z550⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5207 u90 90) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2259,Z5664,Z2259,Z2259⟩,⟨Z3563,(R Z6852 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R Z4753 u84 84),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R u1 Z1666 1),(R Z5316 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2626,(R Z5841 u114 114),Z2626,Z2626⟩,⟨Z3789,(R Z6988 u108 108),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,(R Z7043 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z4777,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1740,(R Z5342 u90 90),Z1740,Z1740⟩,⟨Z2700,Z6002,Z2700,Z2700⟩⟩,⟨⟨Z189,(R Z4191 u90 90),(R Z7287 u108 108),Z189⟩,⟨Z1105,Z4878,Z1105,Z1105⟩,⟨(R u117 Z1911 117),Z5449,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z3048 121),(R Z6518 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,(R Z4347 u114 114),(R Z7591 u28 28),Z387⟩,⟨(R u121 Z1280 121),(R Z5128 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2081 u120 120),(R Z5586 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3413,Z6766,Z3413,Z3413⟩⟩,⟨⟨(R Z624 u14 14),Z4559,(R Z7799 u108 108),(R Z624 u14 14)⟩,⟨Z1553,Z5237,Z1553,Z1553⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5710,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3616,Z6892,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3979 u84 84),(R Z7124 u108 108),(R u65 Z29 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z4799,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1789 u43 43),(R Z5365 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6098,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z270,Z4247,(R (R Z7358 u28 28) u108 108),Z270⟩,⟨(R u7 Z1132 7),(R Z5062 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1957,(R Z5488 u114 114),Z1957,Z1957⟩,⟨(R u126 Z3200 126),(R Z6614 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z444,(R Z4400 u114 114),Z7635,Z444⟩,⟨Z1372,(R (R Z5151 u84 84) u114 114),Z1372,Z1372⟩,⟨(R u46 Z2149 46),Z5609,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3449,(R Z6804 u52 52),Z3449,Z3449⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z4643,(R (R Z7844 u52 52) u108 108),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1591,Z5260,Z1591,Z1591⟩,⟨(R u107 Z2440 107),Z5745,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3660,(R Z6922 u28 28),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4042,(R Z7167 u108 108),(R u1 Z45 1)⟩,⟨(R Z968 u84 84),Z4821,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1829,(R (R Z5396 u90 90) u127 127),Z1829,Z1829⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z6286 u52 52),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4284 u90 90),(R Z7512 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),Z5522,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3318,(R Z6702 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z514,Z4440,(R Z7703 u52 52),Z514⟩,⟨Z1427,(R (R Z5186 u84 84) u127 127),Z1427,Z1427⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z5641 u114 114),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3521,Z6832,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z745 71),(R Z4688 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u80 Z1640 80),(R Z5292 u114 114),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2521 57),(R Z5788 u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3756,Z6964,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4151 u84 84),Z7233,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1056 117),(R Z4843 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1865 u108 108),(R Z5425 u114 114),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u121 Z2957 121),Z6426,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4314,Z7547,(R u7 Z335 7)⟩,⟨Z1203,(R Z5107 u84 84),Z1203,Z1203⟩,⟨Z2030,Z5546,Z2030,Z2030⟩,⟨Z3355,Z6739,Z3355,Z3355⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4492 u114 114),(R Z7740 u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1474,Z5212,Z1474,Z1474⟩,⟨(R Z2264 u43 43),(R Z5671 u127 127),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3570,(R Z6861 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u80 Z801 80),(R Z4757 u84 84),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u65 Z1692 65),(R (R Z5321 u90 90) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2640,(R Z5852 u127 127),Z2640,Z2640⟩,⟨Z3825,(R Z6996 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,Z7052,(R u1 Z17 1)⟩,⟨Z873,(R Z4784 u90 90),Z873,Z873⟩,⟨Z1753,(R Z5347 u90 90),Z1753,Z1753⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6018,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z194,Z4200,(R Z7322 u28 28),Z194⟩,⟨Z1114,Z4887,Z1114,Z1114⟩,⟨Z1925,Z5457,Z1925,Z1925⟩,⟨Z3071,(R Z6538 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z405 1),Z4364,(R (R Z7595 u28 28) u52 52),(R u1 Z405 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5133 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2100 57),Z5591,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3424,Z6772,Z3424,Z3424⟩⟩,⟨⟨(R u78 Z631 78),(R Z4567 u114 114),(R Z7808 u108 108),(R u78 Z631 78)⟩,⟨Z1566,Z5242,Z1566,Z1566⟩,⟨Z2401,(R Z5716 u127 127),Z2401,Z2401⟩,⟨Z3632,Z6896,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3988 u90 90),(R (R Z7135 u28 28) u52 52),(R u65 Z33 65)⟩,⟨Z938,Z4805,Z938,Z938⟩,⟨(R u107 Z1796 107),(R Z5371 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6130 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4254 u90 90),(R Z7491 u28 28),(R u78 Z288 78)⟩,⟨(R u7 Z1141 7),(R (R Z5067 u84 84) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1966,(R (R Z5498 u114 114) u127 127),Z1966,Z1966⟩,⟨(R u126 Z3206 126),(R Z6638 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z462 u14 14),Z4416,(R Z7643 u28 28),(R Z462 u14 14)⟩,⟨Z1377,(R Z5165 u84 84),Z1377,Z1377⟩,⟨Z2171,Z5615,Z2171,Z2171⟩,⟨Z3498,Z6810,Z3498,Z3498⟩⟩,⟨⟨Z705,(R Z4650 u114 114),Z705,Z705⟩,⟨(R Z1603 u127 127),(R Z5267 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2459,Z5763,Z2459,Z2459⟩,⟨Z3668,(R Z6928 u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4123 u84 84),Z7202,(R u65 Z65 65)⟩,⟨Z976,Z4827,Z976,Z976⟩,⟨(R Z1839 u52 52),(R (R Z5402 u90 90) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2940 57),(R Z6362 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4288 u90 90),Z7516,(R u71 Z322 71)⟩,⟨Z1177,(R Z5088 u84 84),Z1177,Z1177⟩,⟨(R u7 Z1996 7),Z5530,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3323,Z6718,Z3323,Z3323⟩⟩,⟨⟨(R Z519 u43 43),(R Z4447 u114 114),Z7713,(R Z519 u43 43)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5196 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z5652 u127 127),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3528,(R Z6837 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z751 71),Z4702,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u80 Z1646 80),(R Z5298 u114 114),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5822 u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3775,(R Z6972 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4163 u84 84),Z7243,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,Z4849,Z1070,Z1070⟩,⟨(R Z1870 u108 108),Z5432,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6446,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4321,(R Z7559 u52 52),(R u7 Z341 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5113 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2052,(R Z5560 u114 114),Z2052,Z2052⟩,⟨Z3373,Z6745,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z577 80),Z4508,(R (R Z7752 u28 28) u52 52),(R u80 Z577 80)⟩,⟨Z1487,Z5217,Z1487,Z1487⟩,⟨(R u46 Z2304 46),(R Z5686 u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3579,(R Z6867 u52 52),Z3579,Z3579⟩⟩,⟨⟨Z811,(R (R Z4762 u84 84) u114 114),Z811,Z811⟩,⟨(R u65 Z1701 65),(R Z5327 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,(R Z5868 u127 127),Z2645,Z2645⟩,⟨Z3829,(R Z7005 u108 108),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R Z7023 u108 108),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4769,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,(R Z5333 u90 90),Z1724,Z1724⟩,⟨Z2655,Z5974,Z2655,Z2655⟩⟩,⟨⟨Z162,(R Z4171 u84 84),(R (R Z7255 u28 28) u52 52),Z162⟩,⟨Z1088,(R Z4858 u127 127),Z1088,Z1088⟩,⟨(R Z1897 u53 53),Z5438,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z3020 57),(R Z6486 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4332,Z7581,(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),(R Z5119 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2069,Z5570,Z2069,Z2069⟩,⟨Z3382,Z6753,Z3382,Z3382⟩⟩,⟨⟨Z586,Z4524,(R (R Z7765 u28 28) u108 108),Z586⟩,⟨(R Z1499 u125 125),Z5227,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5693 u114 114),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3596,Z6884,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3883,Z7084,(R u65 Z22 65)⟩,⟨Z882,(R Z4789 u90 90),Z882,Z882⟩,⟨(R Z1762 u114 114),(R Z5355 u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u117 Z2755 117),Z6050,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4215,Z7335,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1123,(R Z4897 u127 127),Z1123,Z1123⟩,⟨Z1937,(R Z5467 u114 114),Z1937,Z1937⟩,⟨Z3106,(R (R Z6562 u28 28) u52 52),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z424 65),Z4380,(R Z7614 u108 108),(R u65 Z424 65)⟩,⟨Z1358,(R Z5141 u84 84),Z1358,Z1358⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5598,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3433,Z6794,Z3433,Z3433⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4583,(R Z7814 u108 108),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1574,Z5250,Z1574,Z1574⟩,⟨(R Z2427 u43 43),(R Z5732 u114 114),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3645,Z6903,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4002,(R Z7154 u108 108),(R u1 Z38 1)⟩,⟨Z954,Z4813,Z954,Z954⟩,⟨Z1818,(R Z5377 u90 90),Z1818,Z1818⟩,⟨(R u56 Z2834 56),Z6166,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z296,(R Z4264 u90 90),Z7501,Z296⟩,⟨(R u7 Z1149 7),(R (R Z5074 u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1975 u110 110),Z5510,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6666 u52 52),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z473 78),Z4427,(R Z7689 u28 28),(R u78 Z473 78)⟩,⟨Z1388,(R (R Z5172 u84 84) u114 114),Z1388,Z1388⟩,⟨(R u107 Z2226 107),Z5630,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3506,(R Z6816 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z723 7),Z4667,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5275,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2490 80),Z5772,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3696,(R Z6949 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4131 u84 84),Z7215,(R u65 Z70 65)⟩,⟨Z1023,Z4833,Z1023,Z1023⟩,⟨Z1850,(R (R Z5411 u90 90) u127 127),Z1850,Z1850⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6394 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4295 u90 90),Z7521,(R u71 Z328 71)⟩,⟨(R u56 Z1191 56),(R Z5095 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2013 71),(R Z5536 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3333,(R Z6729 u52 52),Z3333,Z3333⟩⟩,⟨⟨Z540,Z4463,(R Z7725 u52 52),Z540⟩,⟨Z1447,(R (R Z5202 u90 90) u114 114),Z1447,Z1447⟩,⟨Z2256,Z5658,Z2256,Z2256⟩,⟨Z3546,(R (R Z6844 u28 28) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u80 Z794 80),(R Z4731 u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1654,(R Z5313 u90 90),Z1654,Z1654⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5831 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3784,(R Z6982 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3859,Z7040,(R u1 Z9 1)⟩,⟨(R u65 Z851 65),Z4773,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,(R (R Z5339 u90 90) u127 127),Z1735,Z1735⟩,⟨Z2661,(R Z5990 u28 28),Z2661,Z2661⟩⟩,⟨⟨Z166,(R (R Z4186 u84 84) u127 127),(R Z7274 u108 108),Z166⟩,⟨(R (R Z1101 u30 30) u54 54),Z4866,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u117 Z1903 117),Z5446,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z3033 57),Z6506,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4343,(R Z7588 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1276 121),(R Z5125 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2078,(R (R Z5576 u114 114) u127 127),Z2078,Z2078⟩,⟨Z3388,Z6759,Z3388,Z3388⟩⟩,⟨⟨Z615,Z4535,(R Z7772 u108 108),Z615⟩,⟨(R u126 Z1541 126),(R Z5234 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2347 u125 125),(R Z5701 u127 127),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3613,Z6889,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3955,Z7102,(R u65 Z26 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4794 u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1771,(R Z5361 u90 90),Z1771,Z1771⟩,⟨(R u117 Z2764 117),Z6074,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z247,(R Z4231 u114 114),Z7348,Z247⟩,⟨Z1127,(R Z5059 u84 84),Z1127,Z1127⟩,⟨Z1953,(R Z5482 u114 114),Z1953,Z1953⟩,⟨(R Z3120 u108 108),(R Z6594 u52 52),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z431 65),Z4392,(R Z7625 u52 52),(R u65 Z431 65)⟩,⟨Z1368,(R (R Z5147 u84 84) u127 127),Z1368,Z1368⟩,⟨(R u121 Z2128 121),Z5603,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3445,Z6800,Z3445,Z3445⟩⟩,⟨⟨(R u78 Z684 78),Z4624,(R Z7827 u108 108),(R u78 Z684 78)⟩,⟨Z1582,Z5256,Z1582,Z1582⟩,⟨(R u107 Z2432 107),(R Z5738 u114 114),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3653,Z6919,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4026 u114 114),Z7164,(R u1 Z42 1)⟩,⟨(R Z964 u84 84),Z4818,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1823,(R (R Z5391 u90 90) u114 114),Z1823,Z1823⟩,⟨(R (R Z2876 u120 120) u127 127),Z6214,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4272 u90 90),Z7507,(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R Z5078 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),(R Z5515 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3306 126),Z6686,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z490 u90 90),Z4432,(R (R Z7695 u28 28) u52 52),(R Z490 u90 90)⟩,⟨Z1392,(R (R Z5178 u84 84) u114 114),Z1392,Z1392⟩,⟨(R u107 Z2233 107),Z5636,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3515,(R Z6829 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4675 u114 114),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1637,Z5287,Z1637,Z1637⟩,⟨(R u57 Z2509 57),(R (R Z5778 u114 114) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3750,(R Z6955 u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4142 u84 84),Z7222,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u53 53),Z4839,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1857,Z5421,Z1857,Z1857⟩,⟨(R u121 Z2953 121),(R Z6410 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4310 u90 90) u127 127),(R (R Z7529 u28 28) u52 52),(R u71 Z332 71)⟩,⟨Z1199,(R Z5103 u84 84),Z1199,Z1199⟩,⟨(R u71 Z2021 71),Z5543,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3351,Z6735,Z3351,Z3351⟩⟩,⟨⟨Z555,Z4471,(R Z7736 u28 28),Z555⟩,⟨(R (R Z1471 u30 30) u61 61),Z5208,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2260,Z5665,Z2260,Z2260⟩,⟨Z3564,Z6856,Z3564,Z3564⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R Z4754 u84 84),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨(R u1 Z1668 1),(R Z5317 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2632,(R (R Z5842 u114 114) u127 127),Z2632,Z2632⟩,⟨Z3818,(R Z6990 u52 52),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,Z7044,(R u1 Z14 1)⟩,⟨Z864,(R Z4778 u114 114),Z864,Z864⟩,⟨Z1743,(R Z5344 u90 90),Z1743,Z1743⟩,⟨(R (R Z2713 u114 114) u120 120),Z6006,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4192 u90 90),Z7309,(R Z190 u84 84)⟩,⟨Z1106,Z4881,Z1106,Z1106⟩,⟨(R u117 Z1914 117),Z5452,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6526 u52 52),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4350,(R Z7592 u28 28),(R u1 Z389 1)⟩,⟨(R Z1282 u90 90),(R Z5130 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2082 u120 120),Z5587,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3415,Z6767,Z3415,Z3415⟩⟩,⟨⟨Z625,Z4560,Z7800,Z625⟩,⟨Z1554,Z5239,Z1554,Z1554⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5711 u114 114),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3617,Z6893,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3980 u84 84),(R Z7126 u52 52),(R u65 Z30 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4800,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1790 u43 43),(R Z5366 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6114,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R Z271 u14 14),Z4248,(R (R Z7360 u28 28) u52 52),(R Z271 u14 14)⟩,⟨(R u7 Z1135 7),(R Z5063 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1960,Z5492,Z1960,Z1960⟩,⟨(R u126 Z3201 126),(R Z6622 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z455,Z4403,Z7638,Z455⟩,⟨Z1373,(R Z5152 u84 84),Z1373,Z1373⟩,⟨Z2151,Z5610,Z2151,Z2151⟩,⟨Z3489,Z6805,Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z4644,(R Z7845 u108 108),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1600,Z5261,Z1600,Z1600⟩,⟨(R Z2451 u127 127),(R Z5752 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3661,Z6923,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4044,(R (R Z7168 u52 52) u108 108),(R u65 Z62 65)⟩,⟨Z969,Z4824,Z969,Z969⟩,⟨Z1831,(R (R Z5397 u90 90) u114 114),Z1831,Z1831⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6350,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4285 u90 90),Z7513,(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R (R Z5083 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),Z5524,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3319,(R Z6710 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R Z515 u43 43),Z4443,Z7705,(R Z515 u43 43)⟩,⟨Z1430,(R Z5193 u90 90),Z1430,Z1430⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R Z5642 u114 114) u127 127),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3522,Z6833,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4690 u114 114) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u80 Z1642 80),Z5293,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5817 u114 114),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3757,Z6966,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4152 u84 84),Z7237,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1058 117),Z4844,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1866 u108 108),Z5426,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2961 121),Z6430,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4315,(R Z7548 u108 108),(R u7 Z337 7)⟩,⟨Z1210,(R Z5108 u84 84),Z1210,Z1210⟩,⟨(R u56 Z2042 56),Z5549,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3357,Z6741,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z573 80),Z4494,(R (R Z7746 u28 28) u52 52),(R u80 Z573 80)⟩,⟨Z1475,Z5214,Z1475,Z1475⟩,⟨(R Z2266 u43 43),(R Z5681 u114 114),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3572,Z6862,Z3572,Z3572⟩⟩,⟨⟨(R u80 Z803 80),(R Z4758 u84 84),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u65 Z1694 65),(R Z5322 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2642,(R Z5855 u114 114),Z2642,Z2642⟩,⟨Z3826,(R (R Z6997 u28 28) u108 108),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,Z7054,(R u1 Z18 1)⟩,⟨Z875,(R Z4785 u90 90),Z875,Z875⟩,⟨Z1756,(R Z5350 u90 90),Z1756,Z1756⟩,⟨(R u117 Z2746 117),(R Z6022 u52 52),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4203,Z7324,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,(R Z4888 u127 127),Z1115,Z1115⟩,⟨(R u46 Z1926 46),(R Z5458 u114 114),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6542 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4366 u127 127),(R Z7596 u28 28),(R u65 Z415 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5136 u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5592 u114 114),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3425,Z6773,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z632 78),(R Z4568 u114 114),Z7809,(R u78 Z632 78)⟩,⟨Z1568,Z5245,Z1568,Z1568⟩,⟨Z2404,Z5725,Z2404,Z2404⟩,⟨Z3633,(R Z6897 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3990,Z7140,(R u65 Z34 65)⟩,⟨Z940,Z4806,Z940,Z940⟩,⟨(R u107 Z1799 107),(R (R Z5372 u90 90) u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 Z2818 126),Z6142,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4255 u90 90),Z7494,(R u78 Z290 78)⟩,⟨(R u7 Z1143 7),(R Z5068 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1969,Z5501,Z1969,Z1969⟩,⟨(R u126 Z3208 126),Z6642,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z464,(R Z4418 u127 127),(R (R Z7648 u28 28) u108 108),Z464⟩,⟨Z1378,(R (R Z5166 u84 84) u114 114),Z1378,Z1378⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z5616 u127 127),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3500,Z6811,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z716 7),(R Z4651 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1604 u127 127),Z5269,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u46 Z2465 46),Z5766,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3670,Z6929,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4124 u84 84),Z7203,(R u65 Z66 65)⟩,⟨Z982,Z4828,Z982,Z982⟩,⟨(R Z1844 u52 52),(R (R Z5403 u90 90) u114 114),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2941 57),Z6370,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4290 u90 90) u114 114),Z7517,(R u71 Z324 71)⟩,⟨Z1182,(R Z5089 u84 84),Z1182,Z1182⟩,⟨(R u7 Z1997 7),(R Z5531 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3325,Z6719,Z3325,Z3325⟩⟩,⟨⟨(R u107 Z523 107),(R Z4448 u114 114),(R Z7714 u108 108),(R u107 Z523 107)⟩,⟨(R Z1443 u90 90),(R Z5197 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2241 107),Z5653,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3530,Z6838,Z3530,Z3530⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z4703,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R u80 Z1649 80),(R Z5301 u114 114),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5823 u114 114),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3776,Z6973,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4166 u84 84) u114 114),(R Z7244 u108 108),Z141⟩,⟨Z1076,Z4851,Z1076,Z1076⟩,⟨Z1871,Z5433,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6450,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4322,Z7560,(R u7 Z344 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5114 u84 84) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2057,Z5564,Z2057,Z2057⟩,⟨Z3375,Z6748,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z578 80),(R Z4510 u127 127),(R (R Z7757 u28 28) u52 52),(R u80 Z578 80)⟩,⟨(R Z1495 u125 125),(R Z5221 u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2310,(R Z5687 u114 114),Z2310,Z2310⟩,⟨Z3589,(R Z6874 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z814 1),(R Z4763 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z5328 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,Z5954,Z2646,Z2646⟩,⟨Z3830,Z7016,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R Z7027 u108 108),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z4770,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,(R (R Z5334 u90 90) u114 114),Z1726,Z1726⟩,⟨Z2658,Z5978,Z2658,Z2658⟩⟩,⟨⟨Z163,(R Z4172 u84 84),(R Z7261 u108 108),Z163⟩,⟨(R (R Z1098 u30 30) u54 54),Z4860,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1899,Z5441,Z1899,Z1899⟩,⟨(R u57 Z3022 57),(R Z6494 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4339,Z7583,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u57 Z1242 57),(R Z5120 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2071,(R Z5571 u127 127),Z2071,Z2071⟩,⟨Z3384,(R Z6754 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z589 80),Z4528,(R (R Z7766 u28 28) u52 52),(R u80 Z589 80)⟩,⟨(R u126 Z1530 126),Z5228,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5696 u114 114),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3609,Z6885,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3884,Z7090,(R u65 Z23 65)⟩,⟨Z885,(R Z4791 u90 90),Z885,Z885⟩,⟨(R Z1763 u114 114),(R Z5356 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2757 117),Z6054,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4223,(R Z7339 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1124,(R Z4903 u127 127),Z1124,Z1124⟩,⟨(R u46 Z1939 46),Z5471,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z3115,(R Z6566 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z427 65),Z4383,Z7615,(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R (R Z5142 u84 84) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5600,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3439,Z6795,Z3439,Z3439⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4584,(R Z7823 u108 108),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1578,Z5251,Z1578,Z1578⟩,⟨(R u107 Z2428 107),Z5733,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3647,Z6905,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4004,Z7155,(R u1 Z39 1)⟩,⟨Z956,Z4814,Z956,Z956⟩,⟨Z1819,(R Z5380 u90 90),Z1819,Z1819⟩,⟨(R Z2851 u53 53),Z6178,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4266 u90 90),(R Z7502 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1976 u110 110),Z5511,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6670,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z479 78),Z4429,(R Z7690 u28 28),(R u78 Z479 78)⟩,⟨Z1389,(R Z5173 u84 84),Z1389,Z1389⟩,⟨(R u107 Z2228 107),(R Z5631 u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3509,Z6818,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z725 7),Z4668,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5276 u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2500 80),(R Z5773 u127 127),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3708,Z6950,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4135 u84 84),Z7216,(R u65 Z71 65)⟩,⟨Z1044,Z4836,Z1044,Z1044⟩,⟨Z1851,(R (R Z5417 u90 90) u127 127),Z1851,Z1851⟩,⟨(R u121 Z2949 121),Z6398,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4306 u90 90),(R Z7522 u28 28),(R u71 Z329 71)⟩,⟨Z1193,(R (R Z5096 u84 84) u114 114),Z1193,Z1193⟩,⟨(R u71 Z2016 71),Z5537,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3335,Z6731,Z3335,Z3335⟩⟩,⟨⟨Z546,Z4464,(R Z7727 u108 108),Z546⟩,⟨Z1461,(R Z5203 u90 90),Z1461,Z1461⟩,⟨Z2257,Z5661,Z2257,Z2257⟩,⟨Z3547,(R (R Z6846 u28 28) u52 52),Z3547,Z3547⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R Z4751 u84 84),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1659,(R Z5314 u90 90),Z1659,Z1659⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5837 u127 127),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3786,Z6983,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3860,Z7041,(R u1 Z11 1)⟩,⟨(R u65 Z853 65),Z4774,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1736,(R Z5340 u90 90),Z1736,Z1736⟩,⟨Z2663,Z5994,Z2663,Z2663⟩⟩,⟨⟨Z182,(R (R Z4187 u84 84) u127 127),Z7275,Z182⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4867 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u117 Z1905 117),Z5447,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z3046 121),Z6510,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4344,(R Z7589 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1277 121),(R (R Z5126 u84 84) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2079 u120 120),Z5579,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3390,(R Z6760 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R Z620 u14 14),Z4546,(R Z7787 u108 108),(R Z620 u14 14)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5235,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5707 u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3614,Z6890,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3977 u84 84),(R Z7103 u108 108),(R u65 Z27 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4797 u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1787 u43 43),(R (R Z5362 u90 90) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6082,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4232 u114 114),(R Z7349 u108 108),(R Z268 u14 14)⟩,⟨Z1128,(R Z5060 u84 84),Z1128,Z1128⟩,⟨Z1954,Z5486,Z1954,Z1954⟩,⟨(R Z3121 u108 108),Z6602,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z436,Z4396,(R Z7633 u28 28),Z436⟩,⟨Z1369,(R Z5149 u84 84),Z1369,Z1369⟩,⟨Z2136,Z5606,Z2136,Z2136⟩,⟨Z3446,Z6801,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z686 78),(R Z4627 u114 114),(R (R Z7828 u52 52) u108 108),(R u78 Z686 78)⟩,⟨Z1584,(R Z5257 u127 127),Z1584,Z1584⟩,⟨(R u107 Z2434 107),(R Z5741 u114 114),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3654,Z6920,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4030,(R Z7165 u52 52),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),Z4819,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1825,(R Z5392 u90 90),Z1825,Z1825⟩,⟨(R u56 Z2888 56),(R Z6226 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4275 u90 90),(R Z7508 u108 108),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),Z5516,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6694 u52 52) u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z493,Z4437,(R Z7696 u28 28),Z493⟩,⟨Z1393,(R (R Z5181 u84 84) u114 114),Z1393,Z1393⟩,⟨(R u107 Z2234 107),(R Z5637 u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3517,Z6830,Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4686 u114 114),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u80 Z1638 80),Z5290,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u57 Z2515 57),Z5781,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3752,(R Z6957 u52 52),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4144 u84 84),(R Z7223 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1053 117),Z4841,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1860,Z5423,Z1860,Z1860⟩,⟨(R u121 Z2955 121),Z6418,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4311 u90 90) u127 127),Z7534,(R u71 Z333 71)⟩,⟨(R u56 Z1200 56),(R Z5104 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u71 Z2022 71),Z5544,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3352,Z6737,Z3352,Z3352⟩⟩,⟨⟨Z561,Z4475,(R (R Z7737 u28 28) u108 108),Z561⟩,⟨(R (R Z1472 u30 30) u61 61),Z5210,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2261,(R Z5666 u114 114),Z2261,Z2261⟩,⟨Z3566,Z6858,Z3566,Z3566⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z4755 u84 84),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R u1 Z1672 1),(R Z5319 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2634 u52 52),Z5845,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3823,(R Z6992 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3864,Z7045,(R u1 Z15 1)⟩,⟨Z866,Z4782,Z866,Z866⟩,⟨Z1749,(R Z5345 u90 90),Z1749,Z1749⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6010,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R Z191 u84 84),Z4195,Z7314,(R Z191 u84 84)⟩,⟨Z1108,(R Z4882 u127 127),Z1108,Z1108⟩,⟨Z1919,(R Z5453 u127 127),Z1919,Z1919⟩,⟨(R u121 Z3059 121),Z6530,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4351,(R (R Z7593 u28 28) u108 108),(R u1 Z392 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5131 u84 84),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2083,Z5588,Z2083,Z2083⟩,⟨Z3420,Z6768,Z3420,Z3420⟩⟩,⟨⟨(R u78 Z628 78),Z4562,(R Z7801 u52 52),(R u78 Z628 78)⟩,⟨Z1557,Z5240,Z1557,Z1557⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5712,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3619,Z6894,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3982,(R Z7130 u28 28),(R u65 Z31 65)⟩,⟨Z917,Z4801,Z917,Z917⟩,⟨(R Z1791 u43 43),(R (R Z5367 u90 90) u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6118,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4251 u127 127),(R Z7366 u108 108),(R Z272 u14 14)⟩,⟨(R u7 Z1137 7),(R Z5065 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1962,(R Z5493 u127 127),Z1962,Z1962⟩,⟨(R u126 Z3203 126),Z6626,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z456,Z4414,(R Z7639 u108 108),Z456⟩,⟨Z1375,(R Z5155 u84 84),Z1375,Z1375⟩,⟨(R u46 Z2154 46),(R Z5611 u114 114),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3491,Z6807,Z3491,Z3491⟩⟩,⟨⟨(R u78 Z695 78),(R Z4647 u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1601 u127 127),(R Z5262 u114 114),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2454,Z5761,Z2454,Z2454⟩,⟨Z3663,Z6925,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4046 u127 127),Z7176,(R u65 Z63 65)⟩,⟨Z971,(R Z4825 u127 127),Z971,Z971⟩,⟨Z1833,(R Z5398 u90 90),Z1833,Z1833⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6354,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4286 u90 90),Z7514,(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),Z5525,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3321,Z6713,Z3321,Z3321⟩⟩,⟨⟨(R Z517 u43 43),Z4444,Z7707,(R Z517 u43 43)⟩,⟨Z1439,(R Z5194 u90 90),Z1439,Z1439⟩,⟨(R (R u107 Z2238 107) u108 108),Z5645,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3524,Z6834,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4691 u114 114) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1643,Z5296,Z1643,Z1643⟩,⟨(R u121 Z2547 121),Z5818,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3762,(R Z6969 u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4159 u84 84),(R Z7238 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1064 117),Z4847,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1867,Z5429,Z1867,Z1867⟩,⟨(R u121 Z2962 121),(R Z6434 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4318,Z7551,(R u7 Z338 7)⟩,⟨Z1222,(R (R Z5109 u84 84) u114 114),Z1222,Z1222⟩,⟨(R u56 Z2044 56),(R Z5550 u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3359,Z6743,Z3359,Z3359⟩⟩,⟨⟨Z574,Z4495,(R Z7749 u28 28),Z574⟩,⟨Z1484,Z5215,Z1484,Z1484⟩,⟨Z2295,Z5682,Z2295,Z2295⟩,⟨Z3574,Z6864,Z3574,Z3574⟩⟩,⟨⟨(R u80 Z804 80),(R Z4760 u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1695 65),(R Z5325 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2643,(R (R Z5856 u114 114) u127 127),Z2643,Z2643⟩,⟨Z3827,(R (R Z6999 u28 28) u52 52),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,Z7055,(R u65 Z19 65)⟩,⟨Z877,(R Z4786 u90 90),Z877,Z877⟩,⟨(R Z1759 u114 114),(R (R Z5351 u90 90) u127 127),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u117 Z2748 117),Z6026,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4204,Z7326,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R Z4889 u114 114),Z1118,Z1118⟩,⟨Z1928,(R Z5463 u127 127),Z1928,Z1928⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6550 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4367 u127 127),Z7607,(R u65 Z418 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5137 u84 84) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2115 121),Z5593,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3427,Z6774,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z635 78),Z4570,(R Z7810 u52 52),(R u78 Z635 78)⟩,⟨Z1569,(R Z5246 u127 127),Z1569,Z1569⟩,⟨Z2417,(R Z5726 u114 114),Z2417,Z2417⟩,⟨Z3641,Z6898,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z35,Z3995,(R Z7141 u108 108),Z35⟩,⟨Z941,(R Z4807 u114 114),Z941,Z941⟩,⟨(R u107 Z1805 107),(R Z5374 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2825,Z6150,Z2825,Z2825⟩⟩,⟨⟨(R u78 Z291 78),(R Z4259 u90 90),Z7496,(R u78 Z291 78)⟩,⟨(R u7 Z1145 7),(R Z5071 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1971 u110 110),(R Z5502 u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z6646 u52 52),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4419 u127 127),(R (R Z7650 u28 28) u52 52),(R Z466 u14 14)⟩,⟨Z1379,(R Z5167 u84 84),Z1379,Z1379⟩,⟨(R (R Z2185 u108 108) u110 110),Z5625,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3501,Z6813,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z719 7),(R Z4652 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1605 u127 127),Z5270,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z5767 u127 127),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3689,Z6931,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4127 u84 84) u90 90),Z7204,(R u65 Z67 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4830,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1845,(R (R Z5406 u90 90) u114 114),Z1845,Z1845⟩,⟨(R u57 Z2945 57),Z6374,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4291 u90 90) u114 114),(R Z7518 u108 108),(R u71 Z325 71)⟩,⟨Z1183,(R Z5090 u84 84),Z1183,Z1183⟩,⟨(R u71 Z2007 71),Z5532,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3326,Z6720,Z3326,Z3326⟩⟩,⟨⟨(R u107 Z529 107),Z4450,Z7715,(R u107 Z529 107)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5198 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2253,Z5655,Z2253,Z2253⟩,⟨Z3531,(R Z6839 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z4704,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨Z1650,(R (R Z5302 u114 114) u127 127),Z1650,Z1650⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5826 u114 114),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3778,Z6976,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4167 u84 84) u114 114),(R Z7246 u52 52),Z158⟩,⟨Z1077,Z4852,Z1077,Z1077⟩,⟨Z1893,Z5435,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6462,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4323,(R (R Z7562 u52 52) u108 108),(R u71 Z361 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5115 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2058,(R Z5565 u127 127),Z2058,Z2058⟩,⟨Z3376,Z6750,Z3376,Z3376⟩⟩,⟨⟨Z580,(R Z4512 u127 127),(R (R Z7759 u28 28) u108 108),Z580⟩,⟨(R Z1496 u125 125),Z5223,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2332,Z5688,Z2332,Z2332⟩,⟨Z3591,(R Z6876 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z817 1),(R Z4766 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,(R Z5329 u90 90),Z1706,Z1706⟩,⟨Z2647,Z5958,Z2647,Z2647⟩,⟨Z3831,Z7017,Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,Z7037,(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z4771,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,(R Z5335 u90 90),Z1729,Z1729⟩,⟨Z2659,Z5982,Z2659,Z2659⟩⟩,⟨⟨Z164,(R Z4182 u84 84),Z7267,Z164⟩,⟨(R Z1099 u54 54),Z4861,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u117 Z1900 117),Z5443,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z3029 57),Z6498,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4340,(R Z7584 u108 108),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R (R Z5121 u84 84) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2074,(R Z5572 u114 114),Z2074,Z2074⟩,⟨Z3385,Z6755,Z3385,Z3385⟩⟩,⟨⟨(R Z596 u108 108),(R Z4531 u114 114),(R (R Z7768 u28 28) u52 52),(R Z596 u108 108)⟩,⟨(R u126 Z1535 126),(R Z5229 u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5697 u114 114) u127 127),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3610,Z6887,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3886,Z7096,(R u65 Z24 65)⟩,⟨Z887,(R Z4792 u90 90),Z887,Z887⟩,⟨(R Z1764 u114 114),(R (R Z5357 u90 90) u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u117 Z2758 117),Z6058,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4224,Z7345,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1125,(R (R Z5057 u84 84) u90 90),Z1125,Z1125⟩,⟨(R u46 Z1942 46),(R Z5472 u127 127),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R Z3118 u108 108),Z6574,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z428 65),Z4384,(R Z7619 u108 108),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),(R Z5143 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5601,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3441,(R Z6796 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R Z4586 u127 127),Z7824,(R u80 (R u78 Z681 78) 80)⟩,⟨Z1580,(R Z5252 u114 114),Z1580,Z1580⟩,⟨Z2429,Z5736,Z2429,Z2429⟩,⟨Z3649,Z6906,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4010,Z7158,(R u1 Z40 1)⟩,⟨Z958,Z4815,Z958,Z958⟩,⟨Z1820,(R (R Z5381 u90 90) u127 127),Z1820,Z1820⟩,⟨(R u117 Z2863 117),Z6190,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4268 u90 90),Z7503,(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R (R Z5076 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,Z5513,Z1977,Z1977⟩,⟨(R u126 Z3302 126),(R Z6674 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z481,Z4430,(R Z7692 u28 28),Z481⟩,⟨Z1390,(R Z5176 u84 84),Z1390,Z1390⟩,⟨(R u107 Z2230 107),(R Z5632 u114 114),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3510,Z6822,Z3510,Z3510⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4670 u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1633,Z5285,Z1633,Z1633⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5774 u114 114),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3729,Z6953,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z87,(R Z4138 u84 84),(R Z7217 u28 28),Z87⟩,⟨(R Z1046 u53 53),(R Z4837 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1854,Z5419,Z1854,Z1854⟩,⟨(R u121 Z2951 121),Z6402,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4307 u90 90),(R Z7525 u28 28),(R u71 Z330 71)⟩,⟨(R u56 Z1195 56),(R (R Z5101 u84 84) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u71 Z2018 71),Z5540,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3339,Z6732,Z3339,Z3339⟩⟩,⟨⟨Z548,(R Z4466 u127 127),(R Z7733 u28 28),Z548⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5206 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2258,(R Z5662 u127 127),Z2258,Z2258⟩,⟨Z3550,Z6849,Z3550,Z3550⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R (R Z4752 u84 84) u90 90),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R u1 Z1663 1),(R Z5315 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z5838 u114 114),Z2613,Z2613⟩,⟨Z3787,Z6985,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,Z7042,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z4776,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1739,(R Z5341 u90 90),Z1739,Z1739⟩,⟨Z2665,Z5998,Z2665,Z2665⟩⟩,⟨⟨(R Z188 u84 84),(R Z4189 u90 90),(R Z7283 u108 108),(R Z188 u84 84)⟩,⟨Z1103,(R Z4877 u114 114),Z1103,Z1103⟩,⟨(R u117 Z1909 117),(R Z5448 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6514,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4346 u114 114),(R Z7590 u28 28),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R Z5127 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2080 u120 120),(R Z5580 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3412,Z6765,Z3412,Z3412⟩⟩,⟨⟨(R Z621 u14 14),Z4547,Z7798,(R Z621 u14 14)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5236,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5709,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3615,(R Z6891 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3978 u84 84),Z7123,(R u65 Z28 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4798 u90 90) u127 127),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1788,(R Z5363 u90 90),Z1788,Z1788⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6094 u52 52),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R Z269 u14 14),Z4235,(R Z7356 u28 28),(R Z269 u14 14)⟩,⟨Z1129,(R Z5061 u84 84),Z1129,Z1129⟩,⟨Z1956,(R Z5487 u127 127),Z1956,Z1956⟩,⟨(R Z3123 u108 108),Z6610,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z440,(R Z4399 u114 114),Z7634,Z440⟩,⟨Z1370,(R Z5150 u84 84),Z1370,Z1370⟩,⟨(R u46 Z2147 46),(R Z5607 u127 127),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3447,(R Z6802 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4631,(R Z7843 u108 108),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1590,Z5258,Z1590,Z1590⟩,⟨(R u107 Z2438 107),(R (R Z5742 u114 114) u127 127),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3658,Z6921,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4031,Z7166,(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R Z4820 u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1827,(R Z5395 u90 90),Z1827,Z1827⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z6254 u28 28),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4283 u90 90),(R Z7510 u52 52),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),Z5519,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3317,(R Z6698 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z499,Z4439,Z7700,Z499⟩,⟨Z1426,(R (R (R Z5182 u84 84) u114 114) u127 127),Z1426,Z1426⟩,⟨(R u107 Z2235 107),(R Z5638 u114 114),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3519,Z6831,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z742 71),(R Z4687 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1639,(R Z5291 u127 127),Z1639,Z1639⟩,⟨(R u57 Z2516 57),(R Z5782 u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3754,(R Z6961 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4147 u84 84),Z7227,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,Z4842,Z1054,Z1054⟩,⟨Z1863,Z5424,Z1863,Z1863⟩,⟨(R u121 Z2956 121),Z6422,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,(R (R Z4312 u90 90) u127 127),Z7541,Z334⟩,⟨(R u56 Z1202 56),(R Z5105 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u71 Z2023 71),(R Z5545 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3353,(R Z6738 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4490 u114 114),(R (R Z7739 u28 28) u52 52),(R (R Z571 u16 16) u28 28)⟩,⟨(R Z1473 u61 61),Z5211,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2262,Z5670,Z2262,Z2262⟩,⟨Z3568,(R Z6859 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R Z4756 u84 84),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R u65 Z1689 65),(R Z5320 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u52 52),(R Z5846 u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3824,(R Z6995 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R Z7051 u52 52),(R u1 Z16 1)⟩,⟨Z869,(R Z4783 u127 127),Z869,Z869⟩,⟨Z1751,(R (R Z5346 u90 90) u114 114),Z1751,Z1751⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6014 u108 108),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R Z192 u84 84),Z4199,Z7321,(R Z192 u84 84)⟩,⟨Z1113,(R Z4883 u114 114),Z1113,Z1113⟩,⟨Z1924,Z5454,Z1924,Z1924⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6534 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4362,(R Z7594 u28 28),(R u1 Z398 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5132 u84 84) u114 114),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2091 57),Z5590,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3422,Z6771,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z629 78),Z4564,(R Z7804 u108 108),(R u78 Z629 78)⟩,⟨Z1560,(R Z5241 u114 114),Z1560,Z1560⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5715,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3620,Z6895,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3983,(R (R Z7133 u28 28) u108 108),(R u65 Z32 65)⟩,⟨Z926,Z4803,Z926,Z926⟩,⟨Z1794,(R Z5368 u90 90),Z1794,Z1794⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6126,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4252 u127 127),Z7490,(R u78 Z287 78)⟩,⟨(R u7 Z1139 7),(R Z5066 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1963,(R Z5494 u114 114),Z1963,Z1963⟩,⟨(R u126 Z3204 126),Z6634,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z461 u14 14),Z4415,(R Z7641 u52 52),(R Z461 u14 14)⟩,⟨Z1376,(R (R Z5156 u84 84) u127 127),Z1376,Z1376⟩,⟨(R Z2160 u58 58),Z5612,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3495,(R Z6808 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4648 u127 127),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1602 u127 127),Z5266,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u46 Z2456 46),(R Z5762 u114 114),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3665,Z6926,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4122 u84 84),Z7177,(R u65 Z64 65)⟩,⟨Z973,Z4826,Z973,Z973⟩,⟨Z1836,(R Z5401 u90 90),Z1836,Z1836⟩,⟨(R u57 Z2939 57),Z6358,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4287 u90 90),Z7515,(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),(R Z5526 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3322,Z6717,Z3322,Z3322⟩⟩,⟨⟨(R Z518 u43 43),(R Z4446 u114 114),(R Z7708 u108 108),(R Z518 u43 43)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5195 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z5646 u127 127),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3527,(R Z6835 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4692 u114 114) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u80 Z1644 80),(R Z5297 u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2548 121),Z5821,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3763,Z6971,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4162 u84 84),Z7240,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1067 117),(R Z4848 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1868 u108 108),Z5431,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z2963 121),(R Z6442 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4319,(R Z7557 u108 108),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),(R Z5110 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 Z2047 56),Z5559,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3372,(R Z6744 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z575,Z4506,(R (R Z7750 u28 28) u108 108),Z575⟩,⟨Z1485,(R Z5216 u114 114),Z1485,Z1485⟩,⟨(R u46 Z2299 46),Z5685,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3575,(R Z6865 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u80 Z809 80),(R Z4761 u84 84),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u65 Z1698 65),(R (R Z5326 u90 90) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2644,(R (R Z5862 u114 114) u127 127),Z2644,Z2644⟩,⟨Z3828,Z7003,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,Z7056,(R u65 Z20 65)⟩,⟨Z879,(R Z4787 u90 90),Z879,Z879⟩,⟨Z1760,(R Z5352 u90 90),Z1760,Z1760⟩,⟨(R u117 Z2751 117),Z6030,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4211,(R Z7328 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,(R Z4892 u114 114),Z1119,Z1119⟩,⟨Z1931,Z5465,Z1931,Z1931⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6554 u28 28) u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4371,(R Z7608 u108 108),(R u65 Z421 65)⟩,⟨Z1341,(R Z5138 u84 84),Z1341,Z1341⟩,⟨(R u121 Z2117 121),Z5596,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3428,(R Z6775 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z641,Z4571,(R Z7812 u108 108),Z641⟩,⟨Z1571,Z5247,Z1571,Z1571⟩,⟨(R Z2423 u43 43),Z5730,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3642,(R Z6899 u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3998,Z7147,(R u1 Z36 1)⟩,⟨Z942,Z4811,Z942,Z942⟩,⟨(R u107 Z1808 107),(R Z5375 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 Z2830 56),(R Z6154 u108 108),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z292,(R Z4260 u90 90),(R Z7497 u108 108),Z292⟩,⟨(R u7 Z1146 7),(R (R Z5072 u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1972 u110 110),(R Z5508 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3231,Z6650,Z3231,Z3231⟩⟩,⟨⟨(R u78 Z467 78),Z4422,(R Z7678 u108 108),(R u78 Z467 78)⟩,⟨Z1384,(R Z5170 u84 84),Z1384,Z1384⟩,⟨(R Z2187 u110 110),(R Z5626 u114 114),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3503,(R Z6814 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z720 7),Z4655,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,(R Z5271 u114 114),Z1606,Z1606⟩,⟨Z2488,(R Z5768 u114 114),Z2488,Z2488⟩,⟨Z3690,Z6947,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4128 u84 84) u90 90),Z7208,(R u65 Z68 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z4831,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1847,(R (R (R Z5407 u90 90) u114 114) u127 127),Z1847,Z1847⟩,⟨(R u57 Z2946 57),Z6382,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4292 u90 90) u114 114),Z7519,(R u71 Z326 71)⟩,⟨Z1187,(R Z5092 u84 84),Z1187,Z1187⟩,⟨(R u71 Z2010 71),Z5534,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3327,Z6724,Z3327,Z3327⟩⟩,⟨⟨(R u107 Z535 107),Z4451,Z7717,(R u107 Z535 107)⟩,⟨(R Z1445 u84 84),(R Z5200 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2254,Z5656,Z2254,Z2254⟩,⟨Z3534,(R Z6841 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R Z4707 u127 127),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u80 Z1651 80),Z5305,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5827 u114 114) u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3780,(R Z6978 u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4168 u84 84) u114 114),(R Z7248 u28 28),Z160⟩,⟨Z1079,(R Z4853 u114 114),Z1079,Z1079⟩,⟨(R Z1894 u53 53),Z5436,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z3018,Z6466,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4330,(R Z7568 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5116 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2061,(R Z5566 u114 114),Z2061,Z2061⟩,⟨Z3378,Z6751,Z3378,Z3378⟩⟩,⟨⟨(R u80 Z583 80),Z4515,(R (R Z7761 u28 28) u52 52),(R u80 Z583 80)⟩,⟨(R Z1497 u125 125),Z5224,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2336,Z5691,Z2336,Z2336⟩,⟨Z3593,Z6877,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4767 u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R Z5330 u90 90),Z1712,Z1712⟩,⟨Z2648,Z5962,Z2648,Z2648⟩,⟨Z3832,(R Z7018 u108 108),Z3832,Z3832⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40008 ok40008)
