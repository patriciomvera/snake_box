import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s31715 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954863182198259736) (lf 57349) (lf 57349)) (node (lf 11216124826914795126824) (lf 918834391084875820) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1630359) (lf 9150639012831959007304) (lf 1630359) (lf 1630359)) (node (lf 3252619) (lf 1044931881982099498) (lf 3252619) (lf 3252619))) (node (node (lf 647215) (lf 1053968763756265496) (lf 647215) (lf 647215)) (node (lf 102816283967642) (lf 8855464070661142249516) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101305041) (lf 8634103170363527299168) (lf 15101305041) (lf 15101305041)) (lf 3178801)) (node (node (lf 85232590957989897410068490) (lf 1116998271174115392) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907571875973) (lf 7379562422871689527354) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835899593) (lf 828755799051681800) (lf 136904835899593) (lf 136904835899593)) (lf 3506533)) (node (node (lf 1368103) (lf 1053942375476805672) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 1080976073640771648) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488510795824) (lf 8191048005539336503318) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 900819985864507399))) (node (node (node (lf 1597587) (lf 1053944574500093976) (lf 1597587) (lf 1597587)) (node (lf 12282388643) (lf 8633913990591875072044) (lf 12282388643) (lf 12282388643)) (node (lf 51133398278219) (lf 1035951073288568928) (lf 51133398278219) (lf 51133398278219)) (node (lf 3178765) (lf 1044943977012838448) (lf 3178765) (lf 3178765))) (node (node (lf 1812127763) (lf 128653330300968) (lf 1812127763) (lf 1812127763)) (node (lf 12819325111) (lf 7379562420672666271798) (lf 12819325111) (lf 12819325111)) (node (lf 15772475619) (lf 666609718919331852) (lf 15772475619) (lf 15772475619)) (lf 3440961)) (node (node (lf 720662262378037388) (lf 131955086819440) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736546106338197510) (lf 8855337977568157040698) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411962059) (lf 1044949471886704648) (lf 131407411962059) (lf 131407411962059)) (lf 3375473)) (node (node (lf 1400875) (lf 954868679756480552) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 8486511185782886891584) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 127555698081814) (lf 974931) (lf 974931)) (lf 136353133035531))) (node (node (node (lf 1220741) (lf 1035937872303685656) (lf 1220741) (lf 1220741)) (node (lf 11437512780695877238806) (lf 8265042159511796252716) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321755) (lf 8486484175180238897236) (lf 6510321755) (lf 6510321755)) (node (lf 3227927) (lf 1044946177378304068) (lf 3227927) (lf 3227927))) (node (node (lf 10182981044251920580612) (lf 837769596718497846) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1597507) (lf 8855337975369133785142) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 828743704423596040) (lf 15906709733) (lf 15906709733)) (lf 3195211)) (node (node (lf 35736342749209) (lf 1035951070067343456) (lf 35736342749209) (lf 35736342749209)) (node (lf 128107132035271) (lf 8265123232001670463546) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175177963) (lf 1044916486805815308) (lf 16175177963) (lf 16175177963)) (lf 3449251)) (node (node (lf 1053944578930204834) (lf 123158993305640) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 132506252353741) (lf 1008918480139583560) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147495) (lf 828753601639006240) (lf 8121147495) (lf 8121147495)) (lf 13691486232))) (node (node (node (lf 221195) (lf 1053958868151468056) (lf 221195) (lf 221195)) (node (lf 16711688377) (lf 8412670155297269645356) (lf 16711688377) (lf 16711688377)) (node (lf 12913153249393756454942) (lf 9150639019429028773972) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260711)) (node (node (lf 10256632915856673923078) (lf 981886983817871418) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1613893) (lf 9150539923744552026166) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 1044919785072312328) (lf 131407143526567) (lf 131407143526567)) (lf 3440987)) (node (node (lf 1400995) (lf 900814488306286632) (lf 1400995) (lf 1400995)) (node (lf 12175328513094792527882) (lf 9150666026733141884986) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856897071) (lf 6493929535256949604372) (lf 62129856897071) (lf 62129856897071)) (lf 100059182202887)) (node (node (lf 3288719399) (lf 1026943867054456872) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 8634058121173113978952) (lf 14698569875) (lf 14698569875)) (node (lf 893021) (lf 855785095410728998) (lf 893021) (lf 893021)) (lf 128649974317080)))) (node (node (node (node (lf 548869) (lf 1035927976698888216) (lf 548869) (lf 548869)) (node (lf 16174686381) (lf 8486322023603420708908) (lf 16174686381) (lf 16174686381)) (node (lf 122059885166742) (lf 1026937276964044884) (lf 122059885166742) (lf 122059885166742)) (node (lf 3350935) (lf 1044943976610185258) (lf 3350935) (lf 3350935))) (node (node (lf 1450125) (lf 1117024657037197336) (lf 1450125) (lf 1450125)) (node (lf 1423172670715281452) (lf 9150638997438796218412) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 7181475939) (lf 9150621011627589025888) (lf 7181475939) (lf 7181475939)) (lf 3424567)) (node (node (lf 120409073868947) (lf 1008916278163537992) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377182341) (lf 8265006138411358617658) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117020816129425608) (lf 7305703361494888349704) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424615)) (node (node (lf 88859811084653856798556166) (lf 900822184887795752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886822541) (lf 8412670166292385923136) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192074449) (lf 828750302432985110) (lf 132507192074449) (lf 132507192074449)) (lf 112163608395783))) (node (node (node (lf 872488965) (lf 112163071459352) (lf 872488965) (lf 872488965)) (node (lf 1515699) (lf 918839888643096620) (lf 1515699) (lf 1515699)) (node (lf 104576584816600607743361050) (lf 1035953272311824484) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162383) (lf 891820490707484740) (lf 3162383) (lf 3162383))) (node (node (lf 12013707411) (lf 837764099160358956) (lf 12013707411) (lf 12013707411)) (node (lf 1441187619047702576) (lf 8265006136212335362102) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15772442787) (lf 127554489901094) (lf 15772442787) (lf 15772442787)) (lf 3547567)) (node (node (lf 990879889489035404) (lf 1026937273742819412) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15503777987) (lf 1008918479200059450) (lf 15503777987) (lf 15503777987)) (node (lf 1071986469458690250) (lf 5682263784414951669772) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3482023)) (node (node (lf 58826892337187) (lf 1035933474257109032) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449862223) (lf 8486529200181396406336) (lf 7449862223) (lf 7449862223)) (node (lf 1007667) (lf 1044943975268007958) (lf 1007667) (lf 1007667)) (lf 1026943867054456843))) (node (node (node (lf 188423) (lf 116561923440664) (lf 188423) (lf 188423)) (node (lf 105015777091735) (lf 8855337969871575646252) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853205) (lf 8412724220483030745172) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 1071984267817238596) (lf 3490073) (lf 3490073))) (node (node (lf 117108525670547) (lf 954863187030343734) (lf 117108525670547) (lf 117108525670547)) (node (lf 5570617411) (lf 1008918478931623990) (lf 5570617411) (lf 5570617411)) (node (lf 1892455) (lf 8781316786604770230280) (lf 1892455) (lf 1892455)) (lf 3211601)) (node (node (lf 1297071879269629976) (lf 1035953269090599012) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 14027399365) (lf 9150566947541339553850) (lf 14027399365) (lf 14027399365)) (node (lf 16175177957) (lf 828753600296828940) (lf 16175177957) (lf 16175177957)) (lf 3187075)) (node (node (lf 26941055131661) (lf 131955086458920) (lf 26941055131661) (lf 26941055131661)) (node (lf 16175079633) (lf 1080976074177642568) (lf 16175079633) (lf 16175079633)) (node (lf 206716307161204) (lf 882806692772347936) (lf 206716307161204) (lf 206716307161204)) (lf 126454307012632))) (node (node (node (lf 1206988890263601156) (lf 1026940568519524376) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 34638576050203) (lf 9150539918246993887276) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321435) (lf 8634085152666482901082) (lf 15101321435) (lf 15101321435)) (lf 3408169)) (node (node (lf 18143619768341) (lf 1053944577855930426) (lf 18143619768341) (lf 18143619768341)) (node (lf 11953940559313576148996) (lf 8412724203990356328502) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1071984270166999206) (lf 7305631303900850290696) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3277151)) (node (node (lf 12013854883) (lf 1008900880973791272) (lf 12013854883) (lf 12013854883)) (node (lf 129207314784459) (lf 8265042170506912530496) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503521126143398363182) (lf 6493974571253223391252) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 125354795368459)) (node (node (lf 4228243499) (lf 1035953265466703912) (lf 4228243499) (lf 4228243499)) (node (lf 12544308438262509879364) (lf 8486511190180933402696) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1941725) (lf 936849888703545382) (lf 1941725) (lf 1941725)) (lf 837764092583575576)))) (node (node (node (node (lf 286739) (lf 864793387331960856) (lf 286739) (lf 286739)) (node (lf 3959873587) (lf 7084387488397454164012) (lf 3959873587) (lf 3959873587)) (node (lf 1843401) (lf 1117009269511618644) (lf 1843401) (lf 1843401)) (node (lf 3547567) (lf 882806693846089776) (lf 3547567) (lf 3547567))) (node (node (lf 1712265) (lf 105563585773608) (lf 1712265) (lf 1712265)) (node (lf 35738356244511) (lf 918836590779252790) (lf 35738356244511) (lf 35738356244511)) (node (lf 6913024067) (lf 9150621013826612281444) (lf 6913024067) (lf 6913024067)) (lf 3440955)) (node (node (lf 119859250946194) (lf 1080973872201597000) (lf 119859250946194) (lf 119859250946194)) (node (lf 8412670170696942895236) (lf 8855301948771138011194) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930564976683) (lf 891813890416492552) (lf 59930564976683) (lf 59930564976683)) (lf 3391851)) (node (node (lf 15436406946) (lf 1008908577555300392) (lf 15436406946) (lf 15436406946)) (node (lf 8707854109071898132620) (lf 9150539929242110165056) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1085498367919587536) (lf 6494019608349008805910) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 1080973869248479239))) (node (node (node (lf 4630618117) (lf 1035933474257109016) (lf 4630618117) (lf 4630618117)) (node (lf 12349489300) (lf 8412580083304722071596) (lf 12349489300) (lf 12349489300)) (node (lf 122610245001371) (lf 1053968770332967014) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 936857586492899398) (lf 3293455) (lf 3293455))) (node (node (lf 14161207443) (lf 954857689472204844) (lf 14161207443) (lf 14161207443)) (node (lf 1441187618913386528) (lf 8855301946572114755638) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 13134604257418382426180) (lf 127555160989744) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3162439)) (node (node (lf 6375612447) (lf 1117009266290393172) (lf 6375612447) (lf 6375612447)) (node (lf 40136939708425) (lf 1080976073238118458) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071985919098699946) (lf 6493920523659648335884) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3391859)) (node (node (lf 90068884532267569981440010) (lf 112163608395816) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192783) (lf 8634112159970596012096) (lf 62128917192783) (lf 62128917192783)) (node (lf 111830139851395718072385586) (lf 7674566195271317061658) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1053968763756265483))) (node (node (node (lf 22541666164741) (lf 126457528238104) (lf 22541666164741) (lf 22541666164741)) (node (lf 100617327796375) (lf 1008918478260535340) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 9150593983432754987092) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 1044949476047454278) (lf 3277083) (lf 3277083))) (node (node (lf 14295474325) (lf 1035927980323160118) (lf 14295474325) (lf 14295474325)) (node (lf 14161584323) (lf 1080976072969682998) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238163494748198) (lf 6493929528659879837704) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342673)) (node (node (lf 12953329821) (lf 1080990364876013670) (lf 12953329821) (lf 12953329821)) (node (lf 15638077641) (lf 8855446063959214129210) (lf 15638077641) (lf 15638077641)) (node (lf 15906676909) (lf 1044931879968833548) (lf 15906676909) (lf 15906676909)) (lf 3416479)) (node (node (lf 11068532865974057410572) (lf 1026937269984591912) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1745107) (lf 8412670170690432434248) (lf 1745107) (lf 1745107)) (node (lf 16712016057) (lf 1071957877122252832) (lf 16712016057) (lf 16712016057)) (lf 94560953106456))) (node (node (node (lf 11611119757) (lf 1035951066443415576) (lf 11611119757) (lf 11611119757)) (node (lf 94905178115550791936065562) (lf 8855419034664868462636) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332689952801) (lf 8634103167064992415834) (lf 53332689952801) (lf 53332689952801)) (lf 3195179)) (node (node (lf 1261025489527685140) (lf 112163072213056) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 125907571876035) (lf 9150593966940080570422) (lf 125907571876035) (lf 125907571876035)) (node (lf 132506789404901) (lf 6272640657369000624136) (lf 132506789404901) (lf 132506789404901)) (lf 3408225)) (node (node (lf 1417379) (lf 1080958476085461032) (lf 1417379) (lf 1417379)) (node (lf 128657491853515) (lf 8855337980866691924032) (lf 128657491853515) (lf 128657491853515)) (node (lf 16175194343) (lf 1044926382947483668) (lf 16175194343) (lf 16175194343)) (lf 864785690750451719)) (node (node (lf 1450033) (lf 1053968763756265512) (lf 1450033) (lf 1450033)) (node (lf 14832803989) (lf 8486529204579442917448) (lf 14832803989) (lf 14832803989)) (node (lf 1949886) (lf 1044939578295173158) (lf 1949886) (lf 1949886)) (lf 1008900880973791256)))) (node (node (node (node (lf 1204357) (lf 981886979388424216) (lf 1204357) (lf 1204357)) (node (lf 1532083) (lf 8043618180232095678508) (lf 1532083) (lf 1532083)) (node (lf 16711950549) (lf 1053962173263200346) (lf 16711950549) (lf 16711950549)) (node (lf 3227913) (lf 1044939578966261808) (lf 3227913) (lf 3227913))) (node (node (lf 936845490254872712) (lf 119857237147688) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 11732412989545260630046) (lf 8486340043499488362550) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504023779) (lf 9150639029324633423974) (lf 15504023779) (lf 15504023779)) (lf 3277119)) (node (node (lf 86322065875085) (lf 123158993797216) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027628456416746422278) (lf 8043681238323460374586) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 109412288176133265261609002) (lf 1044939576281907208) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3162479)) (node (node (lf 26940786663433) (lf 1080966172666970152) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 8634058116775067467840) (lf 5436465223) (lf 5436465223)) (node (lf 1085497268139327664) (lf 8781442895090918227990) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 126457528238091))) (node (node (node (lf 13221568645) (lf 112163608395800) (lf 13221568645) (lf 13221568645)) (node (lf 65425170161703) (lf 9150449846254446313516) (lf 65425170161703) (lf 65425170161703)) (node (lf 999920078253801626) (lf 1117021364139524202) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227925) (lf 1044942878440718398) (lf 3227925) (lf 3227925))) (node (node (lf 1220629) (lf 1035922482765021228) (lf 1220629) (lf 1220629)) (node (lf 106115624272048) (lf 8043681236124437119030) (lf 106115624272048) (lf 106115624272048)) (node (lf 128108474425541) (lf 7231754255613330292744) (lf 128108474425541) (lf 128108474425541)) (lf 3293511)) (node (node (lf 4228112407) (lf 1053962170041974874) (lf 4228112407) (lf 4228112407)) (node (lf 114912455614661) (lf 8412670162993851039802) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742765) (lf 7305577262904345001996) (lf 7315742765) (lf 7315742765)) (lf 3252619)) (node (node (lf 129205167022243) (lf 1053952271081603112) (lf 129205167022243) (lf 129205167022243)) (node (lf 12396716473473078771784) (lf 9150639008433912496192) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 15168323762) (lf 891813891624452122) (lf 15168323762) (lf 15168323762)) (lf 100066027552792))) (node (node (node (lf 9740205152082650513412) (lf 981901273039798296) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 855784546461073558) (lf 1080976072298594348) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8265136760400524181660) (lf 9150611997831264501844) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244321) (lf 1044957172897398858) (lf 3244321) (lf 3244321))) (node (node (lf 30238247673875) (lf 864793393506025530) (lf 30238247673875) (lf 30238247673875)) (node (lf 15235342531) (lf 8412670160794827784246) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 1044917586049024008) (lf 131407277777095) (lf 131407277777095)) (lf 3490133)) (node (node (lf 123158188531868) (lf 1117024659453182064) (lf 123158188531868) (lf 123158188531868)) (node (lf 1663051) (lf 9150611983537613340730) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 1044943974596919308) (lf 62129856929895) (lf 62129856929895)) (lf 3539325)) (node (node (lf 15906250925) (lf 1008926169741606952) (lf 15906250925) (lf 15906250925)) (node (lf 1794259) (lf 9150539933640156676168) (lf 1794259) (lf 1794259)) (node (lf 1007675) (lf 828759099599880230) (lf 1007675) (lf 1007675)) (lf 13690535960))) (node (node (node (lf 112711552966797) (lf 1035953265466703896) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816351084699) (lf 8634085127377715462188) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738600452128) (lf 8855491117547673960538) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3391789)) (node (node (lf 50031738740763) (lf 1026926278626541632) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840344261) (lf 9150611981338590085174) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404873) (lf 7453232278088559411208) (lf 132506789404873) (lf 132506789404873)) (lf 3375461)) (node (node (lf 1876141) (lf 954863182198259752) (lf 1876141) (lf 1876141)) (node (lf 121510062301387) (lf 1008918479602712640) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129856716849) (lf 127555698065428) (lf 62129856716849) (lf 62129856716849)) (lf 1026915279751708683)) (node (node (lf 35737416605737) (lf 1117024657037197352) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728711) (lf 8634112164368642523208) (lf 1728711) (lf 1728711)) (node (lf 3162371) (lf 8191291208715307974694) (lf 3162371) (lf 3162371)) (lf 1116987273641295896))))) (node (node (node (node (node (lf 90117) (lf 981884780365135896) (lf 90117) (lf 90117)) (node (lf 11216124835161333678120) (lf 7822239236948668891180) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14967005383) (lf 9150666034429723279432) (lf 14967005383) (lf 14967005383)) (node (lf 3293443) (lf 936849888971980842) (lf 3293443) (lf 3293443))) (node (node (lf 9961593105864873558022) (lf 1117019159478976536) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 4362575931) (lf 9150611975841031946284) (lf 4362575931) (lf 4362575931)) (node (lf 1013431976714698912) (lf 8855464099248444571744) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3244337)) (node (node (lf 102814874558611) (lf 112163609083976) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377247941) (lf 918839889582620730) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803273) (lf 1044928581165465608) (lf 136905372803273) (lf 136905372803273)) (lf 3539301)) (node (node (lf 30239724216359) (lf 1080963973643681832) (lf 30239724216359) (lf 30239724216359)) (node (lf 121510062301325) (lf 1117004870659801152) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657386792527724592) (lf 1044919786011836438) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 1035930175722176523))) (node (node (node (lf 1597603) (lf 1080966172666970136) (lf 1597603) (lf 1597603)) (node (lf 12282388627) (lf 8855274919476792344620) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 1053965471798083680) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 8781541988576371720240) (lf 3195149) (lf 3195149))) (node (node (lf 5570224147) (lf 131951865233448) (lf 5570224147) (lf 5570224147)) (node (lf 105565935583414) (lf 918839889314185270) (lf 105565935583414) (lf 105565935583414)) (node (lf 15504007363) (lf 792721503602212896) (lf 15504007363) (lf 15504007363)) (lf 3473729)) (node (node (lf 990879889489084564) (lf 136353133330552) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13490512067) (lf 9150485882748046737466) (lf 13490512067) (lf 13490512067)) (node (lf 131407411962027) (lf 1044957168468213768) (lf 131407411962027) (lf 131407411962027)) (lf 3408241)) (node (node (lf 32438747504683) (lf 981890277923356712) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731147) (lf 8634085138372831739968) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 1071957876451164182) (lf 974899) (lf 974899)) (lf 1008922871206674439))) (node (node (node (lf 13221666949) (lf 1053952271081603096) (lf 13221666949) (lf 13221666949)) (node (lf 11437512784544503480342) (lf 8412616112101741101100) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241869909) (lf 8634058127770183745620) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 1044949475913236548) (lf 3277079) (lf 3277079))) (node (node (lf 1243039678052057092) (lf 864791194482769974) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4765294659) (lf 9150485880549023481910) (lf 4765294659) (lf 4765294659)) (node (lf 15638241477) (lf 7231790284410349322248) (lf 15638241477) (lf 15638241477)) (lf 3244363)) (node (node (lf 53328528793625) (lf 1053965468576858208) (lf 53328528793625) (lf 53328528793625)) (node (lf 15638012103) (lf 8412697184591615311930) (lf 15638012103) (lf 15638012103)) (node (lf 15906726117) (lf 8781316788803793485836) (lf 15906726117) (lf 15906726117)) (lf 3473785)) (node (node (lf 128655344099490) (lf 125358016593960) (lf 128655344099490) (lf 128655344099490)) (node (lf 15101206733) (lf 1026932878649098312) (lf 15101206733) (lf 15101206733)) (node (lf 8121147447) (lf 1044926383752790048) (lf 8121147447) (lf 8121147447)) (lf 116558702215192))) (node (node (node (lf 352267) (lf 1080980466318344216) (lf 352267) (lf 352267)) (node (lf 136352328261814) (lf 8486457131592242069548) (lf 136352328261814) (lf 136352328261814)) (node (lf 1576312652513787934) (lf 9150666041026793046100) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3309863)) (node (node (lf 10256632915856606773254) (lf 1008908581582143546) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55531042021443) (lf 8265123229802647207990) (lf 55531042021443) (lf 55531042021443)) (node (lf 127008828350631) (lf 6272613635771236352008) (lf 127008828350631) (lf 127008828350631)) (lf 3473755)) (node (node (lf 1466531) (lf 112161729118248) (lf 1466531) (lf 1466531)) (node (lf 12175328519692063694858) (lf 918844288031850560) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 61030076833839) (lf 828744804740546580) (lf 61030076833839) (lf 61030076833839)) (lf 100059182202891)) (node (node (lf 4228259887) (lf 1035951066443415592) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 8855419050058031251528) (lf 1744981) (lf 1744981)) (node (lf 892989) (lf 882806693175001126) (lf 892989) (lf 892989)) (lf 131948911853592)))) (node (node (node (node (lf 155659) (lf 1053942375476805656) (lf 155659) (lf 155659)) (node (lf 16174817457) (lf 8633895976193365557292) (lf 16174817457) (lf 16174817457)) (node (lf 1843413) (lf 1035944476218802260) (lf 1843413) (lf 1843413)) (node (lf 3449251) (lf 8781541985277836836906) (lf 3449251) (lf 3449251))) (node (node (lf 1712269) (lf 94568469332008) (lf 1712269) (lf 1712269)) (node (lf 1564735) (lf 9150666019036560490540) (lf 1564735) (lf 1564735)) (node (lf 6778806339) (lf 8855491120846208843872) (lf 6778806339) (lf 6778806339)) (lf 3522871)) (node (node (lf 102265051635858) (lf 1026930676673052744) (lf 102265051635858) (lf 102265051635858)) (node (lf 8412670172896167502018) (lf 8412580091001303466042) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117024664621465800) (lf 1044931879700398088) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3457383)) (node (node (lf 88859811120685952352403462) (lf 112162668757032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132676) (lf 8486457142587358347328) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192074417) (lf 1044923084546768918) (lf 132507192074417) (lf 132507192074417)) (lf 112163608395787))) (node (node (node (lf 1409359877) (lf 954868679756480536) (lf 1409359877) (lf 1409359877)) (node (lf 12416606357) (lf 7822284272944942678060) (lf 12416606357) (lf 12416606357)) (node (lf 122610379350171) (lf 1053967670821339236) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211535) (lf 936856486981271620) (lf 3211535) (lf 3211535))) (node (node (lf 14161191059) (lf 864785696924631084) (lf 14161191059) (lf 14161191059)) (node (lf 1441187619047702560) (lf 8412580088802280210486) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 8634112179769926238370) (lf 101166881873968) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178821)) (node (node (lf 2214846491) (lf 1035944472997576788) (lf 2214846491) (lf 2214846491)) (node (lf 126457260597442) (lf 1026932877709574202) (lf 126457260597442) (lf 126457260597442)) (node (lf 1071986469458690218) (lf 5903624713299868942348) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3506545)) (node (node (lf 58827831877675) (lf 1053947873035026472) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 8634103152771341254720) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 1044949472826228758) (lf 811091) (lf 811091)) (lf 1053965465221332999))) (node (node (node (lf 319495) (lf 119860458373144) (lf 319495) (lf 319495)) (node (lf 101717107859607) (lf 9150485875051465343020) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853197) (lf 8486511196778003169364) (lf 14832853197) (lf 14832853197)) (node (lf 3162395) (lf 7674755370644922777670) (lf 3162395) (lf 3162395))) (node (node (lf 14295408787) (lf 981884784794615862) (lf 14295408787) (lf 14295408787)) (node (lf 6644359235) (lf 1026932877441138742) (lf 6644359235) (lf 6644359235)) (node (lf 61029808136231) (lf 5682272789415183171592) (lf 61029808136231) (lf 61029808136231)) (lf 3244369)) (node (node (lf 1297089471455674392) (lf 1053967667600113764) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 128107132035269) (lf 8412724206189379584058) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175177933) (lf 1044926382410612748) (lf 16175177933) (lf 16175177933)) (lf 3219847)) (node (node (lf 11068532865974057410602) (lf 136353133035560) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1080987069898653896) (lf 1117004871196672072) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 206716307161204) (lf 891813892027105312) (lf 206716307161204) (lf 206716307161204)) (lf 128653330300952))) (node (node (node (lf 147335430619140) (lf 1053962166686400536) (lf 147335430619140) (lf 147335430619140)) (node (lf 94905178124558541550665770) (lf 8265123224305089069100) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843423) (lf 8855446081551400173658) (lf 1843423) (lf 1843423)) (lf 3424553)) (node (node (lf 13745439023113) (lf 1080966175620202554) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681115941660810297348) (lf 8486511180285328752694) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1044962122311188646) (lf 7453205256490795139080) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3318163)) (node (node (lf 15235080355) (lf 1026915279751708712) (lf 15235080355) (lf 15235080355)) (node (lf 129207314768067) (lf 8412616123096857378880) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503516619794991923246) (lf 828750302298767380) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 126454307012619)) (node (node (lf 4228243495) (lf 1053967664244621352) (lf 4228243495) (lf 4228243495)) (node (lf 12544308438262509879316) (lf 8634085142770878251080) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1933532) (lf 999900283486847014) (lf 1933532) (lf 1933532)) (lf 864785690750451736)))) (node (node (node (node (lf 548883) (lf 900822184887795736) (lf 548883) (lf 548883)) (node (lf 3959840803) (lf 7379535393577343860780) (lf 3959840803) (lf 3959840803)) (node (lf 2040033) (lf 1008926176989413466) (lf 2040033) (lf 2040033)) (node (lf 3383707) (lf 891813893100847152) (lf 3383707) (lf 3383707))) (node (node (lf 1450145) (lf 109961632350248) (lf 1450145) (lf 1450145)) (node (lf 35738356211759) (lf 7822257256844736544822) (lf 35738356211759) (lf 35738356211759)) (node (lf 6913024035) (lf 8855491123045232099428) (lf 6913024035) (lf 6913024035)) (lf 3473723)) (node (node (lf 88521223397525) (lf 1117002669220626504) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412670172895966150788) (lf 9150449853951027707962) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076801099) (lf 936849886690279432) (lf 61030076801099) (lf 61030076801099)) (lf 3441003)) (node (node (lf 126456052375714) (lf 1026922976333217832) (lf 126456052375714) (lf 126456052375714)) (node (lf 8707854107422429315212) (lf 8265123235300205346880) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367919587504) (lf 828759098526138390) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1080973869248479243))) (node (node (node (lf 4630683653) (lf 1053947873035026456) (lf 4630683653) (lf 4630683653)) (node (lf 1499191) (lf 8486367059599694495788) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1080990368097239142) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 127556637884486) (lf 3326223) (lf 3326223))) (node (node (lf 12013756563) (lf 981879287236476972) (lf 12013756563) (lf 12013756563)) (node (lf 106115691389105) (lf 9150449851752004452406) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603345246266892386) (lf 15570763893) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3211591)) (node (node (lf 2080595991) (lf 1008926173768187994) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453641) (lf 1117004870257147962) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 828743704692031500) (lf 1941613) (lf 1941613)) (lf 3424627)) (node (node (lf 102815948431523) (lf 954873077803057192) (lf 102815948431523) (lf 102815948431523)) (node (lf 62128917192777) (lf 8855473088855513284672) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859795) (lf 8781370839695903424538) (lf 1859795) (lf 1859795)) (lf 1080990361923141643))) (node (node (node (lf 40134926082057) (lf 128656551526424) (lf 40134926082057) (lf 40134926082057)) (node (lf 855785096552530086) (lf 1026932876770050092) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14832804045) (lf 8486529211176512684116) (lf 14832804045) (lf 14832804045)) (node (lf 3326235) (lf 8781587036667273412678) (lf 3326235) (lf 3326235))) (node (node (lf 14295408773) (lf 1053942378832674870) (lf 14295408773) (lf 14295408773)) (node (lf 15235326147) (lf 1117004869988712502) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777123) (lf 828744803935240200) (lf 131407277777123) (lf 131407277777123)) (lf 3391829)) (node (node (lf 15100813469) (lf 1117019161895043174) (lf 15100813469) (lf 15100813469)) (node (lf 14027399305) (lf 9150593969139103825978) (lf 14027399305) (lf 14027399305)) (node (lf 15906480301) (lf 936849886958714892) (lf 15906480301) (lf 15906480301)) (lf 3441021)) (node (node (lf 11879686315) (lf 1053958868151468072) (lf 11879686315) (lf 11879686315)) (node (lf 14698586323) (lf 8486457146985404858440) (lf 14698586323) (lf 14698586323)) (node (lf 16712007864) (lf 1044942876427452448) (lf 16712007864) (lf 16712007864)) (lf 100059182333976))) (node (node (node (lf 13758603405) (lf 1053965465221333016) (lf 13758603405) (lf 13758603405)) (node (lf 105015911276715) (lf 9150566939844758159404) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332555735073) (lf 8855464095949909688410) (lf 53332555735073) (lf 53332555735073)) (lf 3260715)) (node (node (lf 1261025489527685128) (lf 954868684588482624) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 117111747289283) (lf 8486529194683838267446) (lf 117111747289283) (lf 117111747289283)) (node (lf 136904835916005) (lf 6494001586253917896712) (lf 136904835916005) (lf 136904835916005)) (lf 3440993)) (node (node (lf 15369347235) (lf 1116987273641295912) (lf 15369347235) (lf 15369347235)) (node (lf 1053962173263995074) (lf 9150485886046581620800) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16040943847) (lf 1044931880505704468) (lf 16040943847) (lf 16040943847)) (lf 864785690750451723)) (node (node (lf 26941189365801) (lf 1117019159478976552) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295802005) (lf 8634103157169387765832) (lf 14295802005) (lf 14295802005)) (node (lf 1818814) (lf 8191237165519779430438) (lf 1818814) (lf 1818814)) (lf 1026915279751708696)))) (node (node (node (node (lf 1335429) (lf 1008908577555300376) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 8264979109117012951084) (lf 1466531) (lf 1466531)) (node (lf 16711852233) (lf 1080983771027472474) (lf 16711852233) (lf 16711852233)) (node (lf 3260681) (lf 7305793455477668479024) (lf 3260681) (lf 3260681))) (node (node (lf 1204243) (lf 123155772080168) (lf 1204243) (lf 1204243)) (node (lf 106115691405495) (lf 8633913996089433210934) (lf 106115691405495) (lf 106115691405495)) (node (lf 15772459235) (lf 9150666053121420951658) (lf 15772459235) (lf 15772459235)) (lf 3350935)) (node (node (lf 121506572230805) (lf 125358017052772) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217785703672605851654) (lf 8265042167208377647162) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288167125515646877738) (lf 1044942874816839688) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3285391)) (node (node (lf 162730942472230) (lf 1116994970222805032) (lf 162730942472230) (lf 162730942472230)) (node (lf 6376005711) (lf 8855419045659984740416) (lf 6376005711) (lf 6376005711)) (node (lf 974965) (lf 882806692101259286) (lf 974965) (lf 974965)) (lf 128656551526411))) (node (node (node (lf 10000375941) (lf 954873077803057176) (lf 10000375941) (lf 10000375941)) (node (lf 11437260579116744491030) (lf 918844286689673260) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 990912328639266970) (lf 1117024662674407536) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277077) (lf 1044943977952362558) (lf 3277077) (lf 3277077))) (node (node (lf 46730922074131) (lf 1053936881274535980) (lf 46730922074131) (lf 46730922074131)) (node (lf 106115624272032) (lf 8265042165009354391606) (lf 106115624272032) (lf 106115624272032)) (node (lf 15638241507) (lf 1044912088490803208) (lf 15638241507) (lf 15638241507)) (lf 3342663)) (node (node (lf 6375596055) (lf 1080983767806247002) (lf 6375596055) (lf 6375596055)) (node (lf 13490512069) (lf 8634031091878768312378) (lf 13490512069) (lf 13490512069)) (node (lf 7584194661) (lf 7453151215494289850380) (lf 7584194661) (lf 7584194661)) (lf 3375481)) (node (node (lf 102266125508770) (lf 1080973869248479272) (lf 102266125508770) (lf 102266125508770)) (node (lf 123709085556937) (lf 9150666030031676768320) (lf 123709085556937) (lf 123709085556937)) (node (lf 991349) (lf 936849887898239002) (lf 991349) (lf 991349)) (lf 102265050841112))) (node (node (node (lf 9740205152083657170950) (lf 1008922871206674456) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12953526455) (lf 1117004869317623852) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 8634112170965712289876) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 1044957173300052048) (lf 3277089) (lf 3277089))) (node (node (lf 30238650343447) (lf 900822190525055034) (lf 30238650343447) (lf 30238650343447)) (node (lf 14161633475) (lf 8486457137089800208438) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 8781325793804024987656) (lf 131407277777063) (lf 131407277777063)) (lf 3539285)) (node (node (lf 1335331) (lf 819749693805658152) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 9150620990736868098106) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929871) (lf 1044957168736649228) (lf 62129856929871) (lf 62129856929871)) (lf 3383707)) (node (node (lf 15906218125) (lf 1026940568519524392) (lf 15906218125) (lf 15906218125)) (node (lf 1728707) (lf 8265123239698251857992) (lf 1728707) (lf 1728707)) (node (lf 1007725) (lf 7231916401692590342182) (lf 1007725) (lf 1007725)) (lf 119852807553048))) (node (node (node (lf 918828892453707908) (lf 1053967664244621336) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 104466155454634) (lf 8855446056262632734764) (lf 104466155454634) (lf 104466155454634)) (node (lf 1585320401323032608) (lf 9150639022727563657306) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3440941)) (node (node (lf 50031738707987) (lf 1035933477881299008) (lf 50031738707987) (lf 50031738707987)) (node (lf 112713432342661) (lf 8855473083357955145782) (lf 112713432342661) (lf 112713432342661)) (node (lf 136904835915977) (lf 8191102041038283653128) (lf 136904835915977) (lf 136904835915977)) (lf 3391845)) (node (node (lf 15369347205) (lf 1008906378532012072) (lf 15369347205) (lf 15369347205)) (node (lf 121509793849541) (lf 1026932878112227392) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129722499121) (lf 1044943975133790228) (lf 62129722499121) (lf 62129722499121)) (lf 1035922479140667403)) (node (node (lf 62125695672361) (lf 6863008545114027376684) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728663) (lf 8855473093253559795784) (lf 1728663) (lf 1728663)) (node (lf 3187075) (lf 1044949473899970598) (lf 3187075) (lf 3187075)) (lf 864791188308672536))))) (node (node (node (node (node (lf 155653) (lf 1008906378532012056) (lf 155653) (lf 155653)) (node (lf 12953460909) (lf 8264961094718503436332) (lf 12953460909) (lf 12953460909)) (node (lf 14967005335) (lf 981901280690258004) (lf 14967005335) (lf 14967005335)) (node (lf 3318163) (lf 127555698245674) (lf 3318163) (lf 3318163))) (node (node (lf 1155209) (lf 1080992560946429976) (lf 1155209) (lf 1155209)) (node (lf 4094124077) (lf 8855473077860397006892) (lf 4094124077) (lf 4094124077)) (node (lf 1859683) (lf 9150612004428334268512) (lf 1859683) (lf 1859683)) (lf 3359031)) (node (node (lf 120407060603027) (lf 954873082634993736) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747289221) (lf 7822284280641524072506) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117024664621465828) (lf 828759097586614280) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359079)) (node (node (lf 56628540153895) (lf 1116992771199516712) (lf 56628540153895) (lf 56628540153895)) (node (lf 130306155323533) (lf 8043735284817523802176) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192107241) (lf 6125039690877872898070) (lf 132507192107241) (lf 132507192107241)) (lf 900825483422728199))) (node (node (node (lf 106663500726404) (lf 1116994970222805016) (lf 106663500726404) (lf 106663500726404)) (node (lf 12550824099) (lf 9150422824656682041388) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357961290) (lf 1080987069562355808) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244301) (lf 1044949474571059248) (lf 3244301) (lf 3244301))) (node (node (lf 10134659219) (lf 136349911810088) (lf 10134659219) (lf 10134659219)) (node (lf 1581121) (lf 7822284278442500816950) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 792724801734443046) (lf 15504007331) (lf 15504007331)) (lf 3506497)) (node (node (lf 990879889489084556) (lf 981901277469032532) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127007083520195) (lf 954875283671515194) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407411765419) (lf 1071984263790706696) (lf 131407411765419) (lf 131407411765419)) (lf 3441009)) (node (node (lf 58827026571307) (lf 1008911876090232872) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989319) (lf 8855446067257749012544) (lf 6375989319) (lf 6375989319)) (node (lf 1007715) (lf 8191210135125922136086) (lf 1007715) (lf 1007715)) (lf 1008922871206674443))) (node (node (node (lf 1613957) (lf 1080973869248479256) (lf 1613957) (lf 1613957)) (node (lf 101717107957927) (lf 8486403088396713525292) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 8855419056655101018196) (lf 6510321749) (lf 6510321749)) (node (lf 3293463) (lf 8781587035567761784900) (lf 3293463) (lf 3293463))) (node (node (lf 1243039678253408260) (lf 900819991501799478) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 5033730115) (lf 954875283403079734) (lf 5033730115) (lf 5033730115)) (node (lf 15906676933) (lf 7305577260705321746440) (lf 15906676933) (lf 15906676933)) (lf 3342667)) (node (node (lf 53330676293663) (lf 1080987066341130336) (lf 53330676293663) (lf 53330676293663)) (node (lf 13490512009) (lf 8634058113476532584506) (lf 13490512009) (lf 13490512009)) (node (lf 15906726093) (lf 1044917586317459468) (lf 15906726093) (lf 15906726093)) (lf 3506553)) (node (node (lf 1417261) (lf 126457528238120) (lf 1417261) (lf 1417261)) (node (lf 16174948557) (lf 1035940077903855688) (lf 16174948557) (lf 16174948557)) (node (lf 7986798647) (lf 828759099197227040) (lf 7986798647) (lf 7986798647)) (lf 123155772080152))) (node (node (node (lf 614411) (lf 1117009263874179096) (lf 614411) (lf 614411)) (node (lf 1531963) (lf 8634031084182186917932) (lf 1531963) (lf 1531963)) (node (lf 1576312102422429726) (lf 8412724223781565628506) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3326247)) (node (node (lf 12282159251) (lf 1026922980091658298) (lf 12282159251) (lf 12282159251)) (node (lf 55531042054213) (lf 8412697182392592056374) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 6493974564656153624584) (lf 131407143297191) (lf 131407143297191)) (lf 3490139)) (node (node (lf 1859747) (lf 954857684640038952) (lf 1859747) (lf 1859747)) (node (lf 120410282221763) (lf 7822320312737077985344) (lf 120410282221763) (lf 120410282221763)) (node (lf 110620845065368920025317422) (lf 1044917586854330388) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 105557411430407)) (node (node (lf 7449485359) (lf 1053965465221333032) (lf 7449485359) (lf 7449485359)) (node (lf 51132995625029) (lf 9150566955237920948296) (lf 51132995625029) (lf 51132995625029)) (node (lf 761917) (lf 891813892429758502) (lf 761917) (lf 761917)) (lf 136347495235608)))) (node (node (node (node (lf 286731) (lf 1080963973643681816) (lf 286731) (lf 286731)) (node (lf 131954281685164) (lf 8855256905078282829868) (lf 131954281685164) (lf 131954281685164)) (node (lf 1745097) (lf 1053958874728317012) (lf 1745097) (lf 1745097)) (node (lf 3482023) (lf 1044957170749915178) (lf 3482023) (lf 3482023))) (node (node (lf 1319049) (lf 100066027552808) (lf 1319049) (lf 1319049)) (node (lf 35738356244535) (lf 7084387493895012302902) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778806307) (lf 9150639026026098540640) (lf 6778806307) (lf 6778806307)) (lf 3359035)) (node (node (lf 119857237680274) (lf 1035937875927810120) (lf 119857237680274) (lf 119857237680274)) (node (lf 7822338331541218279556) (lf 8486367067296275890234) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117024664621449416) (lf 855785093397463048) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3539303)) (node (node (lf 127005875298467) (lf 954865381221548072) (lf 127005875298467) (lf 127005875298467)) (node (lf 8117504253868195217548) (lf 8634031095177303195712) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057856689) (lf 828753600967917590) (lf 132507057856689) (lf 132507057856689)) (lf 1026930672914726919))) (node (node (node (lf 4630585349) (lf 1008911876090232856) (lf 4630585349) (lf 4630585349)) (node (lf 1466517) (lf 8043645201829859950636) (lf 1466517) (lf 1466517)) (node (lf 122610245066955) (lf 1080989268585611364) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 127556503666756) (lf 3244303) (lf 3244303))) (node (node (lf 10403111059) (lf 900814493943660588) (lf 10403111059) (lf 10403111059)) (node (lf 11806208975238779502624) (lf 8486367065097252634678) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1876069) (lf 101166881923120) (lf 1876069) (lf 1876069)) (lf 3227973)) (node (node (lf 2214846487) (lf 1053958871507091540) (lf 2214846487) (lf 2214846487)) (node (lf 1646665) (lf 1035940076964331578) (lf 1646665) (lf 1646665)) (node (lf 1071986469458493610) (lf 6124985642184786214924) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3539313)) (node (node (lf 58827831861283) (lf 1080969471201902632) (lf 58827831861283) (lf 58827831861283)) (node (lf 53331750412361) (lf 8855464081656258527296) (lf 53331750412361) (lf 53331750412361)) (node (lf 811059) (lf 1071984264730230806) (lf 811059) (lf 811059)) (lf 1053965465221333003))) (node (node (node (lf 581639) (lf 123158993305624) (lf 581639) (lf 581639)) (node (lf 105015642841255) (lf 954875282731991084) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853149) (lf 8634085149367948017748) (lf 14832853149) (lf 14832853149)) (node (lf 3195163) (lf 8191264204709729747014) (lf 3195163) (lf 3195163))) (node (node (lf 10537312389) (lf 1008906382558887990) (lf 10537312389) (lf 10537312389)) (node (lf 13356277955) (lf 1035940076695896118) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219142) (lf 5903633718300100444168) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3260753)) (node (node (lf 1297089473536073758) (lf 1080989265364385892) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 15638012101) (lf 8486511182484352008250) (lf 15638012101) (lf 15638012101)) (node (lf 16175177901) (lf 7453250294686092181516) (lf 16175177901) (lf 16175177901)) (lf 3375485)) (node (node (lf 90673421238059478307651596) (lf 981901273039798312) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728595) (lf 8043735289215570313288) (lf 1728595) (lf 1728595)) (node (lf 206716307161204) (lf 936849888300892192) (lf 206716307161204) (lf 206716307161204)) (lf 131951865233432))) (node (node (node (lf 1206988890263601156) (lf 1080983764853276696) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 94905178124558541550665754) (lf 8412697176895033917484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 9150593986731289870426) (lf 1827035) (lf 1827035)) (lf 3457321)) (node (node (lf 18143619768329) (lf 1116994972639232058) (lf 18143619768329) (lf 18143619768329)) (node (lf 112713432342723) (lf 8634085132875273601078) (lf 112713432342723) (lf 112713432342723)) (node (lf 1071984270166769830) (lf 1044923083607244808) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3342687)) (node (node (lf 12013887651) (lf 1035922479140667432) (lf 12013887651) (lf 12013887651)) (node (lf 119860459299010) (lf 8486403099391829803072) (lf 119860459299010) (lf 119860459299010)) (node (lf 132507192090855) (lf 1044923084412551188) (lf 132507192090855) (lf 132507192090855)) (lf 131951865233419)) (node (node (lf 7449468967) (lf 1080989262411497512) (lf 7449468967) (lf 7449468967)) (node (lf 12544308438262509764628) (lf 8855446071655795523656) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16040845503) (lf 127555698212902) (lf 16040845503) (lf 16040845503)) (lf 900814488306286616)))) (node (node (node (node (lf 548899) (lf 112162668757016) (lf 548899) (lf 548899)) (node (lf 3959840787) (lf 918836590108164140) (lf 3959840787) (lf 3959840787)) (node (lf 2040009) (lf 1026940575498928218) (lf 2040009) (lf 2040009)) (node (lf 3178761) (lf 936849889374634032) (lf 3178761) (lf 3178761))) (node (node (lf 1712289) (lf 13691486248) (lf 1712289) (lf 1712289)) (node (lf 35738356211743) (lf 8264979114614571089974) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181459523) (lf 9150639028225121796196) (lf 7181459523) (lf 7181459523)) (lf 3522875)) (node (node (lf 88521223397517) (lf 116561924030548) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670172896167501956) (lf 918844287629197370) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030076604459) (lf 127555697967112) (lf 61030076604459) (lf 61030076604459)) (lf 3457387)) (node (node (lf 15436529831) (lf 1035930175722176552) (lf 15436529831) (lf 15436529831)) (node (lf 8707854109071898083468) (lf 8412697187890150195264) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085498367919390896) (lf 7453277321781414592534) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 125358016593927))) (node (node (node (lf 10000343173) (lf 1080969471201902616) (lf 10000343173) (lf 10000343173)) (node (lf 34638307680295) (lf 8633941012189639344172) (lf 34638307680295) (lf 34638307680295)) (node (lf 999920078253867210) (lf 1117019165116268646) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178773) (lf 127556906319946) (lf 3178773) (lf 3178773))) (node (node (lf 14161240211) (lf 1008900885000749100) (lf 14161240211) (lf 14161240211)) (node (lf 106115691389089) (lf 918844287360761910) (lf 106115691389089) (lf 106115691389089)) (node (lf 1603345245797105732) (lf 5460866824533992112136) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3227975)) (node (node (lf 4228112411) (lf 1026940572277702746) (lf 4228112411) (lf 4228112411)) (node (lf 44535120437257) (lf 8043735281518988918842) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194667) (lf 7010429357724455305228) (lf 7584194667) (lf 7584194667)) (lf 3473779)) (node (node (lf 129204227498147) (lf 981894675969933352) (lf 129204227498147) (lf 129204227498147)) (node (lf 1513262256791076936) (lf 9150620994035402981440) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1859763) (lf 828753601236353050) (lf 1859763) (lf 1859763)) (lf 10469310488))) (node (node (node (lf 9740061028098481635332) (lf 131955086458904) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 855785096552530070) (lf 1035940076024807468) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14832803997) (lf 8634103163766457532500) (lf 14832803997) (lf 14832803997)) (node (lf 3178785) (lf 1044957172628963398) (lf 3178785) (lf 3178785))) (node (node (lf 954848892909928580) (lf 1080963976596946998) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13624729795) (lf 8043735279319965663286) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643271) (lf 7305586267904576503816) (lf 128108608643271) (lf 128108608643271)) (lf 3424597)) (node (node (lf 123708011454621) (lf 1080992563899269226) (lf 123708011454621) (lf 123708011454621)) (node (lf 15638012041) (lf 8634103149472806371386) (lf 15638012041) (lf 15638012041)) (node (lf 8855504637150434525356) (lf 127555697999884) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3473789)) (node (node (lf 11611234445) (lf 1080980466318344232) (lf 11611234445) (lf 11611234445)) (node (lf 14295916739) (lf 8634031099575349706824) (lf 14295916739) (lf 14295916739)) (node (lf 1007723) (lf 1044943975939096608) (lf 1007723) (lf 1007723)) (lf 102258474024984))) (node (node (node (lf 13758734477) (lf 1080987063388209176) (lf 13758734477) (lf 13758734477)) (node (lf 105015911276699) (lf 8412724198492798189612) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457348688) (lf 9150612001129799385178) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309867)) (node (node (lf 1261025489527668744) (lf 981890282352754752) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 125907840311491) (lf 8634103147273783115830) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608659657) (lf 828753600028393480) (lf 128108608659657) (lf 128108608659657)) (lf 3490145)) (node (node (lf 1876131) (lf 864791188308672552) (lf 1876131) (lf 1876131)) (node (lf 128657491845314) (lf 954875284074168384) (lf 128657491845314) (lf 128657491845314)) (node (lf 131957436268774) (lf 882806691967041556) (lf 131957436268774) (lf 131957436268774)) (lf 112161729118215)) (node (node (lf 35737416622125) (lf 1080992560946429992) (lf 35737416622125) (lf 35737416622125)) (node (lf 990909030104334484) (lf 8855464086054305038408) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 15973728446) (lf 1044942876830105638) (lf 15973728446) (lf 15973728446)) (lf 1053936877918584856)))) (node (node (node (node (lf 1597573) (lf 1026922976333217816) (lf 1597573) (lf 1597573)) (node (lf 1466515) (lf 8412553061706957799468) (lf 1466515) (lf 1466515)) (node (lf 136354475966664) (lf 1117012568046501978) (lf 136354475966664) (lf 136354475966664)) (node (lf 3293449) (lf 1044942877501194288) (lf 3293449) (lf 3293449))) (node (node (lf 1543675923) (lf 125354795368488) (lf 1543675923) (lf 1543675923)) (node (lf 12953575611) (lf 8855274924974350483510) (lf 12953575611) (lf 12953575611)) (node (lf 15369789635) (lf 127552476635144) (lf 15369789635) (lf 15369789635)) (lf 3375425)) (node (node (lf 121506840682645) (lf 126457528680550) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027736542807803314182) (lf 8412616119798322495546) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407546245323) (lf 1044943974328483848) (lf 131407546245323) (lf 131407546245323)) (lf 3309935)) (node (node (lf 162730472685576) (lf 900825483422728232) (lf 162730472685576) (lf 162730472685576)) (node (lf 7449747535) (lf 9150566950839874437184) (lf 7449747535) (lf 7449747535)) (node (lf 1007735) (lf 891813891356016662) (lf 1007735) (lf 1007735)) (lf 131955086458891))) (node (node (node (lf 1155205) (lf 1008916274136809496) (lf 1155205) (lf 1155205)) (node (lf 11437512784544503578662) (lf 7822320301741961707564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999919527894007962) (lf 8265123246295321624660) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162391) (lf 7674737355146901635140) (lf 3162391) (lf 3162391))) (node (node (lf 46730922074117) (lf 1080958479038808108) (lf 46730922074117) (lf 46730922074117)) (node (lf 106115624206496) (lf 8412616117599299239990) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906676963) (lf 6124985639985762959368) (lf 15906676963) (lf 15906676963)) (lf 3408201)) (node (node (lf 6375858207) (lf 1117012564825276506) (lf 6375858207) (lf 6375858207)) (node (lf 128106595147973) (lf 8855392020763685584954) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194605) (lf 7674512144379207122956) (lf 7584194605) (lf 7584194605)) (lf 3408249)) (node (node (lf 128654404575394) (lf 116561923440680) (lf 128654404575394) (lf 128654404575394)) (node (lf 132505178579145) (lf 954875284611039304) (lf 132505178579145) (lf 132505178579145)) (node (lf 958565) (lf 8191210137324945391642) (lf 958565) (lf 958565)) (lf 105563585773592))) (node (node (node (lf 13422895236) (lf 1026937269984591896) (lf 13422895236) (lf 13422895236)) (node (lf 16711622839) (lf 8043735273822407524396) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034767) (lf 8855473099850629562452) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162407) (lf 1071984269562069086) (lf 3162407) (lf 3162407))) (node (node (lf 84022336846697872777953286) (lf 112162669559866) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235375299) (lf 8634031089679745056822) (lf 15235375299) (lf 15235375299)) (node (lf 128108608413863) (lf 5903651732698609958920) (lf 128108608413863) (lf 128108608413863)) (lf 3359067)) (node (node (lf 2886000675) (lf 837764092583575592) (lf 2886000675) (lf 2886000675)) (node (lf 58829979607107) (lf 8855491099955487916090) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856929839) (lf 1071984264059142156) (lf 62129856929839) (lf 62129856929839)) (lf 2684551175)) (node (node (lf 1062946280693907596) (lf 1053962166686400552) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728659) (lf 8412697192288196706376) (lf 1728659) (lf 1728659)) (node (lf 1007709) (lf 7305703377987562766374) (lf 1007709) (lf 1007709)) (lf 123151745089560))) (node (node (node (lf 253963) (lf 1080989262411497496) (lf 253963) (lf 253963)) (node (lf 104466155454618) (lf 9150593961442522431532) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101321425) (lf 9150666044325327929434) (lf 15101321425) (lf 15101321425)) (lf 3457325)) (node (node (lf 10404224882845061103626) (lf 1053947876390813760) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 125908377215173) (lf 8855491097756464660534) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803301) (lf 1044926382142177288) (lf 136905372803301) (lf 136905372803301)) (lf 3424613)) (node (node (lf 1876101) (lf 1026920777309929512) (lf 1876101) (lf 1876101)) (node (lf 130305886871749) (lf 1035940077366984768) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657386792662171728) (lf 1044949472692011028) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 1053936877918584839)) (node (node (lf 62126769446957) (lf 7084369473998944649260) (lf 62126769446957) (lf 62126769446957)) (node (lf 1827015) (lf 9150620998433449492552) (lf 1827015) (lf 1827015)) (node (lf 3195139) (lf 828759099868315690) (lf 3195139) (lf 3195139)) (lf 900819985864507416))))) (node (node (node (node (node (lf 286725) (lf 1026920777309929496) (lf 286725) (lf 286725)) (node (lf 132504104607917) (lf 8412535047308448284716) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966907031) (lf 1008922878454530132) (lf 14966907031) (lf 14966907031)) (node (lf 3326211) (lf 1044942877098541098) (lf 3326211) (lf 3326211))) (node (node (lf 1319053) (lf 1117021358502264856) (lf 1319053) (lf 1319053)) (node (lf 4362575917) (lf 8855491092258906521644) (lf 4362575917) (lf 4362575917)) (node (lf 6913040483) (lf 8855473106447699329120) (lf 6913040483) (lf 6913040483)) (lf 3408183)) (node (node (lf 120409073885339) (lf 981894680399265864) (lf 120409073885339) (lf 120409073885339)) (node (lf 125907840311429) (lf 8043645209526441345082) (lf 125907840311429) (lf 125907840311429)) (node (lf 1080992019110461640) (lf 7231916385199915925512) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408231)) (node (node (lf 88858040197222780681601030) (lf 864793387331960872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793800333) (lf 8265096213702441074752) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192107217) (lf 6493974572352735019030) (lf 132507192107217) (lf 132507192107217)) (lf 1035933474257109003))) (node (node (node (lf 1089541) (lf 900825483422728216) (lf 1089541) (lf 1089541)) (node (lf 12550824083) (lf 7379562415175108132908) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961242) (lf 1117015866581385312) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326221) (lf 936853188446388286) (lf 3326221) (lf 3326221))) (node (node (lf 10403094675) (lf 819749700650844204) (lf 10403094675) (lf 10403094675)) (node (lf 35738356162593) (lf 8043645207327418089526) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442819) (lf 882796794684669990) (lf 15772442819) (lf 15772442819)) (lf 3522881)) (node (node (lf 990878240020267148) (lf 1008922875233304660) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503794375) (lf 981896881435787322) (lf 15503794375) (lf 15503794375)) (node (lf 129207851638955) (lf 5534689831825006821388) (lf 129207851638955) (lf 129207851638955)) (lf 3457393)) (node (node (lf 32438613270563) (lf 1026926274868150312) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449731143) (lf 9150593972437638709312) (lf 7449731143) (lf 7449731143)) (node (lf 1007699) (lf 1044942875756363798) (lf 1007699) (lf 1007699)) (lf 1026943867054456839))) (node (node (node (lf 73735) (lf 1117002666804314136) (lf 73735) (lf 73735)) (node (lf 105015777091751) (lf 8633977040986658373676) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305051) (lf 9150566961834990714964) (lf 15101305051) (lf 15101305051)) (node (lf 3326231) (lf 1044957172494745668) (lf 3326231) (lf 3326231))) (node (node (lf 10537312403) (lf 112162401124406) (lf 10537312403) (lf 10537312403)) (node (lf 5033746499) (lf 981896881167351862) (lf 5033746499) (lf 5033746499)) (node (lf 1062977070778040516) (lf 1044916486537379848) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3178833)) (node (node (lf 53330676293657) (lf 1117015863360159840) (lf 53330676293657) (lf 53330676293657)) (node (lf 128106595147913) (lf 8855419042361449857082) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726061) (lf 1044923083875680268) (lf 15906726061) (lf 15906726061)) (lf 3539321)) (node (node (lf 33538393350187) (lf 128656551526440) (lf 33538393350187) (lf 33538393350187)) (node (lf 16174948553) (lf 1053954476413370440) (lf 16174948553) (lf 16174948553)) (node (lf 2039929) (lf 1044931881311010848) (lf 2039929) (lf 2039929)) (lf 125354795368472))) (node (node (node (lf 1155085) (lf 1008926169741606936) (lf 1155085) (lf 1155085)) (node (lf 34638710399003) (lf 8855392013067104190508) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101321435) (lf 8486511200076538052698) (lf 15101321435) (lf 15101321435)) (lf 3375401)) (node (node (lf 12215050386) (lf 1035930179346415674) (lf 12215050386) (lf 12215050386)) (node (lf 55531042021381) (lf 9150566945342316298294) (lf 55531042021381) (lf 55531042021381)) (node (lf 1071984270166999238) (lf 828750301493461000) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3162463)) (node (node (lf 11476983971) (lf 981879282806915112) (lf 11476983971) (lf 11476983971)) (node (lf 129206375243971) (lf 8043681241621995257920) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503521126143666798638) (lf 6125039689778361270292) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 105557411430411)) (node (node (lf 3154468903) (lf 1080987063388209192) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 8412724213885960978504) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020074998952721350716) (lf 909828290939273254) (lf 14020074998952721350716) (lf 14020074998952721350716)) (lf 819749693805658136)))) (node (node (node (node (lf 548875) (lf 1116992771199516696) (lf 548875) (lf 548875)) (node (lf 1466419) (lf 9150404810258172526636) (lf 1466419) (lf 1466419)) (node (lf 2040021) (lf 1080980472492589140) (lf 2040021) (lf 2040021)) (node (lf 3514795) (lf 855785096081817648) (lf 3514795) (lf 3514795))) (node (node (lf 1450121) (lf 102265050841128) (lf 1450121) (lf 1450121)) (node (lf 35738356244527) (lf 7379535399074901999670) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181492323) (lf 9150666047623862812768) (lf 7181492323) (lf 7181492323)) (lf 3391803)) (node (node (lf 119859250954395) (lf 1053952274437324872) (lf 119859250954395) (lf 119859250954395)) (node (lf 8412634141899923931268) (lf 8633941019886220738618) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 882806691161735176) (lf 1925227) (lf 1925227)) (lf 3359083)) (node (node (lf 12215181474) (lf 981886979388424232) (lf 12215181474) (lf 12215181474)) (node (lf 8707800064226900869260) (lf 8855392024062220468288) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789224625) (lf 1044926383081701398) (lf 132506789224625) (lf 132506789224625)) (lf 1026930672914726923))) (node (node (node (lf 1409392645) (lf 1026926274868150296) (lf 1409392645) (lf 1409392645)) (node (lf 1515669) (lf 8265006130714777223212) (lf 1515669) (lf 1515669)) (node (lf 122610245066907) (lf 1117018065604640868) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 1071964475802632260) (lf 3260687) (lf 3260687))) (node (node (lf 12013723795) (lf 112161730035756) (lf 12013723795) (lf 12013723795)) (node (lf 1441187619047604256) (lf 8633941017687197483062) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 59930162520133) (lf 127555160940592) (lf 59930162520133) (lf 59930162520133)) (lf 3293509)) (node (node (lf 4228128799) (lf 1080980469271363668) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453701) (lf 1053954475473846330) (lf 44535120453701) (lf 44535120453701)) (node (lf 1062978719843958954) (lf 6272559594774731063308) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3359091)) (node (node (lf 90068884478223274941366282) (lf 1116998268757737512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843434569) (lf 9150611986836148224064) (lf 62127843434569) (lf 62127843434569)) (node (lf 679987) (lf 6493974574551758274586) (lf 679987) (lf 679987)) (lf 1035953265466703883))) (node (node (node (lf 1122313) (lf 125358016593944) (lf 1122313) (lf 1122313)) (node (lf 105015642841239) (lf 981896880496263212) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305037) (lf 8855446078252865290324) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 8781560015069509140550) (lf 3244315) (lf 3244315))) (node (node (lf 117108525670533) (lf 1026920781068402742) (lf 117108525670533) (lf 117108525670533)) (node (lf 13624713411) (lf 1053954475205410870) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219110) (lf 6272568599774962565128) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3293521)) (node (node (lf 10625756967207516225560) (lf 1117018062383415396) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 13490495625) (lf 8634085135074296856634) (lf 13490495625) (lf 13490495625)) (node (lf 15906676941) (lf 7305703363693911605260) (lf 15906676941) (lf 15906676941)) (lf 3391869)) (node (node (lf 11068532865973856059404) (lf 1008922871206674472) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6107603027) (lf 8265096218100487585864) (lf 6107603027) (lf 6107603027)) (node (lf 25233924212) (lf 127555698163744) (lf 25233924212) (lf 25233924212)) (lf 136349911810072))) (node (node (node (lf 147337511018506) (lf 1026943867054456856) (lf 147337511018506) (lf 147337511018506)) (node (lf 94905178124558541550600218) (lf 8634058105779951190060) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 8486529214475047567450) (lf 1843297) (lf 1843297)) (lf 3522857)) (node (node (lf 18143619751945) (lf 900825489059938368) (lf 18143619751945) (lf 18143619751945)) (node (lf 117111478853827) (lf 8855446061760190873654) (lf 117111478853827) (lf 117111478853827)) (node (lf 1071983720075411622) (lf 8781370829800298774536) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375457)) (node (node (lf 15235113123) (lf 1053936877918584872) (lf 15235113123) (lf 15235113123)) (node (lf 128656552321218) (lf 8633977051981774651456) (lf 128656552321218) (lf 128656552321218)) (node (lf 16175194347) (lf 828753600833699860) (lf 16175194347) (lf 16175194347)) (lf 819749693805658123)) (node (node (lf 7449600047) (lf 1117018059967332392) (lf 7449600047) (lf 7449600047)) (node (lf 14832804037) (lf 9150593976835685220424) (lf 14832804037) (lf 14832804037)) (node (lf 1949918) (lf 1071957877524906022) (lf 1949918) (lf 1949918)) (lf 954857684640038936)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954865381221548056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1499315) (lf 7822257251347178405932) (lf 1499315) (lf 1499315)) (node (lf 15101239497) (lf 1035947774753685594) (lf 15101239497) (lf 15101239497)) (node (lf 3211529) (lf 127555698294832) (lf 3211529) (lf 3211529))) (node (node (lf 1712305) (lf 116558702215208) (lf 1712305) (lf 1712305)) (node (lf 34638576148527) (lf 8412553067204515938358) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181459491) (lf 9150666049822886068324) (lf 7181459491) (lf 7181459491)) (lf 3326269)) (node (node (lf 121506840682651) (lf 119860458913882) (lf 121506840682651) (lf 121506840682651)) (node (lf 56630151028807) (lf 7822320309438543102010) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288176133265261609034) (lf 1071957875511640072) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539307)) (node (node (lf 126456052375714) (lf 1053944574500093992) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436465227) (lf 8486484164185122619456) (lf 5436465227) (lf 5436465227)) (node (lf 1085498367650955440) (lf 1044931880639922198) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 125358016593931))) (node (node (node (lf 1122437) (lf 1116998268757737496) (lf 1122437) (lf 1122437)) (node (lf 34638307581975) (lf 8855301941074556616748) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867162) (lf 1080992567120494698) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195157) (lf 127557308973136) (lf 3195157) (lf 3195157))) (node (node (lf 7748434236364146507923) (lf 1026915283510263852) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691323553) (lf 7822320307239519846454) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603345246266892356) (lf 6124949611188743929864) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3260743)) (node (node (lf 6375596059) (lf 1035947771532460122) (lf 6375596059) (lf 6375596059)) (node (lf 1477224663142137864) (lf 8265096210403906191418) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7315742821) (lf 7231790286609372577804) (lf 7315742821) (lf 7315742821)) (lf 3539315)) (node (node (lf 129205167038635) (lf 1008916274136809512) (lf 129205167038635) (lf 129205167038635)) (node (lf 1513271052884099144) (lf 8855491103254022799424) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1728691) (lf 1044926383350136858) (lf 1728691) (lf 1728691)) (lf 94568469331992))) (node (node (node (lf 9740205143286557491204) (lf 136353133035544) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 828762948696850582) (lf 1053954474534322220) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832738461) (lf 8855464092651374805076) (lf 14832738461) (lf 14832738461)) (node (lf 3211553) (lf 8191291228506517274698) (lf 3211553) (lf 3211553))) (node (node (lf 1237015) (lf 1116992773615976502) (lf 1237015) (lf 1237015)) (node (lf 14161600707) (lf 8265096208204882935862) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643239) (lf 7453160220494521352200) (lf 128108608643239) (lf 128108608643239)) (lf 3473749)) (node (node (lf 15101075617) (lf 1117021360918298730) (lf 15101075617) (lf 15101075617)) (node (lf 8560226109437932765320) (lf 8855464078357723643962) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1957999) (lf 7674737324360576057356) (lf 1957999) (lf 1957999)) (lf 3506557)) (node (node (lf 15906218155) (lf 1117009263874179112) (lf 15906218155) (lf 15906218155)) (node (lf 14295916691) (lf 8855392028460266979400) (lf 14295916691) (lf 14295916691)) (node (lf 1007707) (lf 828755801064947750) (lf 1007707) (lf 1007707)) (lf 105557411561496))) (node (node (node (lf 112710479093893) (lf 1117015860944044056) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015911211163) (lf 8486511174787770613804) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457348640) (lf 8634112174264247173210) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3375405)) (node (node (lf 1269787) (lf 1008911880117026880) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 8855464076158700388406) (lf 125908377182403) (lf 125908377182403)) (node (lf 136905372803303) (lf 7231871349203642138632) (lf 136905372803303) (lf 136905372803303)) (lf 3514795)) (node (node (lf 1417349) (lf 112162400288808) (lf 1417349) (lf 1417349)) (node (lf 114912724082885) (lf 981896881838440512) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 936849887495585812) (lf 1974385) (lf 1974385)) (lf 112161729118219)) (node (node (lf 62125695688745) (lf 1117021358502264872) (lf 62125695688745) (lf 62125695688745)) (node (lf 1827027) (lf 9150611991234194735176) (lf 1827027) (lf 1827027)) (node (lf 15973728446) (lf 1044943976341749798) (lf 15973728446) (lf 15973728446)) (lf 1080958476085461016)))) (node (node (node (node (lf 1335443) (lf 1035930175722176536) (lf 1335443) (lf 1335443)) (node (lf 12550856883) (lf 8486340038001930223660) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 1026943874033811552) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 7453376415266868084784) (lf 3326217) (lf 3326217))) (node (node (lf 1812111379) (lf 126454307012648) (lf 1812111379) (lf 1812111379)) (node (lf 12953575607) (lf 9150422830154240180278) (lf 12953575607) (lf 12953575607)) (node (lf 15369789603) (lf 666609718516678668) (lf 15369789603) (lf 15369789603)) (lf 3408193)) (node (node (lf 121506572181645) (lf 128656551936106) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736546106405347334) (lf 8633977048683239768122) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407546245291) (lf 1044946173351772168) (lf 131407546245291) (lf 131407546245291)) (lf 3342703)) (node (node (lf 162730942472200) (lf 112163071459368) (lf 162730942472200) (lf 162730942472200)) (node (lf 5302214727) (lf 8412724209487914467392) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 936849887629803542) (lf 974947) (lf 974947)) (lf 136353133035527))) (node (node (node (lf 13221601413) (lf 1026930672914726936) (lf 13221601413) (lf 13221601413)) (node (lf 11437512784544503578646) (lf 8043681230626878980140) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810525) (lf 8412697198885266473044) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 1044943978355015748) (lf 3211543) (lf 3211543))) (node (node (lf 1243006692703223812) (lf 1116987276057837612) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 106115221553312) (lf 8633977046484216512566) (lf 106115221553312) (lf 106115221553312)) (node (lf 15369789637) (lf 6493920521460625080328) (lf 15369789637) (lf 15369789637)) (lf 3162443)) (node (node (lf 1318945) (lf 1026943870812586080) (lf 1318945) (lf 1318945)) (node (lf 110514274869385) (lf 9150539925943575281722) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693613) (lf 8191020978444014092300) (lf 7315693613) (lf 7315693613)) (lf 3424633)) (node (node (lf 128655344107691) (lf 119860458373160) (lf 128655344107691) (lf 128655344107691)) (node (lf 14027432137) (lf 981896882375311432) (lf 14027432137) (lf 14027432137)) (node (lf 958549) (lf 6494001599448057430048) (lf 958549) (lf 958549)) (lf 109961632350232))) (node (node (node (lf 106507) (lf 1035944469373550616) (lf 106507) (lf 106507)) (node (lf 136902151184567) (lf 8265096202707324796972) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034719) (lf 8855491114249139077204) (lf 53332690034719) (lf 53332690034719)) (lf 3227943)) (node (node (lf 10256524826167014998022) (lf 954865386053599290) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8338874188302428700867) (lf 8855392018564662329398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 6125012661583527231496) (lf 131407143526599) (lf 131407143526599)) (lf 3391835)) (node (node (lf 1368227) (lf 864785690750451752) (lf 1368227) (lf 1368227)) (node (lf 12175256455500754599946) (lf 9150639005135377612858) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856897103) (lf 6124994653782087483412) (lf 62129856897103) (lf 62129856897103)) (lf 2684551179)) (node (node (lf 3288719403) (lf 1080983764853276712) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 8486484168583169130568) (lf 14698569923) (lf 14698569923)) (node (lf 1007677) (lf 1044931881713664038) (lf 1007677) (lf 1007677)) (lf 125351036780568))) (node (node (node (lf 647199) (lf 1117018059967332376) (lf 647199) (lf 647199)) (node (lf 104466155389082) (lf 8634103141776224976940) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101321377) (lf 8486529217773582450784) (lf 15101321377) (lf 15101321377)) (lf 3522861)) (node (node (lf 10404368998033136959498) (lf 1080969474155085888) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111478853765) (lf 9150666024534118629430) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789388489) (lf 8781397851398063046664) (lf 132506789388489) (lf 132506789388489)) (lf 3457381)) (node (node (lf 125355869618308) (lf 1035927976698888232) (lf 125355869618308) (lf 125355869618308)) (node (lf 121510062301381) (lf 1053954475876499520) (lf 121510062301381) (lf 121510062301381)) (node (lf 1657386792662171696) (lf 7010456384819777716246) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 1053936877918584843)) (node (node (lf 62126769446953) (lf 7379517379178834346028) (lf 62126769446953) (lf 62126769446953)) (node (lf 1826967) (lf 8855491107652069310536) (lf 1826967) (lf 1826967)) (node (lf 3227907) (lf 7305703380186586021930) (lf 3227907) (lf 3227907)) (lf 112162400288792))))))
set_option maxRecDepth 524288 in
private def p31715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc66026831886430134190431f809a0c7a0c5c04b03150626025818881c7012407140df8092037a070c04901c1037602480dc86bf01941af436380ca0d8a035c05f00d501be02f806e87db16fc1f643eb8b7e0faa0d8c063036109ae2ec826a8853175c21444278bae109a38dc5d71ce909c62ec827084df1764137426d8bb209b21f4c5bf07d11c661438e60896f16f425b44b18b7a12c2259c5bd09651c263a087088d131d04344466b8e8219aa37ec7410df91bde3a8874c8cf31d4433c45ff8e7217fa31cc7390c7118a63a486288bf31d242fc46bf8e921c62354c7490d7d1a9e35486a68d2b1aa434a467f8d5219fa337c6a90cdd1bd637b86f48dcb1bdc37246d98dee1b6238ac7290e291c2e394870a8dff1ca437f46078eb6181a387c75b0e1d1c163ad87048d371a6c38f46ed8d361bb2368c69b0da11bae375871c8dd31c6c374465b8e36196a2fec74b0bf9179e3ac85e68e9f1d5c2f3474d8e9e179a39bc74d0bcd1cd63aa85e68e5f1d4c2f345b18e6e16c234bc7350b61181e39785b085131a5c14440178c0e005a301c603002d17fe2ff80168bfb17f400b45f98bf2005a78ec0471e393d4e2b78f51853a070a776c04b1dd93c7678e80549e9f129c012467d8e5219f27a6c17f1e5b153c2f54699826a012c11b8f2c85331a6414c4f4b87b210f27a4c54703b91b1634d86c49e8f1884325c7490c9519c60af817e8c5f19c40d840838c5e020a31dc71b0c753d161998f438af20eda7a0c6b10c293cfe02380650c0a3ce2776c1e71dd91b063a586c09e7b0cd41da406d805201b279cc397008e0b1c79c4f3b808e3ce6199831a9e6f1b1c1db46098c1201a2319c63301053cd61f9841c9e63011c07680de9e2b11c47984ef78c321b2a32cc0ed0cb118a631480829ddf3bbc0c446998d32020a398c7510e6216c2331c0ed0332078430e464588e20ee230ec0470c3a1bac33181870022001c77b461d808e18743228f148d3318bc38d86989dff020c77f814e9e6719043274f05802e020c78285fc8ceb1bac33a46ad8e721ab235dc69b0d75182630480828c5718ac0414f0784d2020c78380fc9d2b020c74a83b49e63020c1dc8e959d2a18a2797cf2705613c7678e81489e1b057c7864f2d81420372795c28703f20ac2347c7510d1d1966023812d0292037432086589e531b4434d86269e4f1b4c35045cb8b963c962f3873d0ea21d3a336c7290cd917362dd83cf08861732307c60f0db11b7e3a886de9e47155c274473f83fe0aa2369c7410e7d18c631880828d1b1d4436946138552184c3464f218492039a78fc1af0ce3020c78286709d5700dc755465f8e72197a78ec6590c331ce430c4f1b81da0522789c04901063c4c07146818eb61a32311c74b0c45080634082009d0b16c42f38e850e5d3c663a586709e1f055415f465d8256020c03586098c521d2431046058d76020c30486328bf7197433185fb0c0a185435c8f0e8c5b18b40414f0f9e1e016278bc083063618b435ac7390d693c5602a800501b93c4678880828c831ce43204f138c821ce43164f118c5e190c06e4f0f80120c6a31ec7490c793bf60248efc9dd301540418ee90c293c36123818e8ca31c6c3284f0b8e921972326c74b0c993c260b081c28d631d243584601810618b430086b506313c1e3268f058e9618aa781c65502953c060a480831dff3ba432a4efd81423bee041862d0c02190406f4ef9814a039a77bc0dd00aa3bd631e87490c293bce0a480bf0cae18de3a586369de3181433147118ea21c42777c663010618143184eed82ba061a775c0ad02211a0604186811dd31d243144ee782be063a772c15f03211c9e2bf860d8c1a1c9a345c333099918462b885f082d71844345416982d205ac2dc4ec188ae3b022e6c3eb0db21734307c60f0e893b8e03983949dc317042e44ecb9d961a32305c73f0c161a841544edf83e20aa2769c217046111e62f384791da61d3a76ec6f50c1e1a94155469d9d3e0092309c6130d3936fe0c28dbe9db707fc5404ed982c200f40bf4ed78d3a1a163ad86849dab1b4c769c7510de13b4622585ea9d9f061411e4ecd878a165236ac7410da9192630786488dbb1d6c36e4ecb8eb61cea399c5b10dc21d04399427f84fa09fc11281bc9d9316e4763c01f004212aa762c45700e6054c0924ec382de06f2760c1511d7f01cc0924ebd88a6153c181838a9d77172423a8eb98e7e1d043794eb7803200841864eb582c605841404eb385023ac60b081bc9d5f0a7413e4ead880e100c05b4eab86aa0172754c2d506d93a9e16a83748c871c6c3214ea5865613542dc4ea38a7616f425b8ea18bce1bf43a087529d3f058c74ec1650b711b9e3a486e69d37029406a4e99889e0e5274bc5530bd53a563a486c686730ce4749c2cd06553a461ed83dd1d193a3e2f382a90e9e1d4434f4e8d82fa05d40124e8b8aa63a2622b85ea9d0f10942f386dd1d0b1d6c3a64e8382ce06ea740c5bb0b9612cc73fc73d0df71d4437d4e7d8396179c33e87290ea939ee2a98e79889e17aa73bc5b7019a08c273ac441084d39ce05a810c9ce316cc0c784ea8b9f16ec2e74e6f8b76170c2e64e6d91fe0a1c45e4e6b87aa0f5c0124e698a7227d2733c53d03fa160a732c5d904220a34141826a9cc7059c0cb4e6183fa14f40e54e5f830a066a2e4c5bb0b91) (ReplayFast.packedGroup 6 0x145a858c55300f20772857c2f106020092856c53f050e07e40e850ab8a0e174a854ccf51bc60cc46f250a78e0619bc0cd5095a12a174a852c4b321471bf439250a1830a37b284fc4fb0ba542766c98dd9046e383a84dce051aaa072470b509989ea131a84bc0b907d5425620a8506a127121c2de8e84a12315d42f7508f858e3c12846c5b70461402e8058476a0ef0a1483b508b8aae17d2844c6d907d1421e2a485eaa10b115c1c850838dee420639e85cea0ff12842b98530a0fb40ec83dc55720f30a2c2f850778bb241a283ac7230afe41ce2ab85f0a0e317a40ee506f8dd618c2836c5bb207538060fd8e00a0d7170c834c5bb0b95419e1458f80a0cb0f3c1f5506387a610ea830c5e90249417e0148054a0bb116c213505b89a616e282cc7350c1a15f282bc5470bd5415638a86928e4f1c9c39a4fbd9f7a146281dc5d9050a40ea2c0c7350c1a1602829c489096541462ec903aa09f0aa4350904d8da6173a825c5c3047e1724824c16b0e8d183e30783eaa08f183439a4fc79f8e1cba822cfdf07d1410e2b78594a08316ec2e4873d207f1bec37b85a5096540f60b381909deb3bd406e503b8a7206ac39b868104d540e60b6816f0b7140de2dc816f05013e161668f84a06b132c18f503386de0dd42258feea06301941d08628a05f09dc0854d759aee0cd46ba502d83a640ae0b081baa05300847ff8e6b01a9409e29d8ff4a04b12247405023896e39fe73f85c8a0430a1c1554fc987b23f2280fc489096140760228f6ca03716ec80cce6f050e3c9280bc28703fa3a3a80ac57f202718343a14fa19f420c62808c5310a8a0db2121c095010e34f211dc23b0b46090a807c3fd05b217bc26f832a832f13940cb500d8a2a0d82805c6f50e9d4026014806aa00f02cc13a900588da0442801c0b302213bee0248efaa00301140124fff894616e27fec2050aa601d40ee4ffb84ee0a8a7fcc27703753fde22b807902513fd624384b29fe71c1437c4ff189fa174a7f7c3d9086d3fb6053810a9fd7097412a4fe984c20afa7f3c5410bd53f9616a832a9fc71bf438943158a921662185c30b003a0c527f0c7350c1a160a7efc6d90e9d3f7622084769eb3041c7ac4fdb8d1a1bec25885ab07d13f661e983f49faf13fc2634fd586060fd27e9c7350e2a146a168c5b3098e0114168830c9fa306dc1404fcf88960da421a4fcd889a3f227e5c6f108e93f2608384369d733ae42e44fc78daa0faa7e2c73d0b913f0e0a3847a9f83033c1fa4fbf893e12740124fbd8e1e1cda7ddc3eb07d202e41708129072a04fc1d5847a9f730f4c21a4fb7888e17aa7dac44f1cc136f62218dbc9f67054c1e484829e4f3c9c15547b38da639ba3d8c5430bd51ebe29985ea8f3306dc2954787887e17aa3b5c5e70b3a17220e7c1cf0ed617aa3c1c21904f51dae3b584570f311dee1038594839f073c3d9854b0f31073e29981cf0f3215142a787b10f5e01940318faa839f15dc0e787150f3214cc2a985450a9e1dec3d887af0baa16f439a8285050e1e0c3c3829d0e2f15d42f841cf8a66019402f80630bca1e642a985450a9e1dec3d887af0912146c38b867f039d3ec62e48faf8da61c4a7d6c6d30b913eae244851a9b7b0f3c2144da580961ae435a8ef10c5a00340c44d81889610ea34bc4cf0e161a5a6bfcd7f026636926bfcd811afe04ec6de4d81827204d409e8d809b4b04dc09a8da49f53188c359431b86363d0402c4fa7894214a27d2c0310c113e8e22881289f433d0402b4f9f815a042a7cec55307253e6e2178e729f3301140bf802301a20c4a78ec2a7025e3c727cbc3d9088e119c21a4f9582fe086c1184f93806201a231bc5430c6d3d3e085810f016a10d272bc3ff0be51d061a887409c9b12a47a74e4b9c9a0e6c1d28e4a9c9b395c1cc8e4c9f23137c2dc4f8f895616e27c6c4550bd53e2e16c82d70b713e2635d83189e0f018c0f48f068c5f018c0f482690c5d3e1e169830c9f0b0cf41954f83873618a27c0c46b0be53dfe2a2852e9daf3b5c1544f7d8fc23dee2a28e889ef3126c2634f77856609241514f758a8215bc2964f7388a617aa7b8c54b0bd503f6134813501f93dbe2a58e888caf0b0c18c414b829601ac31186569edb0b4c1884f6b849e16e231bc49b0a5d030631b80c09def3bdc1da4f69897616e27b3c34f00b93d9611485b883b7076c2f54f63859a0c327b0c023061d3d7631486330c2a1aec7ae4f5f9d3e05fa7aec0591eb7002418c4f038c523c0a79bc6291e6d3cce06f8f3301fd159e37585669eb308641404f57857e0a8a7aac26501f93cfe30c80588eb71d6c073474d84921d3279dc2c306353cc601780689ddf0b3419e83109ceb1b1c1da4e618a8a17aa3adc0af04611d662a78e888eaf05ac2d847558bce1a9c15542d385a60b442dc4753826e18a23a8c5d104c51d3679080af05020a8a3a5c46b0bdd1d26330864301c51d062e8850a8c13017c304473980963bba394c39f1e7d17ee02685fa8c8b0e6c322471f825a3cc2331c12d0cc51c761cc8f3a80db017c0364059808e016202ac04700a9015e023805680b7011c02d451b8baa146a28cc5d50a31145e2ea8516884b175c21244b58b7a12d207ec06101f9061e0258186835f018c0d740ff80c203fa080c06102010c76026831c8637013418d406980be01a21b0c06506c1)) (q (ReplayFast.packedGroup 6 0x484e2a49212a48f14dc6044ad595aa110456b524594ba110452f477b8a9a1dea492c9250882249a921c13f1e4d182e30585c89cff14dc73f901ea48314fc37b523f85ca48f6844901ea4770b948609089a1121c0291cc451021a0a02399c5c50e653b8e22b8ee2a46f110c60a523585ca2f1a919c443088a31a2499c443088a24ca918c6fd0d4148be0228310a45b0f3c822522b850e1d3a914c443088a304a913c5391461489612f8252a4471c1439d4e81890e170474052218e7a3b8276fc28b1dbd487e3538f2aa08b16fc822521d89ee174a90dc3bd09f2164290cc5bd0b95485e2ab8516a42b00f403d51b7889a46da909c4fd0b21483e29b920ea42330ac29f8a56a41f14e45294919922a111448c520d8a6e30ba905c2dd0955482614585f4a40f0f840848436a40b0a842f94fdf9fbe0fb2901c2d506dd47961e791e4a4031754244853723ff3a8425950cd8baa122429b90cca3fb0b6c1ba4eb99d7211da7e0c453060a3f028fdc28d1e4d1a9635282b0a3f314ec84151f79f76173a8fac01f022147ce1d9857c85f30be489251f19cde2bf28f7c3db00493cbe79785c89f5714dc7d551ed875644928f5c2a10bed3eee22b873d0e8a1a3437a8fbaa3d308242ca51e7875615f28f2c5d5091e170489951e38db21c02859c2dd059e131a7d8c5c11f6242ca8f0c2f92131477e056810ca3bb1bd423d51db853a17ca8ecd0e506e9451e2799146a3af1c8c2be4609809a18228eac025044e474e1ee85b8a3a30f740728408a39f3f6c39e46ef8dba1bba8e6cb51204e2d32793cf271cdd472e3478e64a3933f8c25951c78a6a325a811c2e520453f4e2de8fd2a38b02cc01251c382ce070a7e9c5d50a6e12247e951c1993614ec64a4f1f83be3c7a86ec45121b93c1e09a8f068c5f04d431750f180be43c27a2c39d1e8938fe1d58e3ea29b012c8a650ed826e43b2860c537218140d61d39034a31f01148c7512588ae44928dfc537203d42ce29a90b29f9311347e451bd815a039a8bbc4d722ed3b0e2918ec2a3770dc41b783d3059e0fd28dcc4cb063546de08384370b6e0a028dac277057946ce0f882bca363055485f51af89e60ff427351ad853e17c28d5c53f1fe946a629f819d1fea1bec33451a782be064a8d2c6292347003c18c51a18a7612c2808d0110a55404e2c190130b9d467e2db8256a33b086413e45fb85860c7218dc31b0bf5466e2368feea333465c8cc853b1855466661b91978a6a14dc6164e3f866638fa8cac49909cd464e14081d31d65464617289b0a147428c2bf442f816a10ba8c7c1d3098646360b0817ea3170e7430451898b720b4c8c3c4a5004946162229040a3071364195518182ce06f21bfc4c3008a05fc0eb914b0bd60dfc1e5517f815a3c828bec545094e0d9c294517b88a244d28bcc02b00a945de2d9917582d206428b9c061014204cc78250fb899643ea8b8c457025145be22983f4a2db0b9468d516b8a9e39e2060c0c101bd45a622183cf07d1052e017814aa2cf17442865165825a3bea8b1c2331ff53cce2118f328183030431f46a58dea1a921bdc37d06f617aa8b0c09d01bd457e15a8f80a2bb07f414382b09c7f38fc19a8e50a2b7115420e515988960e428abc02f00d503fe01980fea2ab131c2d983f4a2a710748a8c453229f0f441fa514d80be0784319514b890217aa8a4c2370cc5451e24c84c6a28b1d0c2e744618c661bb42305143835639928a0c19903c244fe3148efb0c2a001402a513d82ba1ce289dc65f03113d1e0838f46a273110c83251379b9a0ccc6e551358a9a17aa899c5c92263181c39d512f8d6e1ad4321862d0016037a896c4890a6e12ca32ec0610cb944ae24384b0a2533dcc20e512780523ba26cdcd9b01da3722715c3311c553f561e884531fa944962a9807907290d7e163835e9dfb04cc77e5123889217aa890c54b0a820dba88fce291a214476222847686370054003831aa23714fc25b5119840e0afa06cc0db01b23c12714c333066a38a288bc6150d620c6288ac25f0ba5444e1998d22a22309842e94d898aa217aa6b5c0e919a5358e6b580ed01de358a6b5cd6b01d636223a4c7490315443e1f885eaa21b113408381229acb03b40778d64a2170dfc2f550f5a1ea33b2884c29d0579441e22685eaa20b005419051038b7e40ea880c49909d53f2e85b8fcaa1ff186c35b83330632002402b50fd8a4a149c27345fb8bf606227a3c21f04f903fe09b842300d63d1c07f50fb83da062279fc3b51e7e1b2a7b3c0391ecd43e635686c2a1ef137477250f59b8e06646e150f3859e0db207fc09f01fd43c60f2862c885f10bc08850ef82d2063a876c423020143ae09980a101c543a6024813b0c61439e15a827aa1cb0f6c16e85b8a0df04e40714f33826602840748f329e3f013426580650a2a057439c8f1f03f641bc2b250e3828e438679385cea1bf055c1e18482a1bb04947d180a70221436e7b58408a1b3148486bc2dd06dd43561ec90d38b46167c21b843501ee0d6413690550a2d43461e190cf82a642fa866c7350e2a145a371c7150dc5432e39e86fb09614326244848f1851431e2b885eea18b0f442dc50c3806a0172860c2e5203d42fe2288482a17b0a7c2f950bb87b210d485ccfe5081142de29d8445216b0b947ed43e78b560f9c258509989324262859c559091e) (ReplayFast.packedGroup 6 0x115c2e883f725b208c473b85f306220464145838d075615f4391872d0df61a9c829931914c106960d285570bde475c22d833718ae2f5c4318adf14ce275462e8053030a46a219bc55917a6298c42f8c4118a60ecc1438147088216f423c41a5834a17942208bcd188a216497e91f2834b08340d28c5710c6299c98289d4834b06942de8caf25ce29820d2c1a5076616042be87ef0e56051c8ee41a5907628f490f89b281b3105424f86bd1d1214cc2a590a501b220cc5d58bb713562dbc17290b700a60ecc19b40d9882a127c35e8e890a66152c852844525fe069406c81a98d7a3a2424f8445043214cc22b85d1046202e4066811902fe008c74f8311079a4c0c8ec83ab071903662e986bd1d12152c106849f0a6610548528445251a4adc97f810301ce03dc2e89321034a06a470085ef23ae116c06c8559172e2db45d482e5180906965d68b71034a2e6a8ebc5ef07ee0ff487784ec9c0306a42ab80d8835311145168a27146206961e7923e81b3111422b80d916d64c2c41789a707660f3c02981fb260601cc68580b9011a04a206cc4451c02018c0d481a501b2418e1d98785a16e475a06cc48916ce209c5508785133a0f3c83181fb247a0d6c1ae8d9705ce0362700c4890a321c4c37e90c11c022672990c277037a40e41fb85f2a14b2d945c48b8f14562e341d9848925ce42942c1531f880613ba98ec1ff1b8d4c269388c4326114c560ff8a86a60f123c2e2855925d7061426752cd88ae0efc96652dd81a204a2966c0730719418e6de86e30a2d1af697986bc980b4b3438d484b88aa041c83146bd893e4bac35e92b118291af6975884b2562306219bc6bd066d212e97584150baa4c5498385bd093e483c96e85e5087e4ac410c8bbf109626fc6028a4f00a607e4068819f0cd619ea983cb75263a2dda96ed30725ba4c7622480d1020e4a4298ac5d525d6127c22285bd241e4ac496e52eb893e4c5461585bd093e4c54220841f25d54c6614390210552051c0fc87dea62b127c20a9315241e4c6298dc4410bae29844e8921f10b94c6622085d7081e4c1a98bc2d3061d4c562df920f262e0f3c2df8441247e4c5298bc4410bae213c5bd89c3243e294a98ac4410bae2d8c989ca3b1072487c4d8520fa41e4842975d21125d54c464f5921f10f54c2e22285bf26154c3e2cc808f06ad4c362de9200a5d730642eb92eaa61721a44ed8a6d243e2e52984cc55171a2994430930513a54c1e4248b75149a26f460493058b7a487a981c3eb0dae1a3430686f10afa4c0697a8474a5ff0864759522b8baa14e491550838b76420a97ec60d0d454bee2df844521054be61458782a5ef0a740de8782a5c74b8c0e551af893246ba97ac557257d0a662dd82870dee1c8c34f81fd20d23cac7f0857f1d1e170c097839d0aba0a62979c29d25e33ac43c1501383fe404a977d04d0dc14bb639b8e8f0dba0a2c8ce85f301ee4172436c86d0b7e311252eca5d08e94bae52b89c716fe487c42952e998be2a1c5db888513ea16fc90f52e783fa07ec4d052e585164b8e0d08782a5c307fc513449f843205f40ba849f25b24a5a96fce910b7116060fe82870b014b764df8a4f1096487c5bb486d94e2277c4368b9b243f0a1c0a3921f0bcd4b6e0fd857ea5b30f6c2dc52d783f6404a96ac4990b724b4e1ed8e8c8e4f07f439352d184ba3b4a967c6dd084d37d66fa8f6719f94b3637086d522d1297637a872a90b3216495a8c4503fa2972965c1fd0afd4b262e283cf0d2d1c863828720a58b07f496252c782be13aa962c1fb13494b0e24c92c09faf15247eb45f98bf21aac17452b7a4c24adc93b52c1864e139a95fc45b0bdd4ad60a382b0a45348a495a52bd83fa0ac295dc45b218d1c6e1e7871aa573175c2ea8c68a56f0a8410f92050be23b0c20285b8a56b301c2208c04a56712642dc449f893e127494b52b188da3f22957c2870e5d310e2eb85d5188544c68988ee0a55b170c2e08adaa55707ec7f052a983f6072a953c445088631b2952c1f905514a8e63683cf18a14a86222844317254a7e112827aa53b11046234ee3812a3b8a262d14f08aa13142f5514f88aa03448a7529b891e156428c5299844a09f294bc225004a4a56081925e844b08941138024a5270a7415d52918246021c093528f8bae175463d528d8bae17545cc476b8e8e1daa563c441158d4a2e1ba8392a51307f4154427f853a09fa930c21f0542498412c51eb843e47ac150928784f63b0c2dc5285844a127c2dc526da4da14e429a8a58a4e749cc29c853515154a0e61c853914b54a060898eb2a4ff14e429a8a0ca4fb054415e527b8a6a14e453d51e18a9e478233dc67b0d420aa4158828b027e09ec09481a100ce073293cc21f054209f293bc21f054209ea916c5d7245949d634f82b0a4e7326c29e8a88a4e311142208c42a4df00941129188a4db49b461b4ea388823a8a936c53d14ad47c68f8853d0a7629fa8f8cc930a7e2a1a792cc93150e47c429f8f24a4d7039c2045269929614fc45d5267983a11046135265894a16e2931c947088224f2930d18104f5497e0de8280a4bb2ba42208ae4a4b7152c7b952598882226292bc8f5088223da92ac21f2189494e17083f4a4a3152424c84f1098d493e29b8539116d489e29b9226a49b11241e9804500820fd2925c1f91d1d492662491ab14bd))) (q (q (ReplayFast.packedGroup 6 0x2f4c8ce80f717260a1c53e8c6924663f2a53ec783034214fc636844324523dbc53e8c6a98db12241438783034214fc2de87370e1e41cc28c4b938f0606848ce80f725622e8c5c98443079e310e621908097a70a8429f92b125722f4c14382a1051614fc2de8c6d206e3dbc914928ca06f31ac221921098db0a1c29f81fd18da110c57185c30c1531b62de8e8e97a72e8c81b8aa88dc74bcc3714a7d97a61c62371c077170e47248f18a5f189a09fc95892b90dc61e0c0d08c071ede313c0fe8bd303951b8e5c392b105160a8456b85c30dc648a47b78c4f03fa182a371c2a115ae170c90c427fa56201dc95c80d9191a314463692a3254e14dc371827f01b23234244853714fa16f45d3919d0f0603dc0d08865850e48ac39b86e50e1e109c43285188dc701dc06c8c512562036414e8ba70516323429b92a714fa4ae42de8c27202e3dbc647407780ee1b8a845c57120a7164c04b859080ef086403b829d23b617c4553c3f7250d01de03b849f25e22a9c829905d150e3dbc52b505d8a6e311a829c2a104321114958853b188e29bc50585c31cde3eb439e8eb30dc242dc7ed80f71b7a291c170905d14ad3c9637f9144954f0a8422292b10b7a14fc553905321160a1c8c285d720323c947b78acea30b31e47b78c18a1172edc83acf6f16fd414e29f85d520a60a1c97d5053954e14fc15090250b862ac47b78aa2954f14fc15092b1154e414c14392fb0b3a4612829c2a1043211149588b99155e170c2e48fad1d661cf437080f71fb642dc6de8b7f05c241745b74aa78a7e086422285d525f60a1c55383cf247e48f41708eb3204a414c07b85c30df22a8455186dd1b7a41761ac92cc954f14fc2ea92fb050e2a9c81bc5c3204901de03b92f09f970f3c3a785f30dca417203bc0d900ee3f2c5458f6f14b53f2e06c80770ff201dc06c82a11472051c4b98577043207fc106826304624a046e2407781b214fc14592b1251e11142de908b00ee0a1c9004077a56211145ce903700ee298e29f85bd1f96480203bc53f088a0f3c91f8b7304324a542ab8559176a0c9c4d781fb20a61be438186fb0dba19bc391819b0b0606041d584ef170616cc25284a308ae298c01280f700ee0bec83a8dbca1172ee41438e8f03f227da81bcbbb1ede2e0a7e5cfcb1cbe1c8a371d2f30dc64ac48f1849f2612311e81b85ce98871b7c38884271882219622d908a8dc703649588c47088231845348c4323c616f413f8b9110ca487c4eb427f843209fc14e91db01ee17c43c1845b0aae4a1c0d083cd18821b8c2134f1d83323c72973c3c70b2d478e29f853714c9475e143902514f140de39e8e5f8df6414a431c263046119ae381866f1cbd16368f191be81b34bcc2c680d9093e19ac60f467b84ba40da335c0d9093e16345cf8a75190214e422b8f71190607f45cb8c6523ae312422b8f71190607f4143821901a2106c4378be70cf627843358862a3af0a1c29c85d50b7e110c1e792ec90c7014c0cf458d893e163420791d701b231344318f6f1845218e8eb80d9174629e429f85bd19162e5c95c923310c5475e8eb8b97081e127c2c680d914a2301c91485370baa16f420a92e70e6a1bfc8608bc0a5cf0a1c5bc523b864e13b28ebc49f0b1a103c22b8f71172e036497491d725ce297c22183cf24754b9e29b930d08862e1c9738c4ea3af03645cb84571ee2103c24f858d25d217948e483cf23ae48ee91d84151481428e29b81ff2146414a8ebc0d908ae3dc424f858d23ae0a1c5d292c5134a14dc82987030cde067c029841516d14ba629b8b9314d631ac14392e783fa4af682992b58e061bec353872305524a5e83d857ea52b007c94a528d9d1e07e44e05211850e3a3c80b81f913cd47ce03b9170972f0f640838b96a3e31bf481351dd83f2273a8ebc82d050e1fc28e4ca5f050e2e1a8d4c5331d124842852c0f702451bce37e86f28b1b0864130840f25fe08c420a85d3020e0464066811302360afc2f580970b1a05fc2aa8023062247641c6507586b20e32831c25d243940de0688230a03f01043384ed59daa45a22c0c1fd0b0211c41584fcb891215fc0e391c9188139de0fe82872569380637b869f257931768f885350a7214dc5404c45888a4912620c4890a312f4e4369052972f0864531d03724bd29162ea8ea1203d21b633f870281b34bcc06c46bd888a110461f4337888a11045e640d9881e03620d4c28703fa399c0d2d2fd0551036695880d9082a1af4744854b0a66127c0d285bf088a06a4522886d25d20f3c531923f066d298e52488451377487c4dd4a458bae175463c433790fa2a0490f89ec8353069435e8e890a96083406c92ff082a14cc95b849f03520cda431c28710b307f423cd0170dee0a2c83a4337888a16fc990878305160cdc23c90170fdf175c2ea8c7088f325ac52187f300a607fc0a38d0b011a371a19bc4450b7e0cdc0fe8cb1202d0cde22283370aae17bc8eb845b08f21cae1d98fca88f3291c2ac8a44866f418c3f68961028e07fc2bf92fd055d069606c86bd1d12152c299849f1886069462b8c4510c6299c4ea85bd0882487a0d2c4150d7a3a242a5849f256e14cc06c8c432612069428383370bde08642e883f7046216e474f80cd09464a5a19bc4150d7a3a242a5849f256e14cc06c8c4326120694283821925fe155c8ec84d30b72) (ReplayFast.packedGroup 6 0x8c29dac00f002a1ce29d9c3a9073a11d29c8c54327214ec61d4856aa75f01240258240a75b0da46c053ab888e11a421b53a98892466a9d3c4a3065213aa9d2c0d11da54e8e8de8408a1af16cc86b843a8cf7085c33d53a184b63b4a9cfc4890dfe12ca9cec045265138662368e18a737100c81c539982d2064a9cbc39f058e0c629cac1bf037605bc29453938276038a6b0c0ef01da35829c8c49b0a553b7e76f8594a71f15bc2c9538d8ade14aa3c2c3b30a761e129c5c4a10f314e26292836ea70f44d403b40a3814602741f55385842208f2721c3311c854e0e1ec846d08114e0629f85caa6ff03ac0748ceca6fb33d42658d108c1f183c2e4537b84220a3411e53798a6e1bec7fa534383fe365a91dc6cb07691e662a38798a3d7152417e9098a1ff0e6487f4e4b88b6392a8f1c54126853e7603c8f9ca25f14dc8f14c41889a47aa499c5371881249649989249ac7111c6b15029889a48ea1bfc02320510d2e1a5837e9e230124788438f809244ba1c6c38f0bd20e329bbc335005a015a330c6610c36015400381889f4303b487f83330c861c7c00980051f414dd60308efca6e700dc34e52418b7a490281fc5bd207d42fe23590bea6d311ac2415365a6ca4dcc2359368a6c3111c9b05369a6d2120a75bc0431d6e03529b9c3c3159d4dc634d856aa6df07fc747536d8ae213c49b5c0970b254da62278acea6cf04fc870536582a6234a156c28703fa0ab29b1c09305714d862348482807300e402e535f8a564d7674184eea6b7039412b435f88460d7a9acc22123a54d5e14682a8a6ab127417b84c6a45b110c916535381de03a4668535182aa3e8a9a7cbbd088a2f029a6c3d307ae04429a5c02502064a629a4c3db05bd4c260be9308a68f4bcc0944fff842e3ffa6b5c1ab0395358e2338fee9983358c6738d6b198146261e89188a68b0bdc1ea83f4a68715b429553418a722dfa99fcc11088a309a8fad1f503754cf608180c7024d4cee5158445145d4ce6222847aa66f11145ba523b820a48ea99ac3d90b714cce02284c6a66300c4035532f82c20702996c21904614cae1429068a6530b3c0125327939e06146254e4b8742392a992c2db06d94b4e99091d325a54a9614392a4a6472ee40d58b12a643085c2dc531b86ca0e2a89bd13719cd4c6622683e1020a0dbc21d53099d1a088c9845311844216e2985c2230b714c260638230a60b1c3c28c5303859a088a97fc1471e55444e2a492f70381396e72a91131cb54bee1fb8e9ea3cb08442dd91e4a5ef06ec29752f3818e0092111c21b043a0092110c22104454bb61fd85b89c330f649444223844600926f8ce191a3206646f8514180964502974c28d05063c9a967cd151c2e4b360cc8deca5730f7411185b8a10b01e484252b78b6e094a951c043061a085c1695295815202ac2dc528d9b2608dc6ec4f9d88ae3e72944c44d08694a067b785eb089a0db2930c15d0c5d43760a9807121b948ee1f08436a4570ecc5df521980e20772908c3df06dd48061728a44a0330f3c2219018a3d7041c21d51e38912145a81bc29d04f540968128077188711ac621502580ee11448129036a3af46142bf51c9a0f60aa28d4c5bd23f1461e1508f80a30b155c3a5508188d6431a839c29d1f0140de2aa85ea9f93119c7e4458d8b1a45a2812c07708d6434280cd2cf0e6d3f2e43681d09f6701dc792c4510bd53afe13082ba9b7b30742218c1098db0b945e54c6985ca2efa621c4511f6530fe2ac8a6297a71024193841c972703444314ae3a50e17da03bc21900ed2a262218ae294fb082c15f49ef8b72219625191868fdf041c13e47a98b8616822fac45b0be91e9e17983f48e370f441fa840d0dcb011418786e3804605fa2e5cf250965036622289cc80ef01dc2e580d88b4314dc81240d98b42034411880d904c5172e97b829d02c209ea2d0d26107a20ffc8f5458189f248ea289c45b06b2109224fc6790d3d0a661ed8ffe84ff14fc29b8a8880ef127c03b827f0a263124979849f13c2127c53a8c810baa14e42c08c6508862e7c3d487a704ca0a646418f6f183d16065cf8287020e113493c919d15d20a2c793813f1d7e307a289d2f304fe01dc24f85130b02127c95b8219140e39bc39e86df256229b475980f70e36294c7b78c5d15024bc45188a071cde1d1c353828b12d607fc8098471055d160613f849f00ee144c22285bb093e16045d591a925621fbc9884581888a16ec24f85d50a72160414386e3054249e493b80f7020e06842e5930b0b3e168443246e38b76175429c82870e6a19f480c8acb1ede2bdc38c92e5202d160606c849f256e4ac45ca82191556170c22283cf0b921cf434683eb0172218a289cb8914c2144c35e8c09020e49e456c8e6f0e8e1a9c143919d1ede0a2c9448c568a272e245308c550baa14e42898c3f0b764c6a289c5bb020e49e480c8ad884ff01dc06c849f18b24bcc24f80d91506325429c85d5190a11142df8baf050e48ac37b86e50d3e4ac463a83cf04fe46743c180f7034236f438d8865185e144c7b78581192d09fe143828b1d1e07e44f74077a5e61b8c13f8077256229f453c8a6b0a6e110c1e78b93140a0a8493c927701ee06846214b9384fe01dc53e8a2f14f214dc9588a6b0dc64ae42e184430b7a172439e91d70ded29f6371827f256201dc95c85bd0a7e)) (q (ReplayFast.packedGroup 6 0x350c2928d3b0a1e07ac69a94a904ee34a413280810136108c87686530d8a0d8aa54cd2d03c234c40f58d3503ce34bc0f68d43003e070c0dd8523040a4ae415154a78a4616e2374c6e908c940ce29090329e2b04c478a54a5873a528e04b8d3c8e3b350426d8ee481c304e4076871d2946185431e80e0a947015c1998d391a8245dca1b471d827201240018009000a037432386411dca1aec264871d1a7213946a1839d03de18b2a50c19900b10e3e1c78318a93f51ec696500581664012a4ec5ed1a69526e1fe8d38a9330d0c6a0549788e2118aa4ac32f0cad52461d294911a71524e321871ea9230ea41d08d431a760b548c1548f8506184aa46d03903855146a288d34a91713740c8548986aa3502a43c3a71a8551a6a348190a90b100469c5483874e0ea469c948187fa34faa3fc00f1a5e0c84264903ca8fb08cc0c7547b89ba3502a3cc1e3012e34c2a3bc397058a0d82a3acf8b065551ce09c8049046e1d243168f130cbe00440c54749801600343a454719d4a3502a37c5ed1a7d519e04b8d3d07320e6ca338d38a8db03b4a35c0e71a4d398ea288e6328d3136c6a05467880e34fa78ac39b1e2951967868d32868f0d1c6a054638a1e070aa30c0110311517e09781e30c5107a603181e90c5951761a08d40a8b70b4c80054599a66092c69354578d6a4e5aa2ac333011a32d2a29c24b1a6551461238d32a27b018c89e544f84665136697944b9ff634a2a24c3ff1a4d15960cc8cb50aca3504a238eab1969511e0f68199066646e2a22c3990acb024469e420183c2012c39c86310402056c0ae86eb038a34bc2b28ff90376143c139925ea8870ffc69f54418bda350aa1fc4cb05860e9c190447f88fe102219ec33d230550f60388128a8671754a19543b9da650e602080d489a33b8491184d0a86f0fe42dc44d1890e1342a1ac1e31e6d50ce2eb85d9168950c66cd8d0e81c303b4070542f89de14226a8c01d0655352e022831280273bec1c78013063132ee6a88d4b197510ae215810ea85750ac3da542d888a225aa15c89b028e2242a14cd73198e06646b854278166042aa12c53f1d1d508e14188daa84309845b146a5828e1a9423b541f850e22b2a0ec333065e346aa0dc5bb1d1d41461418211051a4142a0cc285035607f43094ecb9cde3b2c732541784b60a7c12a521b8a96486a866c5bd21994c166b581ab260a19da80bc53d202d50563408e64a827452c2cc508f873e423a67fc25d0ba533c6678851519fd50461f9831090cf1284433540f8a9e131aa06c8e3088a237a6c0c02107be042c6c0540b926211144a35409888a24a294fc8e10882238a94cd29903664a7a94cc02502124a628dad1b503b9501e2ea853520d1501623685eea8074cb402093eea80314ec2bf53ff86b244ba386c16b0e194ff6102927c8d5700ec43842eb8d560baa9fdc6b10d554fe609c9160a7ef05849ce4a458a6e29129fac3c70b314fce27484ef064e14329f8c547094214aa9f7c1b7037205fa975c5c525d54fb62a0856f20a5484e27e854926d6484a859d0b306dd4fae12e8ff0a7cf0984949c29d25254f8e13c8f9b250d4a4e9b19292a73712849afc5730a554a2e14683078bb20a0c747403b80760c1a791cf2309dd21b6896886d0e313c8e7738217109b0fdc2dc47c5a52a0092183c7c51d12213201dc84d0aa61fc42a28873007621d4791830710de1f740fd912d0e0619fc6b5881b00ee1f126b5c2851ad53d86130820c849b16e4277816982d20932433c57309cd216e00d8f60849b09340c7403ba6be4e6c17088670942129425185b3218e0c1c43784f9107a0b94426885b0a96114c8b7846d251600ec9f0c0cb00494e6e43384a110e60c1c43791bf0dfe1d0c9cd85cf10ed219e4338877273713dc9afd35f2115219e433935f8a962132433c30710de15c482e8873271a431c43393b926b30ff427748678c224e344338571218e0a849af91c5a73606ea433c84d0a9a15c44334f23860e21bc299853f0a6e14ec3f8884d10e621d42b9886784123b32183c49926da21d49f0884d0a9e131c17a830710ce14f429a87f110e605cc9eb8573272200949ac93b890cf1f749f0936d10ea3c8c43b85d310ce4f9c9f54867a6da21d47918877235e155c2bf884d27c212642a784c70606216c18382f505c21c8c346916910ce112c1ec919b0b723a7c8e24f23a6da21d49f084990b9e1d0c336860d27c6066c2bf81811e454fae130882ca7d305e410653e783fe1f728d7d1af0bdd4f8627984f527c244a442653e585064d5a9f1c1fb02f21fc29f0c54f10994f7e9ac8024a6db15c4278854926da16429eec29f27b74d8c15d53d98ae617ba9ebc57309d14f561ec9324a70b06149c24bb194662ec40d58b0ca7a7011c024804d19a93336099812b19990536238814ca7a3011c0ef8082a79f16f4746894ea1f30b141b090f905d1478e25091e2a79b029c0558436a79711541fa456d8ada3e9a8dcc3a723714f260978632a78f17140c2937a8c27399414686129a9706646a553c58332198218bc04d062e18a2050c0a101bd35f66be83331af54f0e81c81ba9dff078c77f53c18052015a9dfc53d0a76290a9ddc01927754ef601080190a8a150c1875353842209b26b0cd6126a632fa9ddc021061d25064a087c9028e23ea9dcc167031d4ede10b825b0082) (ReplayFast.packedGroup 6 0x3c4c0f4947e83df04040f78d2c82034afc0808d31026a08040498d2a826b02c46948021003e04d2100c1011a62020c693813b0102026c77d80ed0363023c65a4101803204040cbccb529120172080c0831a4e04ec03f8d39016234a40408021003e066406f84cb1a863504080813580c601946978d3b0a4a070c08483748203020c6938081027634cc04d8efb1e2603b411982371a5634d415a875081bf36949da8320816302c40418d2700c201fc69c8081011e024c04b8cb51a5634f407683991df902c60418d27026602040308049020218cc376862b1e3204d469680df1a6608dc69a82330162350c2f68d3f032e34bc09a8d2d02ba020c69380b11a8604cc040802108ca118c20f84231a760dd41b6850f0a3a06c413282a3056a34ac2f5847106f234f20cbc0831a4e02c46a180df026a34b411b8d350bda34fc099808100c2012408086330dda0084232841f084634ec29283748203020c69381351a5a037c11b8d350162350c03f8d39074a51ba06fcd31026a34b403f8d390106349c06f8399288a090c65a86631a5502c603f8d39074e04d469684cb0106349c09980610092020431886331de21aec0808d310aca02c2080c0831a4e04d469681971a6608dc69a807f1a720e9c099808100c2012431986bb0c621bac315864d0402132c04d802105660a8c132856b0202143c20f808f196a025c69e83751e7234ea0cbc07f032e34e2100c07f1a720e9c0418d2702660184040809b04663c4a09ac2010406007c09a80de840701fc69c83a70e3a350a100cd4109b607bc03f8d391a86065e1d380df8106349c03081330136020478940af816602d4a34407f832e32d416484c904d208cc0418d27010200841658d2d046e34d4699807f025a04cc06d8d2b1a520ad405980b51ff6024c6978d3102ba06640c48f0b0c2a02bc02d407f8106349c13482cb1a5a34cc11b8d3500fe0b24264823300920204010801901be34c415982a3044a350426a84d90b72350c05a8d2900c218c4375856b0a1e464a06fc0831a4e09a469982371a6a065c65a82c90992020404d819904020ad469580ed0cc2190c06f42018592080426f80831a4e09a411b8d350466008400c801f06bd0806040807f059213240cb8cb5033244f469780831a4e09a411b8d350466350c6a083470402080c03082a528950d1e16484d51a86008400c801f0aee15e469e834107ba47549e181c30e96151c2f583cb06f23e9a101c2010406003489d8682859751ec1644197868e006402e407f803201fc65a834500b901fe16482690466020c69380210032007c165807f01da520c6998d2b1a86065c26f8d2d046e34d415a835fa3aa0a8a165c2c91a82137426c8d2d1a8606641ce94a31a6101fe03f82c90992020c69380810136037c3218661293d0b260109499065509a61348d3d0592024465a42c9859234c4134802129320f7419580831a4e026c1fe8d3f0276038c32182cb01da090c69542cb8992020c6938081278a34b4a3484e50166350c69483a926e90b26a518269a9020084a4c832b09920f740418d270102026c09d839b1e2601843a48d291a5a02cca34423983325284003818683df007ca3e41358466064a058d10521f502be1969470810752140418d3b026a350c11c81ef1a5a012c0568d2900c202c4040802109960e9c1348d2b025618c41ff86eb0592143c2b54083826a350c11c81ef1a5a012c0568d2900c2020404d801f074602bc69c84cb04d234ac09580830c620ffc89e86510dd634fc69790ed28c615aa134c08d048651548dc8cb4815f04d46a183a303de34b402580ad1a52018405780811d5a34fc09b82ca826b04d469a81ef1a5a012c0568d2900c202c40578081004217b42dc8d3f026e09a469d83a10597108c3748082847302c405780211a8208e469c83431d4908e609a8d3503de34b402580ad1a520184040809b004208e46a184cb0aca0e9c698808f0126025c65a8d2b1a7a04ac69980830c621ca47bb86510dd634ec1328101083e15ac28783748473008405680af016207bc6968d4120b608e409a8d35009634a403080810b7217b469f81370c661b141af8d3b04d314841644135826a02c40578363004204d40568d2903de34b402580af016208e4145809b003e09a4a548f071a5d09a6025850f0b72148c13442c986ea0dbc225843684d349846974239847234fc1d08d3b206616e211cc4071a720e6469e8239073e34ea11cc239078a15bc1b742398aea08d629085b8826b350c0568d29026a07bc696804b00c2020464f8ca104d252ac318862d1de21ad42008d39099650fc81a83211a6e0cb400a82cb05921ce40c58239046a00e46998607196a1cec02985c91a82174444142699a8602b46948135051607bc696804b00c202c405780810136008400f85b9094252a4697815d04d219cc0d885151a7652ac04186510202107c1ba54ab815e02b41d483a71a7e3ab469c467380c2020404d86731e3219443158101074e0e8c20f8d391d4e34eaa54c27d038507bea2981eea8d3138c2dc546384ca518aa28c4d71a8107be00f818e8103020400f818f010251a46a181ef28a151a6040801f28d1194e27085b88103008400c8d2d03d607840f38d351a6234bca54822504ee02048c94363a0b63502040cd2d03d634d40f68d4328de34b40f38d2f03da)))) (q (q (q (ReplayFast.packedGroup 6 0x2c696807f0012349c0d88cb51a7a090c04b8d2b0cc634c203fc0111a7201f61cd94808023002469381b107320e9c1d28d3d048600366a180811a7d002e0af81911a8243dc26d94871a71001e005800728ca34b2003c0110012349c0d88cb500fe01f40768d2b0486003430a82031a6e001c3328ef10d76020c03180651a5e4fdc69d4083836232d40048d2701da34ac12190e91a7e0ff469c83331eb607ba003c0110012349c0d88cb500fa03b46958243001a18541018d37008a001c0058d33056a061c11987511a81001e0d88cb5040634dc03f815b000e00940f782cd1a71003600581b1196a0024693807d1a6603b469582b50022011c03f8f0b001a18a406d8133030e3bb4694815b1a5e40bc7fc811703ae17aa006c06300c200346978d2922c6061a03ec00b0012349c0d88cb500fa0a9406e861b0106196c695812d1e35037600881b1196a015406f800301b9020e15a8d3280fb020c69880110016002469381b1196a01f406e813b025a34fc6958243040234e4a23944081bf0024693812d1a56090c09d8d3f036232d402d9455293503760418d310012349c0d89141196901f60048d27036232d4031806100fa34bc69491630c39020e008800b0012349c0d88cb5012634ac096861d1a6608cc159808300c60184a2640838012349c0498d2b025a06c465a8047227d004600580091a4e06c465a8047033234c46a08d33012e024c1598d3d1a5603b409680830c52185400880051df5020e0048d27012634ac09681b1196a03b40318061289e020a008c1b1196a01fc9bb80571a6e0ccc26180451a723bbc2e88f85059a098c11091888017002469381b1196a011c69a8139001634c404b80931a7a34ac07681671a5a08dc06e8d408017002c0d88cb50022066406f815f1a5900460d88cb5008e00246938d35027204d4316865f0c82059c696823702020044837416780163b9a00ac1b1196a00b400a4135801634d40048d2700fe018c0328003001a34bc69d8161273a34dc06f80150c2a3c2c0808ee71a59040611b818681bf06c465a8199031e34b200ac1b1196a01fc1018055048607a2005cd3500fe005469680df00c601946978d3b02ce002c9ce8d368017037c0058003046600246938139036232d40808d31012e024c69e8d2b066a03b477a80568203037c0318d2f001608cc0048d27036232d408082431a560a9c32c410182021ac46a08167207a522c09a4101836232d419a86c71a8240f426d8f431a85037e0048d27027206c465a80470c5218b432a86b50202037c69b8d4121ee3b9409acd390992065a080c0091a4e04e40d88cb51a7a090c04b8d2b1a620a9c78d40df80fe34cc122815f28b5037604186290c5a3c4430a865f000a00449bb8057031634dc19984c91f0a34e2041c0971a7a002469381b1196a018c0058d2f01ba463c3218d370c364dda00ac0090302085c12c4009836232d4023807f0012025c0498d3d1a56020c3588135002a51b40808d331a5a09242008d351a7204bc0f58333234900561648d2d01be04d40418009012634ac0d88cb5008e34cc1248d35025e07ac3148063002a34ba09ad467001100560d88cb51a82002404b8d3d231e34dc9bb861f0da2005206fc07f01cd020e36380158012024c69580971a7a06c465a840107fe34e469f8333073211c41da4009a90a34c41648d2d03c206c465a8199001218543588f0b01be04d40418189002a0c7209ac0090c2a1ac406f8d31059234b40f081b1196a0664785807f1a7a0e6418c8015030e08cc07340df8012185469882c91a5a07840d88cb5066634f404183ff026a34fa004c07f01ce34c41648d2d0466510c0f081b1196a06641d280df026234ac121945503de08e40048f890cc9037e0d88cb5008e037c0418d3d066609a2164c07f28a6039a134cf5d000607ba09ac3a50d6206c465a8047063e0c84199800f048604d4314423589860d342834203805a0cd402c420188020ff4693813b1a7d036e119807f01b651aa041c4cb0106350a0f7c33300b107a6a368d2a83633aac6a0419787320cbc79d4135826234aa080c0ed28b1038669982330496091c1228d2701c234d2041c091196a025c6988d410b1234cc04a871d1a5a06640f081010992136469c83510ba21434041831b0662130c69b4083810634fc0409448820335042c487411a6502ce166833c816304c48184083874a34e41a094908103025c6958cb51a62020438e8d2c81034524a4e407f804201fc69c80b11a5202cc05a8081074e0e941cf8d431a7e34ec218823506e902060418d270102026c0d88d43026a040469e8243012234ac65a80ed22c9040608081971a55040603f8d3928aa06c46a181011a7e07a40468cb50106349c0408049026a07bc7ae41e983d234b40cb8d2b011a024c65a81991a61065e03f8d390106349c00c8fa1032d06c603f8d390106349c1008d31012e34f41018d2b1f4206c2101c201012634c2100c07f1a7207a469684cb0106349c040856501be04b4695808d012a32d4a238d3c83df04e4a4e41e9816234a405a80210032007c0c7819128a24c42080c01f020234b4a3e81011a5a07a40418d27027602c469480b50166020404d8f1300c601946978d3b04ee470c29385b883d334d403f8d390136020c69381ef2726191c35d8641020234b409d80490102) (ReplayFast.packedGroup 6 0x4c409d8d8a8c7701240258d8e806b00d43e24115803e38b207ec231043a3b4c07380fd010e35dc6a9802f01fa367c04e863b038a045231dc0fd0c76024c70a463ba65a40ac6a980fd1c0607246bb802f1b3e027408ac0690c4a18e405f808d031103f66bb8d9f1b9a03a407e8ed3022a354c0448e15010a344c88f87b4822b03a404e802f017e18e4312806a81fb03f4118821d265a045430dc1210252113408840fd811a03f208ad32d1aee022404380851c2a3734689802b01de3b4c11885b721de37a478e8f571c4d015601580ef00a903f689d8d771a2600ac769932d1b3e062404e811501fa02fc6dd86350c7a3b9c6f486990546389a08acd770056027405f86390c4a04540358d5281fb08c410e8ed31aee039c6cf809d01fa36ec08a8d53005e02fc31a863b0c7a186c0468d1322424fe471340fd81fa023468940fd9aee0274769802b017e18d431d863d0c96186c8908e270d3203f46f493b91c05448615b9120a27708c47699127843a039a890ce1522f2447e0cc8ee71bd118b603181df0c59445e2da84e884ff09fc54185391929441623485f29daf0a3476b93c6a1f713e484550f78ae63e9a876c8a503fe2562874c5b50b66039405b50df8a762caa230c04509863bba211c06108460e8423050a5816e2192268c5c109a1423e14693529adb35b49bf8d8aa10b509c764810aa0df23cc22288f6a0cb270c29d89c8a0ab21bc29b8872a06b217429b8860872b02441ca43c187821662819c14711c52bf657b853715f921ee43d887d0a6e221243dc53b0a6a21ea818c84f0a762152817d3bb07e93bee77d8942a04b1efc47781471211408e86c84349f3f42ec1ff8f9f1fdd40662b79404a02b16dca4650118ae64042806c53d259532862508ca09d5b3dec7564fdf85ba40ca6c0c3651b0135ae29c8d6a9f9f018c9e84fcb895a40927e3c39929293ee62a98ed09db3075476c47a788a61e9a7d0c4a127ad3de601480589eef15049c64f65889e437a7aec4491f713d6e2a18f788adb15042b6434b82c20d2a7a1d12125013cee222923e8ed716ec3b54f398a6e48f278fc04922e51d368bf874c9e3714f496b4f19888e48e2789c3a71e3d3c46225931a988b11bc6224433886647f2785c2cd05ae0fd234ec0410d39028609980a09e0f09dc08891f5014e50f277ec5251d6138c688f8e309df71f2c0a388fc9deb473c2e74ef188a63a5a776c44d270d3b8e2a68f8c9d5b3a2c03b4ea188da466c2f9917f21753a6637b83b30de24c0482c4e83890e124c2fc4e6382a20afa6e8c5c5270936961058da38a9213fc9fa4d438a7e350675091aa9a7f3b9c8804d3d8af2374269dc14722391cae222872a9a7316fc7e34d37a02a1722213c3cf20ca109c05c90a49a6b121c9754d3387a649347af4d3188d217ba697c4f3222934b629e92a89a5737446d180ed1a2d34a602f8047224d349e29b853f146932d647c853b11fd32862b98fa70a62151c7414c9f8b7a16fc5e84961a7aa16e246cc4a1094a070a3a4c04328211d0672b82548e7345d412b471f887e3dc238ecdc11b1a03b467a470d83fe385a377c3d507ae3a32376c54f1ee507a614f81e88dd3085c96946838532009211cc5f10a560a2c11c46738bb20844398466583fe2582331c46d07b23f3a330c0810b664eb2079c049008e03ca32fc20b057919661a883ca8ca30e647d0464d8a6e4802318c63111560a0c4544631850e0a1446c45658b7e3f7a003c3a3000d007e2b289c28037006c00f80d48c3f033406388648c3b010c7b64565a32226f2293c56f2359139615185f289bb2c6c0a38b0083df07bc1cc911689b701948474465808e06640f08ee888c706ac09e40ab815647ba21bd3850e1a4baa218c51920aa09aa20fc0a70219101e7b285d2877711dc377842486e748ac60d43638a76408a1afc02303750d1e27b908a8683341470a83351c210cf600f801902fd0ce601b805c863b3f2c259431b85ba0dca182c54b1cf10b2e27e8541008a3de2164c56f0be10aee2a682070b3109a6182916e848703940124239834209aa078c5cf01e219243a24201864e44020f6c0531a2906960d2857e83d3096c9ed41e781260aea0d8c1fd055a4bf42bf418b87763a620c4cd9f1aee03ac6894187840e0ae20b3d115244a09548bb92ec827b14d494d41358ab215f2080c55727210386081828103aa048206fc2e1096d0376063929081b7151c0db852e8107009425481b901030da47bf407f804a39ac17993ca80fb3b8c04a939d07210056953929d18a100462df9018801b154c842400b8a7a1564247930480130e6c09e8628800f0b148064005800a001c69681e103da07ac0f38d311a8634d46978d411a660acc2c581d30419001e0038d2b000a06c465a94651a6a51e469e80e11dcd001e00280931a62078c69a81df1a5e07946a181e11cc634b2002c007002234e4004800500fa090a004c0811a6206c465a8199001634b2002c0070362020404c800d1a7634ac0088d390012349c65a800b1a5a001430a863d1e1651747f284c928c21c7a006c0091a4e06c41d183a100190016695800b1a5a002469381b1196a03b404080991a6201fc00380111a72015400a80051a6e0ce426494932789002e00580068103001c0088d39012e529469e8d43072e34ec16a8d410686460a03fc0070466)) (q (ReplayFast.packedGroup 6 0x26d40ca8bdf061631a40c28ca68b53175c2ea8be1099e2f8c2a081811e1a16a42ce86d30d1217245f285f1068e0a2c15089b517be3b3c55c4ccd8bae17545f084cf17c63c645b385df05520a2c16447998bae17545f084cf27da2f8a267c5d71e322d9c0c084cf0bae17545f087991e19133e2eb8f0d030217c414585770c162f6c78c8b670bb6177c15486a30c1a160c1b98ead120d06062eb8f1916ce17545f08f0d0aae15cc2b78bdf17c606041508ccc830306042eb85d517c23c342918782830317cc2eb85d517c215bc5f1857317be155c78c8b671e1a16742d28f57036e28fc80687250e12133c0c08f290b72101412c8ccc9e53175c7948f0c9eaf175c2ea8be10ade2f8c2b98bdf0aae3c645b38f0d04f63ca610f8ccc8c17175c305841317c9333655c89b5075f176c2d281ff075e4baa305c5d71e322d9c2ea8be10b3a177c7948be30ade1504164828b199a07c43054f298bae3c645b385d517c23c342ce85df0b921d1c3538f290aae17c414582a90f3307c40fe8a3f0a8e06dc6dd87990a5a01d47a4c4a706d93ca62ce85d71e322d9c2ed8d3703fe26d278ccf0d0baa16742ed85d7053a3c64794846917c23d245f285f10592155c5f18d3702ae46ca794c5d71e523d245f285d517c22f6c78c845b1e1a0a742ee859d0bb617c4164855717c634dc2e481f10e8a0af437a813f08ed3d269f38f0c9e5311b478c4f1d8a824e3a78cd1db1e193c5e7f791bd21753c362ec85d5163e175c58c86630bb22c523b5c6a70ed53c1e7458a129dbb3b7423d4e87a36e3f340d982509cbf17cc2f7828b0aae09ac2d685189ca7175c7434e51819a4bca727c0971b7514c6250854726ba14c2724c5d9090e16ec77090690e7a1bec33983e522550a5e2ce85a70c1d060e1088183052e08f2722c219206d390e2248fd89c8313042f54e3f8ab2403271ec3990631389e0a08afe9c47170429a85591a6d387e2a88f248af73cbc23d82ab0af650d270ac283211d382e22184269c0f17b427747ef84321fba701c21909c937fe068908d279536e605c91389b67140c2e94daf8a6e397a09ac535026936b6250857309dd33762488e829883041c6d68fd119ba31026d6c5b704a206e414042798b7209e49e14d21850a22fa35cc6b91a42390c7284d578b6a16dc87784ea999701147ca4b61850a22b2390cbf32076290a375d3c30a5d1ae671f941d1a391ade2b991ae8c8f153c181845322a918fe05a929089cf061467a44e1830a33f2216d307075f1c842bf438f8ab60ebc2be435381ce42e20afc28d270a4124770413385420b22071cfe3225d035e33f8d6a8163048403b811080270b0c0cb93fb05d1001e0038338801f004c007838e815f10b4992403588e202c2003c03702be2d847738ee506aa08b41178345011e02bc06b82551b5a19c4042800703ba219c15091c2800f00dc0af834f16c202347738ee5045a08bc1a2808f015e035c6d68671038a1324119808506a60cb40eb85530a8e139c830837f006a00941b784e1013604cc00380e30c7e191c31186bb0ad2355c7c98e3c8ad30e9c18f40e3a1d6332c0714007873a001c18f86b70d72190c37590eb01c615a40968dae800f001c32390eb1b71001e362869b0ad237fc70d80071c3d15a61ce81e50af215a2099c0490266038c32386410d76380c6d9831f1c4618b47054e039ca617ec7224dad893234f25b0c15f03223b9c5b0815f04523c3401b8d8f1a7936660fc81ff151536562de85bf18b136461cb83b51e5201a26c7c4e10be13536031805f00ca35326c1c1ff03fa222a6a2ce6b07e92bfe1618afe9a7b4b649ef4b618462085c7734aff809a0e9c78b42eb8c520baa304cd911b3214546ca44338b7209461f083df0049092e69e8dc482572bfc5dd828d16c102be0578ee704a2092c01b8ee502be08c40528682815f3b9c77280af09f633fa057c34f010a00dc048808f1dce3b940958f0d048a3aac304815f015e0e346a289cb086602d434144338b72194c95984850b2e270c83285ca815f057c05782db0866360c8f086710aa6077216dc2db1ffd360e012836f016a12842dc4d458c123b9c095825b1d56091401b8ee501220214047834f02be0e3414c8025016a4ae432992b3090a12842cb91991a8a30ec2e58c2c9a8b35149a18b829a8b4d0c2e58b7a815f0c9405780248c133b9c0958245006e3b940af8683006e3b94773812b048a08bc95c85b3214904ae09584e79dce085c77380371dca09542738865014e08c2273c0371dce02340af85b9046202d4735803501aa0f7c08d8f0724ee0442095cee7006e3b940af812b042e194c05582308257380c77380371dca0d3c6c78671038a3b4c09584a31d56139a095cee501220214047808d02be00d426b8da71b56365c6a28d8b1b0636b46d4803102560e740f286089c073b9c01b8ee502be138c1928221006a08c2219d0fd230252a4219948d25320dd26d9c399073a0e5c7274db193f225cc0fe89ae87730e742bc83b88497092c7734cdd86d60892666c3c90b29332e0968db08953333466e812d199506d62a384a9036a14aa099c133025a36ca6ddc1b71e91367e78c84829a5303ac6944d8f89ea46526bbcfc71f523e4a3a9c0610ea502c61cb80b11ce909d613a94269aa7140c9f646999dc23ebc09e464b9c92381c28a8e408c7b) (ReplayFast.packedGroup 6 0x133210ac0830429084e0b48545042609c674489068427327c0b4821304e2124c29d8b710a76300c29f8a490bc60f3c2a285ad15820a445fd85730a8a128460182170b72143473c884510ce2fb4871840324110a4629d87910f26178c22185c11dc21d143a386f50d4e39e45f6884521c6051c69d829108ba15ea2d6c0831dda170c5fd85c90ae64fc439e81a12395124e22183cf193e05a410982710a8a020c24887350bce1bfc34a84930d5e2ff425090f70ae614ac1ac81a11ca6116c2fb828b04d616b42594ccd8a4e2dc2357c4430c0f020c841455f810647e2293c083099b110c8fc44938106110c2a282711f2a12461418e8911dd09c62a2808316322c845918443042b47e45808e892845084e5ee8bf716d6084c5f8854521ee0d6422183cf27b2116c977842484272f7458e828317ea2fdc22183cf0f1e1e3428780830b82085430785c920d21cf429e868d0dbe084c8b4855f006643e495f8424842b2fdc2e08b1d05062f74221878f0f1a143c04185570c8e14f4109c5c10506110c1e7860f0b921cf43a1868f0d1a1c2c8b48033042616b4249849105d23a0c357809f0cea09b4138828f035d084e39884cd042a084c16185f882d3327c0b48527199a3e4c5e38bbf162a2ef45e186071f8a2ad2303c3cf0c0e3ea45e246079e5212242e286069f8b097c9ee4fa989ee44427c9c56f0a82329c7ab90571f2611641308ece999b05a45df8b15177a2f0c5b18fa9199a2f1a7d7d1ab03f2035e06b87029f532c545b18283177e110c2b7854105920a2c6538f571f262f0410488390b2a051c1d58edc9f2b1cbc37e8ff49f270f248f44f57a72a4c949e14f4981723b4a653cf751e923dda293c169193e2efc5e58b15177a2f0c1e78ca716c63ca429385711a8246b45e38ab50b86122430345279e520f3c5e18bcb178a121c2e085270c0e2f1a794c21103d22ad2303c0830c0e1be4896452797962f142e08bc3090e0f3c2938ab50ce64882653cbbf08862f0c58a8bcb01060a0c6538611051635045e385370e6e1a0448186470b4609ac81d81a114763c662a68f0d841248626a0c6110ae212846a0856c994f2f2c141844317862f142e08ca7178e14dc3234ca78ade15042848ca69ddb170424382112261350675493250499329e2c880971e392b8e99285b882d305a45df8bc7177a2f0c221930d02d22b8c5df8b15178e35045b18285194e28ec4818ecf840a398a6a0cd4117853a1e69d88389a832ef4666c28308864c32636cc6d0afd2b8e0b49199193e2efc5e58b15178e2ef45718bc298db07fc4d84ae38106110c1e7908309120a0c5b181e9156a170c399c6731f8903ee904826c81f303e407d8f048a6339bc55e41818bde155c8f390ce82d305a4992818127b215cc87b907f0a62151c8e241818302327c5df8b1517922ef45e18443199906060c0850d10ce3e847548ca0830305a41e68c9f01062efc5e58b1517922ef45e18bc50b82110c29d84870302020c571906882d305a42f48c6d0e6605a421f8c9f162a2f245e18ccd9362141c2e99421194e14ec04181ff1d1e0a3412e8ab4994f0a0ca10473382d217a43998c6d894215cc87b85f11d520932399c169087e327c0418bbf17962c545e48bbd17862f141e785c10a76121c0c0d0690b8210fc1418b631dc2183c39e80b90ce64e8455a4169993e020c0c083591d520db416e85b9041e05a45df8b1517922ef45e18bc5079e110c29d848720ae28ec1428c6916c617ac28e85ef235a116c55a8733084931a639392f51ca505a62dc857309de05a42f84bf98106405a571c2851373415c51d4647810641a20c0c18120fe415c5df8b1517922ef451d8bc508860a145e1853d193e020c6a0460b850a0a0c513451f8a3e17aa112c5730be1069614285c120d106062f585472785020e2ea822501063c340c081a51dda243a041c413010506960c081a50bb711b42f942978ba2500a041c5d5044a060414b808317f215c4a024083852e17541128c0101062f540c085db17e6421c226890e8bb717544dc92351ede243a14bc181044a176c14b84991e1a0f642eec2190b710a5e11285d51802020c5ea81811e1a17745fc8ee10e8a0a5c37a80b90c16116c2348beb223a243c09f910c8c1708940c085db1e1a0f6410c8179034a2b8a2edc5d5180217742ce85db0bbe41045f944b997b231b45fb4225830211b40c09019034a17ca041c181249a06041e984490c160fd4786808318d24d141128647097216e2634c5d517e617540c083d30892182c1fa82e10b3a176c2d284b10dfe1d0c2e4840f1801020e0c084490f623c340c083d30892182c1fa8083059e11b47ae4083861e4eb408480829373176c2d290cb1dc11e6672685b88c8f0f4c22483f50c8e4d141849285044a00942dc810921ad182e0c08f0d249a112423692071eba0f4c10c89ef21ca42ec0128ef9207249da0d2cf0d0542060410c81a507b2182ca0291bd294e0a02305c3d908da102480785b88b5315cc9c541a5830250142ea8bff1e322dbc14585570349133e0bb8e86834b17542ed85df137207fc0d241818bae17545f084cf17c6241c16485d70baa2f842678be30a8206042d486a1199a07c42ca83ab0c162f6c2ee859d0f322f9495f8eba8f33175c78682a1157217545f084cf17c615047c68bcd0f3213f41a38f6f17ba))) (q (q (ReplayFast.packedGroup 6 0x121c10583c50b2a155c21b435d84c2174c27b854b1d1224341e7854b1d12224c243854b1d1223142e286730d0e4e120d6c169002206b47b78904835b149c1ae80f902d200442a58c9f11b606b42488c9f121633fc27b890d124a020c2138d431159109e67f84f7042e0974968804102e24c34487856f22fa00940c8935a835b0d1c483890b11de24341e784870106224c46282110b8a1d5c9e340f98a4e0d744928c9f02d200440d6842701f2244c4858b61010622b429f81e90e5e1ecc462442782d200440d68427099b3c247fe41ad802205a40e6835d035a149c4928c9f1216133429f88ac8a4f05a47b78010835b0d740e6801102d206b489a843f084e327c2a58e89099a14dc48744cd8a963a2448984910a963a24477854b1d12020c397874f0da61bd477084cd0756242448692bb08e9133604185e70d4e152c744890d0ae23b7c3084427a26a152c2b793ed041216541bc856d0a1106b62a581ac86bb00441828168866f14fc29b8a46839b05a400880f98a960d72008c169193e03e400881cd162e09840f493db156e0a2c10884cd147a104c5e7833720761e3a0e6c01101f205a40e68b2117c6109c524828504c207a49ed8ac10516084448884571cc214b45ff44279d1624421d1c54526bd09c60398111014e4d420e6cc9f02d203e400883a3084e4efc293826103d24f6c14581cd0c1228fc55c82110dba2f842a282708dbb06ac13586910db31bf48964609839a09840f493db0516020c1e784430c12231410887350e6e34e436c86ff0d0202e42a2826b046206842da852b204e15cc48646d9842222b43c6890e8c13073413080830c1114b60d5826b0d2214b436a8db88c13110c1e78d39017214b20e6c261050a2d8451f84571cc2291c29680b9039a44e2296c23120063b02293c26127b607a45ee8abd0886242c108828b08ae39843904427963a236c58c84571cc206fc58f881308860f3c5098a630aae17bc22d83ff131207ec89686f90e021c0c36e86d90cde109489c8427033e0d6404980eb0c110e8e0b480f900223a2c0e2890b0cba14ec1308e8b03d2174c2838ee7074602e489c86d70dfe44b4259890f090a4f642b9935887474f6c0f482310b6e16d410d821d02ee009407383291c0e1022008c0f900222f5c5e8853b02d22c5c2898bcd193e133451e83a30882104c5e743a387462d92008c0f902d2327c00887328747020c42c42ad8a8a43da008c79100222f745f18b67147e07f44838e890a8a2f8406bc0d72259004624884430f2600445b88a490a7e0ab4560905117fe15147448910855b097422183cf01063d2469c40118022110c1e782ad0922020c29d87370d02084445688ef0e4e31a43c68e650aae0d6448781a10a8a14b2156c0110422110c2488e890a8a0ab4513878d16dd0ab62218083051a405c9868a46839b1b5c37f912c8023020c22184910a761d3c36c83cf0a4e110c248853b01061bdc34f87350cfa0f3c55086130f02231439381fd18d23a242ab83a30a8a17c42f78abf0516116c0d58a450aba0ab40e680108f27110c248808317ea2dac52193bf10b11e460e2865d1d16242c48885530bd610fc74584910a761e4404188ef11260a349b74791879e154c2f5843f038a1244041874f0db2149c3094733963a2c645908b010a76110c04182130e66216450947339d16236a293d09725a1084ea1182871e0d03e60b4821301f2149c5e646478b5612ca293cb170a262f5c5ec8bd10a76327c0f48ab70a4e28f4399828b0c8e11047c08bce8c8f2f640f48ab70b86191a399c1e9156e144c399878f97aa151474489048e67084424481ab207610c422085570e962f3a293c5c30e66144e1428a3d099b3a2c48240f9842605a407c84cd0a262f946018443193e07a456182110a4e292c3c68c010a8a3a24489478da0fa298a357c2851496149e74589128a27327c0b4821301f2144c266852717c607a456085c308860f3c04190690b921cf434684af8ce612bc8b445278a76149c0f48ab90d5e15143d48be08d5f07a455c85c301061aba399c0830aa61abe2f5843f20d1144e0b4821301f2133414285130cbb28fc74589068a2705a40f483cf050a327c28986130b861abc32e8a468d5f170c745890f0cbb1224399461393fe3a2c4624513879e17942a28e89118a170c2e4873d0dbe19cc243890d21ee144c9ec44cd964607a454784cd0b5b1ea458f44cd8a8a0d7674488da81f3084c0b48c9f17ba2c745fb8bf501f214cc0d6ce89121503e610a8443079e1e3c3c680830e6a1d3c30686d9099a2fcc323859f0b862af485e91ad08b6155c0088e530afe3ef489c835d06b6077c0d6922d006603e2266c08320d62af48d685730c8e17045f84215850a290c745890a842705a41098b1717ae2f445b28215087e24147bd8bd51d2e28f40d5886c8927184c55b421597a2327c58b8bd90506157a109c169042608545ee8be517c212244838e8b270228fa10ac1690426085424984cd088612449868c00899b05a410a8491193e084c24984cd199915ee29d939e8923182c2a98490899b084c10a84930886020c14184cd17fe14dc84144cd842a327c10984cd092507360e682e70cb9133614185268927110c5fa8b6b17e60a4614180830a6a420c5fb421582d2327c0418b1d16322c845918b01088608542a98a13050e) (ReplayFast.packedGroup 6 0x2ae41aec3c32486120a0d8c01106ba09b41ae801108d6481464f8bf716d62af42e181b086bb00442359205256212445e58b63086a0d741438ab5147639bc2f5873d0a8e36bc5e34491802211ac9028bf717ba2af42e185cd017210e6131932c886b14ec5e443e1a83e23ba136ce971ef63f2a127c443177d06c60418e891d2e3eb429992af14850206901836f08120084073401184da020400881b108960f642369019280a17cc86383e1087a3f7c901836f12c21024010824f01cd06c61368081036200421f0c10b07c24212218c4692756484421c426d810200442188f6f08da09b2218c08100223dbc22683d908da501470c85f3218e139486c8f6b217506c623681b0884f11347f34213850623ba0d8d0c71f3d03ee29b8bc681f30a8c7c04081802203ec0d8808101f224147bd8261042503e604081b101f603e400889051ef62f547458a3d03562d945eb81fd0a26137412e84928103004407d81b10102109c33182138ba607a4109442781f60984040421388960f642369405233615d426c93a2810310c448882130862145c0d880f90922004464f8083084e2dac29d85e70e6a19fc37f8fb9144e267429d8d2d261a12cc0d08b6f090a0202213c2130862145c0d880f90922004464f8083086a4efc2138431086a22b228bc445121110d60088fb9036110c610981b1193e3a2c2188bf516e22fb4524853f108a111404189ba886306c4745821301f2124464f8083277e10c45b484450bce19fc7458a2709223a242a2899d16de06ac6964431993e004407c81b1042610c474593bf086913762e983d908da198ca0284e50be615d426c84d321b510d67458435088a198ca028beb0aae428c4db4435886a0a2c2ed44358106405c52084450cca0c1a218ce8b277e12440418be71486111439b86810e1e11b4331852d17e50f960d584308363004423681b10022240c136c3d9217a17bc944844d205217ac073851d24061022109c41301f507367a7843883632f2407d81b108264d3a0d8cbbd16c603e45e18011036211a422d8c9f010614ec10986f70de23a1c5e041b196c603e45e185ef0aae327c10980830a761bdc3918c6c81f703e40088c9f039a06c407d826d08da2f647b28bef088a1abc2258e97086a292a136cc0316e60f94236853b17b22fbc13684dd149510d622583d90cc610d4600835903563f4a26ec083088a2fe4141853b051617dc2ab872684db2f64222828301061cdc38786810e5e1b5422583d90cc6466c21a8c0101ee0d6424485170aae17dc145826d0b5e0fa41f582e10172244c7fb809522490f96489821588d2434207dc01108da03ec10a8bd70362073407c8011010642f456085c31eca2fb422283e520d2112c3d743e597da11142f182850b922924293891081f7004423680f9042a2dc41418bd7002206c422581cd193e020c1f28bed088a13742d183d90cc6466c21a8bff01ee0d6429b90cd0e6e155c34080fa89bb08545eb801101f207340d883e517da11145b88283010641a429b866317fd0f965b8828309b90a462448672842b06c40e680f90022327c148821508da42f429d853107ca2adc2e185c90e7a1a3c3888fb90cc628f45ea852d8356397a1f2c53b0a5a111455d85c31c9217245f4873d27b22fac2448e7f07ca19ca298c2850a62170c7dc89fe8a630a142e485310e79149e2a985268a631c442258fb90c26198c52384890ce60f3421a8359280a155c8974215802211b41488011036203e410a81cc8a4f01e439e8fbb0df6191a10ac2150a4e2d945e785f30516438c41d4527842a14ec22585270b8217bc2f98557051614b42228be927b20f648698bea8a5b14ec30345278a76020c83485c9088a1d0c5b4860d0bde155ca0081ff136d0a4600881b108d23d9414844dd8be60a2c1e1936726c10a4600880f90362073429d84dd042a11a422585c11a6217cc2ab828b07860a442b990cf21aa243a26ec2150b921d0c30684690a7617cc14583c326c204fc0c090e111dd0a46867890c842b3ee430541b19796085414881cd01f200445e4934f0a7613740d8835c89bb0a1451d890303d211342f58ab50a8e170c5e385c90e7a1c44a028e190aae4ffa1aec08320d2170c55a4291839a08545b18bc901f20a0c5e58c9f269e157a10acbc9002207345e584691206085455a8d3107b23e5c86c9320842b14ec2e185c90e8618340c0421385062d8a0e6c0f90022327c5e88bc3089607341098be7088a1ebc5fb8083042a1cbc36981e90a6107365b5801117862f4407c81cd17ce2fd422282910cc62fca0e6c011178611a4868890a81f300440e68b1d00222c8407c8b17162a084c58d84451da23ee42a28a13163e0d74531421388d23d9207ccb1d164203e40088c9f16022c5420982130a76020c58b8b1b088a3ee450984278e4e0d762ab940481f3004407c81cd962a06b62a58ed081f32c8c58e801101f22c540d68a8f036311b485e41ad8cc616b207ccb01163a2c8429d8b23162e004464f8083162a03e458d8445035a508c8fc41ad96361114580853b0106204c26e85cf23f21cf43a282871fb61bd4509816985c247b423d40f988d234c42f98fb90aae0a2c50981b1078604fc9b0401182d200447b78905039a05a400880f9035a327c2a58e89121607a413085d309ee152c9ed828b06ba2ae44da8bdf0b8a)) (q (ReplayFast.packedGroup 6 0x1e261e884088f0339ac2dc4757888a27023a7c28714350dfe00e837e8e67216ca2d472181a64f82380c443088a2d0236ec58722951b6e2f485928c13176430446af888624d233fc2a11e8d19ae2228c088ccb4744432465da81224fa323c0ab0b71184e1ed89ee8c17029c06a43c18a960f02257c3cf095d182614292408c0f40e40e0426da40a0ffc13645ad9f163a92091c56f0a82048a1f2c66b23550d7614683e4849f0a8c16440fb84163b32008c24f01f6004492d835d1205168e2a5908a87af051c8fd435d88aa03447f391350bd601dc2a5835d07a20fd49dd821382224a42091cf57194d03ee008840f0426048c21f83d701f617ac481854512261ea44874213842603ec0f488c48247048c07d89108ac7121c2e2938520f64baa091c12301f6244c2b186068adb1be438789328ac703ec1eb8913042607a446285c30b921cf437d87110ada0a7472281a10ac617c42ab85731266243a2b1c1a1121a04f448781b70ac515b607d801111b62d847788902824700442998f730245157e2b990788a5b0f444f742138022103c07d891307ae244429d82130abe00421ebc0fb1215084e008840f049e03ec10988ef01f6242c00885bd0106244c48889090f7e173c29d91f921c6110439e89030516241c388866308da3d7448785f706b2122490b43d587ea0f5c1ea817702e20092269c46d1f3d084ea118213160110d626990c4885f15cc2fb41b19c66355471b8d771c59048e21a8bc281f706c407d801108aa048c0a892dc82470544044910881f7004420781b1002203ec06884550bd6048c9e5838902a204a2091c4550bd6048c1e983d7070a0e248a943858222049a091c45502aa4d440918389070a0fd421791b081f7004422a85eb01f6155406884550bd60f449e593bd2522044428bce190a3a501207dc01108aa17ac2a380fb06bb034422a91bb1c3103ee00880d108aa0d74093900301f50d76008845503b506c628b81b1002214b45fa845506b914b600881b10a5a4efc2b68b6b0abe2dca2b6c011036214b412780770ada16b403b93bf0022020c2d185bd0abe211c5f78a4b17ca051c14384411c0116b61b4884a8b472fdc41f8a4317ce0a1c0fe81471e5e17042e18bf1157a128492a456da77e00445e18bcb0abf08642e58485218914c6068932c8a5b06c40088455043203440bb8b9302e20a849a582d31a8906c60d88517881e004226ec3ab22b10ab61b482ac8363004406881b108aa1374217929089bb00440d8824f09ba14b4068845507ea0b84041851708da16e424284b50dfe1d0c2e78c0317de3a8c5f2452d8362093c5fb8b6b0b9e1d1437a8be708b620fc23681471fba2f7226ec4dd16460a0c5b944dd89ba178c00880d108aa0fd417085cf0e7a1bec25b4517a00a4a4226ecb1d05062daa19bc1ab291d06c600880d108aa0cdc0d882170bee0f441fa8e9f05a6516c8e88f91065506c600883370361124e3058b01050e284a0d8c0d108aa06c41fa85f707c21024785832b1f221246022930287c346f494841b181a206c219bc0110546115406882171da64a44124934d1d3e0fd42dc945b05a60114204833d061e3fdc195809311b242c20a9d0cf02a6022c7d1424f881600420d8c5b710c503ee06884551d1605dc0b893171a89004600880fb27ce1074008907301f703ec12784dc81f714b412780fb16d211145b581b10022327c04183370a960d1c5b683e10922350c51344919ee2112c24943e181f60cdc0d880111ee2112c127849109260f8219bcb6301f700440d8852d049e03ec7568f710896124c1f080111ee2112c24983c51d5a145c2a58347193e020c298855f066e1cbc37e8563921a46ac456455f9d5a152c041856f0592165414581f1284a22b2298c0111d5a242a249c3c50432082403a8dbb23b205dc7b6838c81f7093c9a781b10a5a00445e18903256203ec03b93ed052e329a07dc49301f615dc2a68493041201c41a381dd03422f043c5878910722f145e38bbf028e121c7fa8daf0df21bc43878d3b08f6146422e845f0ac63cda296c24f0839144e38392ea849f06c40088305049e240c228917b1fce3f2a127c90b03623dbc5e141b18362093c26ec90500223ab45de424f8362093c482426d84320a847f5424f83622f44228801104da2ef20d8c1b111de06c4127801109233ab45b141b189222444248824f02b214b4289853b0a2e06c40088c9f0106409426e83e11c0222b226ec7bf0a7607147dc88930cba07fc26e9139017214c499644dd8dae1b6c30686a709b914c619c85d10432371c9bf81d31b16477c140452d8922240a289c90b092300441278ead179200441278ead092210d49a78c9f0106144c9898bc08a4f129c96c45139d5a124c5e08bc7107226c40a381ff1b5e1a7c39184dda52e0aba249c1770432151c0db8fd11882040c7268ae30a5d12460088ead17850d761368bc8849f104c0d8c41d036223bc127844f1f020a2c23581b10922244c0089205089e0d7446244919d2e0f82127c903036306c422b8bcb0362115c5e18b630022327c5e48457087e157c1438a3b092208640db8fd124ee046c21c41b180224ac40d8824f088611145ed424f836200447568bc316c62f2c64f8bc90abe093c248d05d178d093e14389b883630044958846b1f02481414581b10bca110c1278b6717ca) (q (ReplayFast.packedGroup 6 0x319443489db18de16ac2d78d3b030a4bac2fa823c98a71534792932d10ba27446248c53028e06146e0811d226935163d48fa2999703446658dfe9a4f114c89a4c45918e3ee46934bff95522a9455685c11a7d2b7e2e787430e8e18343538adf088a28145778e3f15d52b7e6228ade8a23144471a4b8b8b8617243a386a700ee39ac6a28e7f17162ffc146853d0fea438c53c4e7f910a2d746458e77828e4ba26a2c86114ca317c73b8c4c97ff39ac2e18b8b0bb20a3469f8bff05512e2e51088211cee2d3a4dbcba300ee11144db8b0f20d120fe41f80d4957f11b422c416982d22d52508c5390a6a28da1ebc0770baa170c55f8d451a7e14e448483d714451a6638885d50b8601dc34c8a11171614d469f8a2f1742118c5844b8b8baa28dc55f85391a7d28465158b8f1716118c58246998b8616ec2f18b011cfe1e4424785591f621a642bf8359038e38645088a2d079e19ca7d1cf6f16f53e7e5f490689f370a0c1438a149f2f28a41428b0297e302e45f84f9594c60a348718a74936b26d48de919a8fe71fcc8a1881c9f2702441988d149f070a0c46045f58aae0a2c2fa48cd919a230a7b8c8ff028e2512634c5b718d103ee2a580fa82bf17040af4f2987363ca27b2c4f525853d7629d912a9eaf085ca0b4f4f80424c6251ec49d147936562dd8d949e9311148fb4f47888a3eea12fc5d51f79059e12f8166886f171421b4ee9808e3ba203ec07300f93cee2dd93ce89b7013426d431d8a7e0c721ddc441077534fe2229068844f13cc69f41ef866607ba070c22701c13cde0988f829e5304c4a4b4f0783d651ca0a6c13102992bf629b8f3a95eb2bf429d853515e93bb677d85371dbf23e43e38147127d233646681470f713b367168e33065e38da46fc8df050a22c2751c8bb050a23a2743c6310432178c86284850932172c3d94e83850e0a0c3f44e7f9cfe28ac1428b049cff0a1c1418a169ce31ef414187ba82d30a0c2f285e3169e394c4108fdb028e05a45974b0f9cd628d41428b0e9cd70a1c1418a209cd323f414388ba9ccb0a0c5bd4e5f96fe0a0c5974e5396760a0c5c64e4791e20a0c46e4bdf88962f7c20e4d239c8e39541988d229c7338ec68c83311c7113be2da84ef04451e9e2db822b0f4d3926a19922921050c4e16980430625212617288489c0f50cc8414e0182ee4c5a6c5cc0912364ac491b40df81be37fa6aacaef088a2b7a6a2cb8f15be317c5338a6316791e06432878089df0ca42774d4387b227ba25bc22f24a612da698c4411269349e4648443119533fe2db87a78f4e31a2666c7470d4e1d0c3068c9f83fa47248064c6d95b211145744c03a466300a634c21b0e4209a41114c4595ae20045528e7714052cd651f8b35246606ac3804b35980606ac56acb3508822cda544cad5088a2a22620c6bd1891300e9388c4c980311345ef4bff83fa29e25fec783233a17cc5fcd3e30be12f7e19383d917bd2fde2ec85d5165d2a86550888e8c7f17a42dc92950c7d2fd64728285116d1d5e3ab88e497d7098c118817117d52fce3f9828510392fc662b9139256231ca5f7c6730e792fb603b8b0097d7187c3234be980ee1eba5f3c8eb050a22f23abc28311f108063ab89bc831f063c10046ef81a21bbc9e54be589464d22233c46716d50b5e01182d71ce12f8e83392a497c323544aa88bd11fe450c47545f99f3616e224ac497092a17e25efc46d27463fba5eec535138d2f6e19393a31e952f66497844512892f5e2ba874a97ab16dc877911695e70a0c5e54a7d8b8617045794a1f82a229f23c8c791050e0a0c50f4bd18bb217544cb4a8fa46e3022522ca4515b11ebe54787ae979f2e7c2228b88979b11b42724bcba0d2170c2e08acc978f16d410d821d178b42bc7eb466b8cd6307a3d9c7b311f12f0e45c828511cd2efe13a8fed04612dce1428b0896db03446ff823105fe0bbc1114ac5958a2b2256ecaed088a2b72562c44515892dae1ec902924d52da6728822304612a3677384ec93f72a34143828313f52a36546828513f92d9e5b38a070a6e282a5b3c5390a7e2bd25b2cd27244e2eaa5a0c04100492c8e0d5895e964308c419e9438963f493c9344b1da58e39c255acab5285a273a4f8cc31159a29545be8a63165926564f8897f12da265453189a89487111c5214b1582f20042540cc9315ee2a045ab8a6317592c36142906a9617022c0ee4b0196020a0c1438a22960328dc1428b109587153c7684ac1941a0a1454e4abf80ee322c5d28aef14f6298c5a84abd8bb217545ae4ab98a72406a55bc46b1ec9291e5238bff0a722922523c5350a7a291a55ac44511352a86142888a951f0a0c1438a1c94c706ac7654a4ba56203e2522c44315c9290e2d98469204634c2520c08d010a04a251fcc45248a110c5354a3d85ea503a51dc36d0c6d284e94a80d4937700f40208128937309242f949b78bb21754587442b885602da4dac46d089242ea4b0c303281d24ce29e8a549227175c80b490b8a7241a2484c8850a721fda3c9c7931841241e60784451849241614592a491b3029c759486d88020d5a431c9e7088a275242cce6912e1091612293a69097409447788ad1e56224a423ce8d093a1ba241fcec725291ece14388b68f5f28c41428b0a8f271114605479194660a14586478f9d8e4ae23c6c2090b311e2e011801d02fd) (ReplayFast.packedGroup 6 0x14d41f681ff260e1c342bf85570aba10741a18f65065a0d3417d8e13039e384423dce2705610fb60f782f7001a05e403b83d70b86171c13187b3280e080498482f5083a12741678323132a4d241ac8fb087af033c5f683d685ef07bc00680cf0b8617243a1860d0e7a171c0bc82f70d310bee03b879105ef1074167c4f502ea063a0f7c00d0b8e098c009cdff05ee4c22006c0cf001a004c3d485c30b921d0c30688f9129a14d41c8889c802707bc3d48013001a170c2e487430c1a0b3c29a83ed05f611eca03839113a2264c2218a6313b63ee44b5447b9d161eba1f6c2cf03de1ea4009800d0b86172439e868f05f60fb4a038b2b151e385407b8d6287db1ea4009828316550bee2e38263265a02e400982cf0a6a07bc3d4800d0b8617243a1860d0e7a1a3417d839183fe475a17dc9d12272292c4ed42cf83de1ea400680cf0b86172439e868d0b8e315c61682cf1cf62a02167c263265a02e489c8fc918e5080e2ae855b1e0507be205800c830310442864013801a033c3d48bad0a6a004a028c4690301004e2e185c90e8618342358180801b170c2e4873d0df60034009912d0f8d004e2e38263019e00340cb81590f523b7c6e7850d0a0a0d541a88343069a0cb42648ce71b9a372c6e480510025065e0ac942b1b9e1434282835506a20d341a184c919ce37346e48dcb04063d040cb400d819e170c2e4873b0d0a1d0c385873d0df617542e3826303de003443d847b11721ea443e83ed10de21742739013260e34fc1d9845700f2154c1d58879050600447a38391224a20741e682cf05f64cf493748b9a25a1f7a23dc0d11bfe2db46658177265a08c4286912d103a4c0c6ab87df278e21e2006c0cf0b8e0f8420e81ef0b86172439e86fb08f6171c06783e1001a07bc2e185c904c61ea427388b90a6a404c1d5912505da0bec0b88b689173154c03c87450dea315c6418f47028e34ec1e792e908b631cc2678b5689cf171c2e185c90e8e1a9c3a1870b0baa098c8cb84e703fe4c1c9f285c718522cac10c817717d5139e2e185c90e7a1a34483908305062d5c5f8932c87c3098c22a80d116da0ce41f0850d1a2a36840758d78801b07bc2e185c90e7a1bec006847ba25a0fb2006c5c30b921d1437a85a113c227440a3844525d211ec4e189930756115c03c8177267a44940068171265107be2e185c90e7a1bec0f7912d105d07be2e382630b86033c0f784e70a23004428680530a21139e2e382630b86033c2ea8b6d09ce31743d48bcf1f3d139e2e3826316da170c0f785c90e861c2c3d48bad17124c1c5d48b7b173e01e42a98f47079e30045ca41ef8b921cf437d912d134d033e0f780cf09ce23bc2ea8b230b8617240bc895d0e861c2c8408ab9117125762ea8b23111523be067815909ce25742e3826303de05e42e185c90e8e1a9c2ea884b11de2ec44da8b230f6d26d60298147136923be2e185c90e8e1a9ca15888b25d2408444784f185164bc2273c95d0b8e098c0f780cf02f2170c2e487430e16139c47788910f7a014c55c84f111f52ae6247918525d527c6318886982ea0864996886924bd139e2e384e7083926d66e78eab19cd139e2e185c90e7a22442ea85bb115614e427388f10dee114c181925724a226d2273c7bd11de014c2e382631d0e3b9c47d833909cd25760f780cf02f2257420885c704c613fc0ac8dcf13e217545d881470f861edc2228ab89763175445a8b23850e14e48358a3d887e421a4f8d42b09fe171c13191eb234e42844a0495d882207bc2e38263019e05e42e1840d0baa23dc45588f3178e14e469f863104623acc434c17d0c151fce17b822289e313c4288c3391a29033e0f785490b8e033c8438f2522b5033e0f785491e4a171c13181ef0fe613fc2a481791f664cbc0ba8e05031e469c6f680cf0a2242844f847f389fe28f498445118a923ecc3d98b6d09fe17547b790870402113483583710a211ece141828712b9033e5d881851646261a064c0cf01923efa2fac7d514c61f4211ec457210d07be2e382630f5208f40f785f50f6623e44728a63116d1ece2e185c90e8e1a9c9968305008246343c1828b16f622dc95289c28beb1ea411e81ef0f66170c2e487470d4e3b7c2fa88f925d20ac450e81f9132517d676f87b30b8e098c99688f900823c9c8c692f883df08f43d481ef226a113c48d41ef8f5208f447c85c704c6056476f92e91b9e23942a68219265a05dc7558ce71dce3704887841d01aa0d341a18351014e37246e58dcd232600b416181ef0332371211ec5c70f5217541318d45047a0fb42fa83051656298c52945f59996170c2e4873d0d1a08649968fb3060a3acc05c8533020e2a3c80d8a61227229b21f6c5c30b921d1c353873d0d1e01dc5f487f31f2a28744c992ff169508f68bd8e8b0f52171c6a28ee3047a05dc0b8826318a608c489a843f089a17d41b885b50b6e2da42e185c90e7a1a342e3841d06460b7c1708f67069a45a41f68d15168621a407792e898a7170c2e4823d0e7a1a3405c9135087e11342fa91391686319473b88688beb17549238b39050641aa11ec54d0b8e098c0bb932d1e4a05c4063823d0b5e0ef420e45afa24a4ca4006423d82ee171c131817116d24cb406380b90a9a3c9410c85c30b921d1437a873b0d0a1d0c385873d0d1a362c1ed89ef2562469c629913907d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e45db85c30b921cf437d8bab0a76037c5c68b7f0aa601e409a8f25174504d669f85a71e9103ce00680f302f22eaa079c5e50bc600342e185c90e7a1bec2e3826301be2e347ed90b516fe0b845b7855300f2062c5d184b30b563d22067c00d20e901460688cff1725003600680510f72003402887fb0fa6173c3a386a701e61f9c9528f2b025e14e42ea828721061d0c30687630ec2033c4069013201a11cc10140f3801a01443fd87d301e620343dc85cf0e8618340ff85350afe155c71188092026417440385511e4a0ac440283b30ff903ce00680510f72033e006805120ba201c11e87fe80a303cc2e787470d4e0034028888d019e3cac95290671199033e00680cf00a2229a079c051001a230a028c0cf001a17542e38263052a173c3a386a701e604d493f820d00a2004c0f6828703f24a948418e1705163e042e382eb15bd07b6506930903fe1c34711801d141213d44ff805d00a63412028c0f3026a49fc2e787430c1a175466581ed050e41748418c6d148a014457b41ed841a173c3a386a70e86183439e86fb0b8e1dbc5068a07140607fc3868fcb237e4304a008e230a1a0d0c4fd855d08f6384a09ac1350a722d9c11e8a00826b175409a85d5199607b4143905d210631b41828aca83db3dbc50040f38baa256c1438539210603cc21f908712b614e40f64295819e00342e3826312ea27f429c8295156208342e7905d03f61d0c5558e171c4618340098aad05f215fa14ac9fd0a72175482e8aab026b15247d989fb147a420a079c5cf0e8e1a9c3a1860d1306327c4ad40cf82f2033c006813515ea03ca0f6cc4712f904d600680cf03da175409a8c45210614dc46741ed8bc603ca09ac0cf001a03cc29b8d27159503ce62388ce819f05e4067800d026a2bd40798c471e4a154c56541418b8e2db40bb80110a1a01740f640f3826a171c13183e101e504d62e382630a9a3c9477180f30a6e3dbc56540f38b9e1d1437a873d0d1a17546238c6d15b22ba48418d3b0506116c54b84cf265a36e457240cf801a41740bc8aaa801b033c09a800d06421ef43e685350b8617243a386a70e8618346c187b50f6e15fc83d92a4801b04d400680cf0b8e098c0798295064208340a085c3058627c421f940685d713d420e414188160502161cd831c82385a0a0c5c704c6083429a85c30b921d1c35387430c1a1c2c39e868f02b20b0c0ff93070e1a15fc0a08dc50aba0e3c0a38499116a450c862821920650b0e2e185c90e8e1a9ca15915d11150ac627a909906762a3214ac0f3026a003406785c704c60c8414a82b10b8641bc4f89406852b171c131840b05290ac68b588f0852b08342e185c90e8e1a9c3a1870b11224c1c14a884b115623dc1d98f1a852b22ac47d81fb09ea385a079c135001a033c2e185c90e7a1a3c2e38263064203cc4348be081e703cc1588135019e0c8400685c30b921d0c3368417052a244445e805303f2067a14ad16b139103ce1588321026a003406785c30b921d1c35385c704c63dc497482eb10d2170c2e487470d4e3dc497482eb0eda39b47938293052a1d1432480f30b8e098c0ac8dcf0586142c10c82f789324312175c8a31e56288a161c3e3095a0cb417e835106aa0d0c6e48dcd19ce372c016839905860baa158c135019e23fa0f7cf91081104d600685c30b921d0c306813503de14d417b817905f607fc809857f0aae1d2c2e185c90e8e1a9c03b8e83280e0aa4158828d08e6206a17dc5c30b921d1c35387430c1a1d7c2fa875d0fa201dc143915d03fa403423782a90aba156c14a8f0285ef07bc29a8135001a033c2e185c90e86183438585c704c61f5c983883105ee08343f581fb0afe385c00982f98aae13d43a5841c85ef00342a88f25026a1d9c3b287d703de14d400685c30b921d1437a87430c1a171c131882d05ee160c2be81f70ab60be4009882a85f3111499c8ebb02623c0217bc3ab076620a417c882683df04d400680cf0baa171c13188350fc605e410687f7121207e480d8e17087e390209ac5c30b921d0c30682f7026a07bc29a839105f50e3e28581cf065a0d0c1a68e1315fe38420a0c29502820aba17dc2fb026a07bc17b800d0b8617243a1860d071e14d48eb438f83fa45ac4b141ef826a0bdc0f7800d019e170c2e487470d4e1cf4346868f0b8e098c190838f07ae0b3c5f1845114ce29249848e9100a6008400e832900ba119c6888a7113de17348b4821901720cbc1c2808b01f90f5e10685c70822142c70b81f9150a4c24850802303250e3e2ea89d512e221648a1901b1332110c5cb89de864305e4006413585ee07bc00680cf0b8617243a1860d0e161cf42e3826305f628441eb8135260e10441f6832103f6475a190c5d50b8e098c2dd877114561dcc5139309071e014c010801d05820ca402e84671a2228b43098321079e173410786b3017a02ec39884970bf90fb6106850b146607ec70b4135801a07bc17b82fb0b86172406783d70e86183438585c704c626844af930900420074208805d026a184c194821908ce261c4d182850886501a09ac99d0a1626a468a848f0ab21a2c09a43d78b8e098c4d68a372612008400e8e9108222dc402e80531a2a142c30982190c0e2c440d58d0085f70bdc70f800c85ef07bc00680cf0b8617243a386a70e86183438585c704c60bdc0bc820d07ae) (ReplayFast.packedGroup 6 0x1d7e1c68ad28d7b1af467a46e38dc637e23aec3ed002110c62c78430840f081c2a69119030e021c04a81dd1ea6165224bc223092d1d3e27180108727114c1c946e399f60cd46f946bd9bca0ccc6f446af87961ae21b1c7cd0f8e1f3c3dc87c30b860d8a34dc04314250c4602183108d3317a4845468b80823a7c2dc869d093a05fa1ebc3d71b99193626185f48c93384c70883311a09184e6ed83311bb9181e7518e068bfb221429e87f48beb1b8c18845af8042007406a45ab8d7200422b5c9b322062622071c0e322590e1e1c390708ab7211442087ed0016204a2a7c02b00520012298cd07065e342228accf119f1144668f8d030a2a349227ac5b3163913c672e8e0d0a2a3962273c3331c4237dc6bd8d591b5238ec0f181991a51138e71b8d15066a38b21f6ce3107da38ac68940f187e60bcc07844cf9a2a38dc1998e32895f09849b18ebe894b16d425184a5092f1c84118447b83f6035a239c1ab14d1119e221893c8877025c218c095057d0fb6714832f1a1d0f8652e858287bf123c2ac843687af0cd46e443658b7a193219dc36506750e4611880411d350e3e271825686cb10544ab424d8bda093219dc8fd12ae0c864aa840f125a243c209832112860bec4a543218826098494985bf047a05e4190853d11750c867518943114222ec47483b30bb24aaa17ec5bf0e6a1bfc17284b10b56411217dc72b25ea1e1217acc17088230820e6c44705ea11a40e6836f0862008408542f99132110c44b42f585424412175c6af12510b0e9588bcc8563280c2228a04855f2b1c56442959f06230a149c537159508f649684451285080e60684451845065e34684ae831f153487d418b879e2fba0c0c4f5031d03d607a82830e9d05a662086bd088631920a0c9050f0504d622188f4820f107c14040f596e628ba078cc690461033e03b8b36801b00340678981155e202c2e787470d4e03c45058f2b028e4d9457640f1801a033c469800d019e3a2c56740cf801a170c2e487470d4e033c41987e101e21fd4952828b051a4bc441040f1801a033c41985c704c61f2c2e185c90e8e1a9c078882105060a3476582a9034207c4858885281e3170c2e4873d0d1a14c4430932d02ee05c405c8b69227221ac429844d020e0f7c1b2843a819f170c2e487470d4e003406780f11cd204d407a828d11d200342e185c90e8e1a9c06780f11cd204d427880f5855222840fc88ba81e3033c09a80f101f2003477d92e911d103c606785c3001a171c131932d017203c4496891f0b9a3ee449c40f18b8e098c00680cf026a4cb405c81791dce037c07880f5082e171c28840f59cf6271a078c5c30b921d1c35387450c92171c77d8159032e03c407a8dc1033208dc1574135819e003447e40f399fe08c206fc54d221d033e2e185c90e8e1a9c00680cf01be03cc09a8e6b028205a4101818b051a45ac59741698b8617243a386a702d23cac9528147051a2d3a0b4ca211cee29e20a0ce6b0b8617243a386a7132e0604146820321c6279209ac5c704c6037c0f680f3019e170c2e487470d4e003403b82191dce4cb47598203017246f4083820d026a0a1c0a0818b03f24a320a0c9d30b9a277209aca650b9a29ba079c0df019e170c2e487470d4e00342e3826303da03cc09a8141171605a40c0906703174a9498a82a8830325bc4fa899703fa4d5a0b4cfcb04324cb475980b9020e17346384141801a170c2e4873d0e8e1a9c06780df1ede03cc33c920f028227ac53f81f9254a0a2c14692e316a905067e589c714ae2cbc14692a4826b31544e98a651f964a941468b3a81e739ac1438fcb14fd037e0bc800d019e170c0c080f301be05042a98169026a062c11e81ff0a763cbc0a38292847b00340c080cf01e6037c0a0855302d239e403c855319163d2488383cf18f1062e4f5853b13e904d603c85530b8604d40c5823d052739e4640423d8b8601e42a981351cf2170c2e487470d4e1cf437d87ad19161eac0ff90131e5e0aa469b83ab073a0a4c89293c905c21a6c895856a8317154c73c89e482d3170c4e98c5f03fe3cbc0a38e79189905062e185c90e8e1a9c4e38c3703fe3cbc154814705160a346118b2f08a217ac0eb878281bf060400685c30b921cf437d85c704c601448cc80de81e7060400680cf0b86172439e86fb0b8e098c2f1828301be050422b807901e627ac649823d16a903ce2e38263001a0a5403c8553050617942f187450dea1cf437d8fdb216a0b84008818b02d2086499681711ca203cc259429580f2115c2f189d31ca6317c11ec177267a404c0b883ab0b5d05062e38263001a170c2e4873d0df606042f180df185617942f1800d0b86172439e86fb0b8e098c0a08e5f265a02e425985ab0c1d05060068c0c81bf050406f89ea8303003406785c704c645ec0c08f6f1846051c87192e905162cbc8ce932d023644d20c0d17b1dc6033c14185e3001a170c2e487450dea1cf437d85c704c605a410c932d02e202e472880f3096631542e692b118e103ce24292d8819f170c00685c704c626ac0678a3501e607b45c69075041a2edc78d81fb0a7a0eac65689b72106110c5cc8b7f03024c242a782f51e2106062e38263001a26ac5db81fb0302385a101c5491e4907b60098cca81e72c3c10c932d1d6602e40688107171a17345cc40cf801a171c13180cf01e6)) (q (ReplayFast.packedGroup 6 0x35d215dc1990681096e3ff904b10ad03fe07f825b159e1d7c500906d152103fe3718cbd19be33e465b80ff19ed096e0c2891c845725dc55089c7138a258c4e585c5121507861e884090bda165c2ca85490b0a1294284407f9df21d6a025d293000b012c03f916b1cf20014205815503c20e248b8822b0c3901fe02580050eb20014025826104b6107479a83d11f821e9c745833d1d3a01fa12dc261000a453c20e404b8096096c15d404b857600141798f250452012c25e884d23610bce00282bb0dde098420e42bb83c24eec42d822928b507860028261229e10740f08155217d07860028261229e1074025c22f01164d42002c261000a0aec179837b00963af40f0404b800a098402582bb045201140bf85f502ca4312179c38122150aee0028261057645ac376841c809739ec2a99128800b001412d82f2804f0fcc75b400585e605e4179822902fa05d40139475000a0acc02582f31eb605d40de87831cae08a40be822f00960c142f584bd25bd0c162f484c70b663efc215840885e7001415d830b07de17ac0ec86e485770014159804b0ee6025c002425b8452056e25f92de809708a403d804a8297246c48f89230f52231a025c0050566098428486110a19007e26a9436800b001411782610576096c7738261003e052c15a804b000a08bc114825b1f020ad404a9153083a01141798f7308a6154c2a2838906fa0cf47588f4d01ce14b48738d4d02b64bec31d8575065600440858e5b1afe392c182854f1afa139c6fd8e251b5603ac23243059a321444681862f19c10af602285f4803f012c00282610782007a0a5c005045e09840a582bb9faa07868b5841c82bb35946b6414b80960014114814b089e39ec008833d0786120c1fe92fb28b61ae20a5c005045e08a41309153083a0fbc02283d11d2e3a740bf404b8452012c03dc4bb25bd012e130850d000a0c1400fd25b08390016002915f0096007c0a58315045200140be8175004e01ec5eb414b800a007c114817d02ea009c025807b07922f5a03dc40b0936150c16885b8809708a400f817d02ea05e403d8027000a098404c83c90a15007e002840b04520c2c0ae80110ee20574130800509b6007c0a5825b045e102c7738011061611bc114847d057614741fd8401237a348c2dc8d63063610dc87a80530262342c67e8ce11a3e078402584228577102c1b1414b87920aea00fc4db02ba08bc002840b0616096c15e8ee704520cf43c592151d623c8400f85550a29007e04c9413081611bc23e836f0b0e0c2c28e885309e2192c31e801f285232ec0a590f48a3b0c2c3b6801f285221ac3b344db82ba0014205830b0452136c2a385158022452c3b844eb894221f226dc15d000a102c185825b1dce08a43c584db002213ac19586b889d71e2c114825b000a0af4773815d04c208bc19e8f21101a136c195847d0902452c205830b1a4641cc3a58f17022214741b1876d003e50a487a886b1095136e250943709d510de00f889d112e22842c6889882bb0014130880b0a1900161308005083902760ba8027893221f2002c005108a009c15a809502ba027418a8716813b05740138095056a0014422809d05761c5a0aec027012a0ad4002822905ee0574700877282bb0ad417b8095013b1b943b94027804e05e40be807b013a0f2c04c409d84b608a4013817902fa01ec17b91a702ea0f440028845045e0a942a481bd0b260af49aa912306e217b42ab828b1d1a0cac14e85b90136121425f809d11262434462843711b502766918895285232ec87a802f02623bcc0778d0b1a3a340c67e8d1f03c2057426d4027800a2114117822904c2009c04e817102ee4c5c1e883f50bd20af428a8861286e3e2c25545158b32164c0458f5303b902761e8833d0dca1e2c38d85e9057a3c8404e8861286e3a7c255409d8b260cac3c440278452009c117822907a24314002809d09530f2c3f08010813b1a641fa400584c2001404a841d04520f447b483d1045e08a413085090a1a027438d8e0107e902762f4905b0b2900161148261000a05f40ba84bb013a21f42859087266a116204ec005097621a2002c261083a08a40028027a7761cca002c3d104b6098415e8ee70a1221141178229054a390c1b890c520b613544428019004e00f40bb8f21021a3ac40088005112a014c3e040058952001404e8515123d027645c809d119a03a477948cd99ca33a46758cef1e26338a45cccd519a2335c66d8f13199d221628683d107ea17a4284905b0b2a3a7c15e817f01163d440ee484584c2211420e487da3a61a0a422c22907a2211424d85b8818302740604333866a0ccc70d486b90d603ac0778d850332361a435c86b1ad206646b3486b9ac203b40cc8d5e800b32fc0028cbd1992330c66283a7287e1aec8a648458452211411782610a1221a4253887d1c020f5443585470db616642918b0a90fb129c28486e51e3a21ae195886090d308a486248618a120f2c2d5484b99c2347c7998cd8908b1284862424d849a1022406c5412825202e84085088fcf02ac82d438b87163f9435c47e1a01e1ae23e9cf8b0d711ee61fe90c68f5b27041d989c88f5713bc19487898bda1e223b9c0110be60ff435c47718d721dbe80794368edb374c68d80ed1b4d1d9e9bf8cd88ecb496c18747639d4616845fa476187de415a2c2c585285d) (ReplayFast.packedGroup 6 0x14ec53d415582aa0d0445e430986121fca23fcb5903562a0a239c4ab286d10ae2158b3286fb339c1be8dc888cf0a141438b1288cb20dc141882488a7318c2218c7c887708ac42b443784fa09ec08d851e886328941418a3888572e0c5698a5b228630e21ebcc6108e62cfa1c7c38f07ae325a1f3c7350aca411437f83e686bf129c16ec35f05b9108e7cd8f96838314940e043d78a7630ea1e0c3c107ae31621f7c467126104d609a88f287af0b9461743c185ca30421ddc5bd0b7e21721c9c28712010e3e29d8c2e8713121c1bd437d8662372a1bdc5bd23fd0dae1eb8ce686cf44b48138c98857f172415f873d0bbe175c2ec903f16850946236940504a23d2c1b5852126150d8e2eb85d916910d4e8138c84868314f429d88b6864316d416e82228637175c2ec8b42860b175c2ec8b4685db326c9868c96857f1724834873d0df60afa16ec3671efd0afe5fa902717850ae65aa828514fd0ade813887e849b0bb41df8356845734546e780ed1b410816102853d0a76294a102cc2d0a7e29620f0c53d0a7e325a0abc169166a3eac60141558a7a14fc4a640058672001200dc3fb04ad001600d8157000a3c3c2288155012e4da20abc01b02ae0014767418782e205dc5b4415782ae006c0029309093a3a442ee801b000a398c00d8157000a4c2401081870112024c30d418782ae006c00293091d22127411685b882af006c0028a1f000a055c0c385d30839061e0c3801b0a1a05447f4418782ae006c0028187046203340bf85f5012e0594a1b875c830f08b410d817f007a087410c801b02a2186a0abc01b000a332a08acc8305ca313a025c2e5180d006e00d800500964e849db8115057e085c205943b07220f7423f81e70e710456025801b000a102c10b93b72742284c1c882571dca126410283408097006c00281570416006c0028413009639ec0bc8ee70a1a061c967840b061604520c3c2050097006c002804b02af055c15f404b830e0014118821d0b6a16dc996902d0036102c209804b04ea0adc6b180970e9611ac55b936901ce17a466084091d5214bc2ba83291d1a0d8c008418780360014116804108162c848b5809d0826142c75b80f19eb62f5a025cf8100370014078840f0ba6006c9d093b7042e078200dc0f10096001400d822b030e03ec7fe81611ea508ae2e9840f04d6174c27e840f164208742db921d04163fa415c831b05ba0d4a00dc00501e2174c025801b04562b0c283422b800a03c42e9840f045605e4126826b808a1932126c00501e208ac20781790876006c748804b0ba605f425d85b91426083c10e821904460d7c257828b01ce09342ba85ef08b60ff49a48359060a04fc19083ed148e09ac58d8b19162e0dd61e783ba84d724945b088ad035615ac13586930cfa1c54696851b091e2fea182c0051fd233040f8832107da156a126c3670c6d08ae00280f12156006e00280f10ba6103c02584f3049a3ee41bd82310c3a006c0bb887d09d6128c1ba822b1fd20254182437b809603c4002824d02ee16dc877824d04360864277857303863ff2126c5d309e6103c59085b70b6a087425780e7049a03061fe80c08683085c590431b878a0c16043838c85e7348447642dd8bda03ea115c089012e0e32103c76320d103c6078841c81e708b47c540f1809600140798005009608b406580f107a21a2c2dc869d0aa60b7403a839280ff14346ab404b800a01fc9d093b7042e012c207911503c3284c1c8917704ad012e03f80050096078420e41e7842e284c1c8838e83c3085c7c583d1065651a420082568097107402583cb00fe07849d0850b004e032c423801083c301fc9d0804b083a085c1e582f70a1a009c008407f809600140f0840f0ba601fc1fc83fd03ce141c7f2817d0976130450985b90bd64cb410e8459021610f20f3c3fd0ba6030626c85ee80ff0784002804b00fe103c1e580c10ba6103c74884c108122afc2f54027804e1ae20f0c41d00960f2c00281e10a16079c118821d05760044103800503ce0784025850b0462087415d822b0021079e06980cb03ce3efc12dc22d25bd079e11681e128ea012c0f0802710c1078600281e11dce012c12d8231043a079c6ab82bb04620f2c00882078922138a0f3c2310a1a05f410381e684b7034c065822d0a5908ae1e584ce83c3078420e42078446087411541e180960f2c00282070462086c0f0817902ee1434008849704b6469c96787ad01f9096e1948d5683c30014118821d04b6142c15d878b0656078215dce8d26aa17a49a2425b800a08c410e83cb04b6355c19484911d1a1d3a12dc231043a14340be8e8d05723b9c115c0e70f55081e11680cb01a6012c103817902e214b439083f31f162182103c0cb07a21a2a0f0c6e510c103fe10b943b07220f7439c404b800a012c20785d309fa0c2c218921d01fe08c410d801107da0cac103878a81ff0014025921d0ba613f4218840f03c216d407f8d511425078600d8207164103fe00280c186161d72025c20b000a10741e8804b27424edc10b90c51d3e032c1f884a51f7e393425591350f15012e20e804b07de009c84391350e35012e77380050572012c5df841d057e4ea403f83d107c60254043828b03c20ff4754900f0bde431c2dc856f041e086c1039433045a0fd421f822b120603fc2a7805304b60aec371813b0182))) (q (q (ReplayFast.packedGroup 6 0x1d7c0c5866302f2498c4a7853b114a07fc19087908327248c0c5c2f90b7600340c982950a9e198c0bc83210e122ecc5588b11175a2e6c5c785c11dc2121c0c5470991aa170c2e4873b0d0a23ac9e389508a9f064c4904497906e2bda14ac8a30327003417c80f90a9e1c24393866302f21d6c92b8505064232d40c9829517fd064e00685c31cde23ec83487430eae1c2c69a8557036a064c13190a0864305e428283d1081a098c9cc8339259e05dc0b881d3092e0c84293472791e21c262a780f905f205e4282870904c605646e78edf1d022502384c1ff0bc614ec53e85c90e8e1a9c15488e5051a233a0afc53b21be30a40af8aca8a9f03e417c81790a0a098c0ac942b1b9d0c2629d8b7a85f30be4006895905f2003493988a506122ed43848a3886130be4006833711490be617c895905f2240407c82f9114a1cbc33188bf03f6498c2a7879101f20be4452872f0cc622fc0fd836324c6153c18487268e5f0be4491454f8a7a22fa17cc2f9114623fc46a85c30b921cec3a386850d4e1fe4952828d11d50be607c863105f2153c224866312321cbc2ec8b03041a098c3f9454f85f203e410686310a9e2184841892524ae103418482630a121c32430c2f90a7a229c3188e6f0e8e1a9c45581ff05520a34454472f8fc2420a269d0690b3e0dec53e42f981f2222c17c8449156a14f443042f989a621ac17c44d38c6203e4445853d09a617642dd86d38e5e1b4c8358ee112fd21ae07c840d0612098c0ac942b0a12373a184c49b06123d6c206850a89a74a7c4c785d709a521a639d87470d0a1a9c3fc92a517010a462dd85c30b92247c148873c9017249444685c31015218631890830bb2223a42ec6310a9e420a42dc5e7202e240242ac48906f521360fd857f1956411a425c489091e27a2387c70f152121167379223260d1c3e2e487430e162cb49838b3086cf16f415b872f0dfa0d9a1efcb59192a325c6488af90e1e0f7a289c48926f2144a41bc53b15a120960bb8171092d203e8d48b30901b15bc3bdc3c70ef5081e29f820690172a845e890688e131c245dc47ff8b921cec34287f90fc241a43f9875a8ff328dc5118a85278e28323b6cbf50eda420a392cc350e1307ec2ac857f0e461c94388870908c64c1c54f47f383fe32b23f0c9330a7a280450a815f145114c629889c88f131e244fc47af9f7e2f123d5c901066f22fc0fc83368e9f00345e889f7135e25cca0585390e9d1ea60068ab3176a2eec9838bb8866f23b446b833712ad1e9e22c90868e9f27dc4eb8985133606ac2df874e8f2324c447688d70b7e4a2a3c4c9f713e625cc4cd8db100151dce0fd8d368c9b193452d47718a7a21523b6cd31127d1b8e1bd8c2e8a6314f44b141ef8e9611ac0f7451f83fa18f2233c6e31201114e1eb845308862b9c5a4846717390d061a0851e894f14f42534333866614c215bd1c10a6e471a0f0c43103c21cbc37e876d0862078415b446794e6506463d43d7967e2b845c88a6918c60f5c233436786ce0bb2387c70f175d1db65d78bb5204e2eea3b3cd9503c218c41b183ef12b2253c4a991f10e5d1d8e7198e2d1f263b323afcfb517ad0ade39a86ff056e1a4a25ccb51174a0a3457743c1878212e2387cb59051a2be223fcd950bce483c39b87350e1e1bfc23f8c35204e30ea23fcc95192e324423f813c8ebb2ebc64a8b5915f24144541447f88fe32523adc5d70bb22c1a297d02b0a5d1d3e37194150e6d1d3652184328e67480c5b547278e4e16f44a747278dc61f3c37b84d524e91c6e2d9874b1f0211ac291874d08121044807471587a21034817435387ba3b2215bc2b7028e32241a98c8e8d2710c43aa869302550ade44482b711051bbe1ff84e48dab16fc60846958792367a257cb831b7a4a3c6ca8b3305061cbc36a84af182110ae21585e78bb217545af442b88624cfc6ca92830bce1a5421546ed85461c5a372c82511121fe440788372832221a371c28311d91a662538a5a8d27179c3aa86a722ba28941468a0e8cfb0f742028f210be5193629e8c3a8a232dec2888b748c97192c2ec88dc8c9716ec2e7815d0e7a39c481886f68c7b35846b48ce501d6361a21ecbbf08790c2618490c48b3b50cc914920f08e7108c84142eb864611ca103d433040e167417542dd9c9a0b74012463b9b0212ac99a462f9c9a009487292f68beb051c45a45dd8b9e16ec2b5459d8b92168439e86fb1fea31dc2218c5a8b2716142c98e81151d16162c287af0636420a2c2c5850b3e16742e0879106f516162e490410e7a1bec2c245939816110c60b4587a66a482c70c458596021ebc8138790826b04d42e744ef8bb22cc209ac6310ad604d42778ccd125e110c49d456b8da61cbc2eb85d9060a2c1c6668a188acb15cc2adc2a30be1153e2ec85d711c1147e641853d14e914762eb85d9164d134e834906b0b822a62224c449081a134a28dd019024514562ec8af28a232df45bb84f1890e133a277c8b1088622ca273c4451695138e5a884451679136e5848445160913560a38946899f16ec1e79132897f051c76e44bda41a30e2257d13918390e4e1c988be894f0a1c39344a597720a0c5af444f8bce3a3c34a826f16250e2e227854507151246a1b86b888cf07f4a4741e183c22a2c29d8a8282bb05743b38cc68863119c21844838eaa402c5d343418a7e) (ReplayFast.packedGroup 6 0x65c21185dc832f48a410685e30fc22b442e785c30e8a21a43ff86f5051612e43b885f31702303c22d8d3a8317020407c80fb03163dec0cb41af88ae01e40c380210a4e06b61168384832f48a4832899f0a2a262a0c5c5bb010203e407d826302f2052c29892290316177c2b585ce831714c44cf87b32105052e0bc835f261103ee13181ed0ec237fa040c18b01f60f642369019218e052c00281ad1b4a42140408f4a82972f3407dc18b01f615c40a58005041613e4973414b831603ec8408571035e065c90d841c81f7094400281af0316064c6d2820b078e0afca198f0902963ff407d8557040e088c4a9894f090e1a5a111ca2516b6266c54f8b59044634d2103d43306462c7c10382f306ce0a1446f83df1d4622cc2e182110eb50d9ea19892509a50bce53e892917ea34fa103d43306ce081c57582f31409081ea1983670b8608441038a7714d613c452f42078b86081a1b3ca7d189231fc6328ae91902123c10884ce864723a482e88e485e71704103414b831609441058005078e0afc6d2814a857f15048214251835e0944a19800d08ce0fbc49880f911da254c15f8179129e24f446b8957079e08442e2853721250afe00687ab0e9d0946127818a835f0a540d742239fe646aa091c80d024506be0c5925b032f062c127800d1245062e0c58005032e064c128840d17be06bc4ac91e10446253c2ec8925054a0a4419d84cd05e614ec42a422391da06be0c58005032e064c128840d17be47846ca80050326103449291e10522173ca19873d099a31740d783df0ded06be4928c5d0c0e50cc2e185a10ed9065e0c58193032a09442bd810f000a10340d78959060a16ec2e7873d0e761a1447586d30a0a2544451892f11aa251449d894d0b820d9c0cb8d3e835f062c0c9819504a215ec0878005081a06bc19184ef0a0a19d4384870f057e088c46788d10a763a02111c5cf0e761a142ec840d124a170c108872f0bf6173c39d86850422170c9d7873d0d1a17642068925065a1d5c8d48367178624dc267848502ee009411191d289df062c0c9800504a210342bd82a509de50cc2a7457b8cc60cda0d7c6d30a0a062c002840d0326065408786750e1206bc38785cf0e861c9c2bd88ce8e4f17642e182110e5e211439389490eb712242674675924a36541b188ed12a6253c243853b126224f445288d7079e08442e286731d0a1a1c1b346038a760e220d7c18b03260014206810f0da614140ca832d0e121c3c49285cf0e7a1bec0d788cf204e23420d7c5cf0e761a142ec85c304221cbc0d785fb8f8e1f241b391a8835f170c2e7873b0d0a060c10893af0e7a1a342ec87570a7646a477a860906ce0b9c17181cf126e44e426780bb091a005c30185ff0d7619d431285fb035e01a47048ed91ab11d5e4a489350ed21d1e89c9169099e00cc05d8cdc8e5f227444f84f111311c3e49292ad0b924ab42ec873b11921a144948897125614ec1b390688e13173c39e88e711ca1bec81342bf924a05c40aa82bf0b3e172c53e46d38316064c0028251081a2b0c49284ef28661b4c4ac85bb0b9e1cf44aa8179117a14e45f386f68da750cc002840d054a153e2a7833b11da254c2ac848f0d2f24f445288d712620f3c10885c5030a16fc34b454f800a10342a786d30e1250cc4929083050a1c3c0bc88a7108a2f0a393c937108a232a387c17910151c2649281790c0d1b4e29a853d02f222ea2a7c8e90a6a50cc492908302f20f7c5e18845101513be128849b02f20d7c0be822325bd0946128892289ab12842b98ca127e50a460028327094215cc79193d884a3062c26a8005064e0a444338d5705320dbc27a825108da2f6a148c18b000a1354193825107b211b4a028409224e416a128c4ef0316064c12884590bd6237446385d90a6624642e19069050a245448b83cf115e151c148891a89ab135449144ef852a062a26ac4d51146173c39d8685166213bc23685f3051623546e8895089df09440c58193052a135459885cf0e761a1427788a3032a116408785eb0a66235448c850517960d9c4a844d584a2135423694050be6155c14588950a9e231c737873b0d0a374448e454f95222cac73787430e1634d459644d5831609442828295032611642f5810f032a2254299851d12322f2c26a8547118e170c737873b0d0a153c1b3891c8a9f1c3c59744d587be170c15f4367830a37441338db684a3248c0c5800502ea0604128892086432af483542518316064c14a8251066e116419085eb1b1214cc1b38bc31d4621141efc8c1050a229a1b3d4331232420a19bc57528090c860c58193052a09445e88bdd123216ec22c8d8915421b4a13ac9cd1a7e2762128c543093617ac22c83d908da16e42f9821b04ea05f41284295881a00120c9c4110009062e0c581930aca00344ac4193832624040c982950316159415b80f9066e502c19088a4866f103413181590a1a373c26a87ce864307fc3c8429583260a5448042f983f628e214ac2f903260a540bc833685f3064c45242958aca062a0c9c18b0aca00320c5c18b12b2062c23382f903261d7c0bc8709052a2ebc5898bb5156626bc2de853b0bb2121c2e282111d0a0d9c3318321173a0f3c5c8429583160be40c9875f0e1205e423382950bce0adc45283df0b7a153c4ab4709a8161124931454f8af61cd214ac2f90326)) (q (ReplayFast.packedGroup 6 0x16844cb40518026020400b84571cc250cc3ac8f6f1d1631740028051152e281c14280bb24ba420a05dc417148a420a028c0130102005c22b8e6128661d647b78e8b18ba16ec002832d0b86014414a81690b9e1cf439d868d0d0a02ec37b8bf3057203ec1088285275e1de453680bd14c103ee2e7873d0dbe1a345ab8b43167228743b985570bde116c0a88e0a817716ec4c9896b050a1bda028c2711d81005e0098005010203ec00b86110ae213e49608bd5078e187c2cb82b30461005e009805101f60a5409191990296005c6238ace802f057c02880fb0246170c2e4873b0d0a1cf4a19801301f20a540a59199245206047ed82e705c606940d6821103064ebc62385c90e7a1b7c61b8c190f36214c2e683cf099e02ec246818b002e3aec21286c507620d820d6c5a1165d06962d089c6830346646238c0c82bf03e456480f901f6004c02882950246052c2e19433165208446038c130eb6308a0a5c005065a0c6c2e7873d0d1a2b2c2e18c0916561e5c60a8795109e30ac10880bd8b9a45a426780bd01761252091c291002503ee0288013000a052c09180fb159e0a4c6238aca81f70204009814b041649f41458005024650cc02880fb00fe170c2e4873d0df6057c0c085c30b921cec342873d0df608446e881a5182e1d6c61841a5a25a316a0c0d12d165d057e2e185c90e761a145958dd1185103ee028807f12ee170c4c58211002600140a581230b921cf437d85d902be03ec89689d282bf27444ed89eb1096133a0a5c07f002603e4028814b02be2b2c41b8e811599057e2e1851d2452001419685c90e7a1d0c39d87450df61a3436f870b0d0a1bd40af81810422060c9d78563039e30846058851182e133c89c9169079e12240cbc48d091602f405d85ff0d86062c75d94770849062e22f845d1e090606002832d054a2cc44078b29165a2c940c291ab1a6a3d7417184d105124ecc7c4415f8e761a1439e868d0b8614745958211275e30246148797182a1d1c427414b8a3a262c4bb82110b86270c4de80fb938a13c44df407f852a004a028c013000a0b3c0bc805101f2004c14a922900fe028c93680fb02962a1457d82850641052e2e0814b050a2b045438a6723ca29c20a5d26d286648a483440fb814601fc59840a39b4a001203fd433245215dc93680a301f601fc2bb926d2452052c500884514ad052e2e0907681f7057c0d2895b12ca259c8f2896e8147262c5968a91108a2cba028c0f900260a540bc818b000a0cb407d814b0302028c2ec922900a229545008a4f14a217047378d3f0e7a1cec36f8685032e099c6e841978a86126c1e7842906b214ba028c5d900a1062e0098005065a03e414a817901f6052c0c080a3255a48a483b8a4c814748a40c5819715a230cc10885c303160614770873d0e761a1412093af0d1a170c91485bb18361e7405183cf227245a4339803319b9065e2dd853d1266170450087750eee293c10881851cde0f3c39e873b0c1e1a34339868507d2090401980a319b9062e607853d149906060a5800501f6469c0c08b2d000a03ec24d85c1164a062c1828a9d14462d440c28d3f1dc21d0c336902b25be066c11481c71bad062e77087430c1a40ac9c885570afe07ec50a4181942a14f4598415f92da2c344bf414b9316176400280fb0a6248a4841828512c504ae2ab823881f713fc9f640f98326004a03fd083050a2952028c2852105008e9958a64803b1bdc34393c68027004c00e82a30c21007607d8081001a004c7b7801d097a098c00a943317062ccc4e582831b2a36f437b868715a64f1c61a401d8102098c00980150a923c949848023004200743d7841c802b3b8c0f6401381f650cc040800d04c60144009812b08ae01fc6ca80f9002a052c03c8187004206b414c414b856e1b94218875d0296057c42a8bb882bf051c349414b90aa323203fc0810026098c8b5807e82570204028801301f60034131812b01f210740a581870855052e19384a302960f6c1b8834d05bd052e25182d70b72355c19282cd078238b2095c08100a2004c13180f900ff4c2401181810839004e13181ed01a22db400984551726061c785807e80a3020407d800d2866098c095815f08ae052c0288015031601e40c38021070a08b487282d31f39062e1318505196607820afc263025603ec006850519660adc0a592671706272c61d81ff16660c1c1468ad2829703ec5eb412b810203ec006943304c6004c0bc845307ae49cc37284310b7e04ac8b586f70e0e1e243d48693028e323c6448c8d260e2bc2095c0fb0102098c009800d02f20f5c2df84310dca49cc2299433139603e437b87070f521a4c0a38c2681f7093c2b2808101f203ec131815f06c600540958d95029606bc0f0414b8a0a098c5c18c3b10ae272c0ff8e17041a061c0108093011e039c115412b810203ec07c815f002a0d8c131849b1d22150c0bc814b041a193421893c30a56304452d85570b7e062c4268bbb0256492a0c5c64d13f21a644d7415f84c602048d3818b032e14140af84570a8a06bc10692cf010a3d9c1ca415f810203e40cb818b01f648a428e820704c6469c282815f0446083c2938186844748a41118aa30b861442111c51515224284596415f9bda057c6198185092d057e0af8308840f108c1028bca832f062c131808101f203ec0bc814b2452) (q (ReplayFast.packedGroup 6 0x162c0ab41359b2a04d41f7814a815f128405785b88297256442d88be815f4f64057907e823706440654119985e296c61a8c3913962e0c7d78b3281f7021407d41099c8e420a07dc08f03b9038e1698d4a8197395c12c40a7894217e42174081824209dc2f840138026029c10c80cb018e3be40718e450502098c08d811301f605e40b88187226a516c14c852721ca3e74282800d139610ec047808081f7004c053821901c63914773827b0516032c14081190226046c77c80d1018e4ac434585b307b63a4407d8077020a3f9c7cc9011083a14141319437041a0424048815e821308341158357259e20a41d587e303521f4207dc01301c6391413180cb014e031c10c868b1d220f6c2d982810226034423584110d2a14340088311286e1d8a071c013014e038c07d829d27f903ee07180a70026032c06681b30156086477c8e511f16102403880d108d6107487282d31f3a4b6424e8299036e00340e981d71396020489a83c7261e04742ca835502ad020600682630a0a03ec04040e38196029c00982190306098c0c9829d00ee10dc2f840cb8026029c10c932d04c60a748ed85f127fa2a9a053c0130432032c1ec846d23b6029c14081090432098c8de932d08123e2c34e40a78026032c23691db07b2029c0a581b3036e0864131932d02f23be42048f8b0e422f4c05140cb802608640658e450301032e0c58013014e06cc0db814b01c644d40bb817902d2063c065841c82d30fc441f40e38026062c10c8ef9014e06cc0db93b9029605a40ac8263001a05e40bb81d503a6075c05580e301962f4c305827d0bda17ac22c841d077e0c9c04c835509d9038e28280e31c2d062e053801303ae074c0ea932d043205e40db81a10296098c15280051d5e0a748ed91b50bd603dc0868e730be2116c09f808d012a10fc1a985b90aae063c82d8f91090a0d5c20682e103160cec15b85190e261bf42588c8518ea301462c418b8b9e1cf43a286fb0dea12d423b893e820f126c96f40a7802608640c58e450502098c9968041020e029c30583d30d15062e00982190306098c757829d17f2476a0c1c219265a01040b080ab231a16e4345849b11b1052e0a580130326102c10c8263072205e4996817102ee02ac30580d503de05ae7e88352829705ac0098193081611ac10c844707b210442dc814b09323c5a0b5c013032608640b58181820e10e20b5c0130432064c205874b1d8616e4748814a82d3086420f8eae82bf426c0d840c387264c3481f8bb90d3e030a0abc5890131052e1318b20828715bc78e8595078e1422095cd991776048e6cc82f8820b3dec03b40fb8e1a30ea07cc2870396127c95240e3a1da2402065c21902ee032c3c040dd8ada44b2061d2a5117d02f66578e8e810300345c14023995232c40cc8c9c802f1ae41ab80108027004c011866308da02047b78b6b002e00142f783270ae9028e74f8f8e80a3113408280dc8047004c04080510146008a05dc17102ee08a421940a38102004c03fc547220d0146040801300a2109c0114073888a2932028c0510102004c22685eb0a2e1552028c081002611342f58543004738642368732802f020416180138026020400b8ec102a201cc08880c722e1005e0098005004601fc0c78081002603e4011801700a201fc14a8179097a499c00289cb18221e7c3d08c1d1876309c6178c3910ae0f3c79c82e71d9e36bc37887230176038c2ab85ef08b6028c21240bb864e13240e2832d06b602ec2f785f108b60acc15a847508ee01c41d58143013202f42ae8aff0af2462c6a740bd8afe07dc7d283551ab902ee2ab857f0afa07c40fb80bb0bda49f205dc3ab03e20c9c0e2832d0be60ad4038809906aa02ec72a8d771ab502ee22f80351f4a351a051c6d90dc101fe0408013002e008c0288179000a01fc4e580a3186a2b4c6178c390a26155c3bd40a393962ccc6ca8363186a2b4c60e8c3b182230e48648559030a0844964407f838a00141f180d108aa3e3477183d50a0a0bfc17789cb02e2469c0ec81db004a0d3ca148cbb013600bc06186390c4a01a2028c1230102008c2a38f8d02f2365400b836313962ccc61a8ad3183a30446178487042217141e785b10e6205ac38385628047005c52d8051004603e400b8b3324ce0d8c1429283185e215461c40518026001400b802301460b3c4e58a5b18764a0c3928c388047146c07c801700a2048c326802280a3005c569801714b6005c61d801700260a544e5807f050a30440fd85bf00fe084400b80f90936193402885e924ce0d8c39a87370c1a1a04095857e80ff005c599405181f2005c2f585330a86048c011d26706c62ccc6178a5b050a0e2461a40178102005c22b8e6128661d647b78e8b18ba014401180bb00fe2a242e790830e7a1bec05e82851b5e282a05ed12d153502ee6239364804701440098081002e115c73094330eb23dbc7458c5d01f20a5405d80bd01f608442e18c03004641a42e482850e7a1cec53c8a6f0fea1dfc3be868d0dbe1a147ed83cf2272133c0c18196817b02ec2e18c5d017a03ee62e8c46817b300c59d8b4f10422d145ae8a210b9217340fd87730e86155c33685ef033e116c0778eb88177170ca198c5d0b76172439e80bb042202f4244867301f62594267896681f71c44a1982850c1209d42108156817b300c304896e8177) (ReplayFast.packedGroup 6 0x8e9768256800f009c7bd8027004601fc01380132742008c2a3817102ee054c0108217021e48a40c184851c9a43a40728007071e0d8c0c986e2800f03dc914851d014e03ec00381a104b20a2c0c785e3032e09bc8268690832f437c598419396660a0c5c140a79dd61414053851d2452063e841818b8b96399459540a7a062178c0ae813f1dca096414580a721c214ec5c041838026085c69e410f8026009c10b845507aa103470040a78bc643845bd4023804e004c7698153274200842828217041a0cf410280a7089a34cc52093351c3211b42428e4d0a4226ec2fb813f0516091c011843102564cfc65880bd817a2e0a011c205041a108c2e590e10cd6267c011810e814f004c0138021040a0cf49d08217042617a421f80a7090a161421883630dc5029e2dc93250a5d008610b817d02f205d424d80a7086616e401080c7016a06ec94884571475054e10b8f250a8e150c19e81530303033411781698ce2006c7af415388a24a44088846902a50596571852882474cfc94185e70245055e53d844514cd04d64b4844512c904ae0958db0824710c469c8c108237393499a410f840a11ca057c4a1074602ba085c2ed0e4615fc0918db082134acc7af40a78a8618ba04ecfbf0865009e009802724ee085c93c82a1013a096481e80a702c206f40bb82991b1e475204ed27923be11b490240278026009c04e811b0216042408791350a9a05dc1f88a1309ae422a08dc217235a42f47ab84050ca5042e04e8013042e009c0c6810f02ee13ac084822f000e042c08d8d95142603540f383910b66121426b91d103de116c2368159124a50cc1158e71007621ec1bd8edf2015046e0c6821705321c82087c013004e0274084901f0217085c24c82f702fa284a084c09d0026085c0138ed3048e17c42f983f70ca502760098217004e0424863809d045e0ffc12b409d813a009c08490c7002611b408741098026085c084810b045e0e4412b410b813a05dc0138013042e042c193811b266a11b4332411b804e004c04e810f82e205dc10b8299021d042e0098027013a05c40bb81790186042420e8217053239ec0e6810e8213009c04e81710026085c14c87210026085c86284850816009c04e8179018605dc0b8829927423b4c0ac8781021e0394721840d22ce00e40ae887b0f9e172c3e3409d8026085c013829903d218c404e9081218e15c4815846d01be16048f194330b6612647af833d0082011420e85b304d20fd4907843f1e76420c45f88a510ae251c90f8900813b009c04e833d01a6004c0f4810b287604241ec846d13722f4a084c0c30211042e04e80270186317419e80d3002607a47c0810b0516358c09a409d8026085c013817d0139034e0098217218a0bdc1e8840b1ebe034c1348037008a103480780110a1a1aba084d4331b2a18c44928c5d0e6a1bfc42e894f225a255a06fd31f2641030e250857327e5009e7728013042e030c013822f04ae03941c883d101be1a2a013c0c30026085c0848041045e05c40bc82570a0a03941c890c5081639342558f8b081a3bc486180110796009a084c0c30026085c117825707f6039434540c38026085c08d80c302f205dc0b88157021244d40b2835302d24cd431d818082d310740b2845923b20ef408782d300ea0e320b2c5272032043a084c165066e030c009821702e2046c0ab841d02f2059417593a10a0a05647698925286605a412481c303064b64242810908ce0adc1bd894e8213062c07d85330aa604220c5c24d0c95060e05183f7212105a600982170195059608d8157083a004c9d08217018605e4282815902e205dc769852702ca0924012810f07ba11b4331840912320d140ae864b10ad043e012810f1a790596121825882af030c0bb817902361d2c0ab91350a9a15bc78480fb0026085c2088169090214240088f6d0fa5055e0098ed302f24e8428281770026085c208833900223db45eb85470e36452c2484155a56e19f412c40c38026055481593a10236085c0ab833d0f16042c065828b02d2060c05183d9124a059413f894f018622920b2d433124a18c40b28b65210505960b290e08307365400993a10a3615043308f77028612140f88183129e24041b189250c62509445f41838c62413c47c9381115505a63a5841106721424008922f06561b7435c415782aa004c9d0811b042e15240b4841d09fe055c99a846d20323b440c085f301ca47441458da3068a07c448c81590c622fdc0ae885702ff413c3f59341210505a60aa85491f6e055a0b2ceed2105055608d80132742085c0b4878b0a0a05fc0c18155266a198c0b2863a82ab05543b389250b09060e2088bd70672004491783c3071505fe0b4833d0236004c9d0821702fe4cd40c0c46d280a43640858f4a82ff08142c9876682d3004c10b8107066e055e0098847021e1ba2078c17d0026085c208850b1f0e03c208dc013042e431422481571da605e40878169226a43140b283d1081a046c284900f049210242f682090db505a60098217218a05940bc850502d2516c8a8410f821e43a20b4c1790816103419c8e010951055e1e884490026085c8628157021e43a40b2815f02fe1e2c05182690a35057e423801282af102c1e884490026085c862816502ae14140bf8269006e011420684a882af004c10b90c50976043c87482ba8297))))) (q (q (q (ReplayFast.packedGroup 6 0x52e4b581fd13d9050e3f187d103fa1f5a038c5b3093a08840388024825706fc29181c12225049629e904725b5048e26380451a79047e42c853d0a6a25ba06cc0d9139e110c4ec40d98882036207fc33902e205dc76982170ba602ac69e812301fe1ce4283913507fe047408f814b0bdd048e2e989ef09ae4d6a08ccba5088a2e3a08bc9a1088a2692065c0cb116904464d082e51339042e12a825309ae4bb2069c5bd05ca034a084c3fb1ed503c610f829b02cd037e29d82fc81a70f9c2d285a7211212c2039c07314a1032e22288b0817b4a8405e40c9971a11145d140c38a8e0b6c7d340bd970a11045c340bb8a7e0dea05ad259113502b64248838814f09b4003407da7ce001a03cc2a51281012e0258c1e80e3039439c40278b6603249e5402186020bc49a5401b8ade4e42009c5c7000f004c10b8027000e008400d927924ee040c038817703661a0a038c2a1044a01da00dc02700e2001c009801b00f2031c10b81711ca2516c16d8f9c80f301c4013801b00f2154c22b8ff7024e05c403e8093016a42c47bd948c8037009c0098007042e0a6405680a7019a39444f7818d045e006a053c0ad000e004c10b8299004e01c422b8f6f00423b4c42380d304260f6470c846d1a8649949b9939d17a647cc12485f7012a02f204ec9090a6a17f2038c071013a009c05380c701a2030a053c013000e009c76980bb02ee21942508f4e80e30274003802700e235040b881c31e3101c6003802700e2004c04e8217053208bc0c340718026009c10b8007013a07a40bb817110fa029c0108299004a0f740728bd309d605e46a5841d07fa032c0e1807106ae0214047808d20e24d1a038c097012a50f403890708197116c8cc9433090a48a426b82590516032c0c78c27185e0dec23281471705032e8cc8d952452032c0c58c27185e129423b86f32259029e0688455098a05dc38a852c813b009c04e8051014e030e0138021000e004c10b8d4307b24cd470c846d019a43642fb8bd304923b4a053c4c51a65027600380270026085c14c80ad014e431c2b8809d0c3e39440c680de813b001c05680a70ae218440098027013a008476982470b021072056c013000e085c00c83dd0211029e010801303d2001c10b8299004e0274056861f1ca2063407880c327e6155c05340f1842e4b52056c021002607a400382170532009c04e8ed3108e08146ca811106da135405685ef0be2116c145824727e6219401e8121027e108c065d4332452392424140bda0b63e4400b40ad8aae001c00981e9004e211c10b829906da135404e8021014f50cc6ca82052452108c37b8e49021502760688455098a0cf410940218026461c0098217004239ec0bb81710e9a008486e8026804300840038027013a0cf4762821502210276792809d2102155204ec5730e95008600380271e4a1144009821702fa126431f81750c8e0082003c013042e001c1509277207a032a003c027013a3a2c00980ad004e029c013809d000e02f40b88ff70126070c85840bd8026009c04e80ad08ae001c10b878b067a028c1ec8212815b02743ac8026813b001c013809d017a02b40b891350386047c1049070815b02f401380d10026085c056809d1dca08bc129829f019a02e40038c431ebe0f341ec859d024502b600980bd015a009a05ec013000e02f43c78027000e027407885e9022e05c40e18f0c822f009c0788455089a02f400993a1000e0274621920f0846392408c40f1817a004c0138007013a085c89a82130f160f6405140bd804e004c9d08007013a310c7728217098a05e4843843f089a057c95c80e5097643a412c8117051602f419c808f1b4502f6a19841d1b4607c405e9283166630445c185bf060d02f60ae842302fd02760038013004e085c04e850501e20344189812b02e202f42f4811f038641c407d80971ca23e2c00b40bd8026009c04e821703d204ac0b880070b0e009c07880d1017a48a40039433025605c404e8013042e0c4c11780cd017246642828e5103063e2c2d987391dd604940428089095e420c77292cf13160a0c4cf4125824a025404680168257027401380f101a2004c06680bd000e07a4087859d245204aa078c0bd013a1414003802701e205dc0b881430bd211540e180fb03063b1c0b88177004e004c10b802528b63e2c20e8357012a01c430d414381e205c40bb809d000e050c76381828287009c00980f102e205dc10b802521ca3864109802681e3009c00993a1000e02748cc80f1087e113422a8585025710c423f40f18026027410b80070f16028c2d9833d004e4cd410940bd800e2f5a04ec013004e0274056c0c7108d0276009817903d202740038027098a02b421f844d02be4ae487480f70e2e0a2c211943324da392409586d51d1e113c9918a38815b009c009817903d202740038175098a085c0be9291004202d40568f4f0b7212ec7728259051648a4a19926d041a108c724812b0179027601384c501e1008604e8212800f004c0138217000e0a8493c9277036e06e41648103207a461c293945b108e09649a58e51229e141476c8037004249dc150808102aa4a1a010c41d012a21b2003c027002600840038f6f1fce15042268143205a329a087c3d91ebd001e0878171004e001c06680c71c9a060a087c013004e008400380a7842e060203fc0cd02d1) (ReplayFast.packedGroup 6 0x3bf46eb40cb826204bc6f585ed1bc1016602a8def012233d4023808b1a9200a402f80951b82025c6ec871d01de019c6b780a508020ffc1fd8de502aa37ac09880cb00b2185430c86b128be18b432b83191bc2375c6f182c1021205bc02180248197024467a80951b821c740778d6f08020294033832d2152010c1f992a301aa0e047444059808e0164966858906a21a740cb82c103ee180202ac09119ea022c6a48029012a01540658deb01b242a4064805701cb0ffc38e40d981960ff46f540cb80aa025c6ec81e50aae024467a804701163524014805f012a37041d4813121e218ac31486b50c32188c32a80cb2152036477480e51ade3cc40fc814881cb02546e081310116352402f809119ea0ea404b8dd903ca015402390f10c32155c35a80cb2152036402084011b1a0fe48b28e9f013603cc01240d98122025406bc4010e39032e67a93c10e3a10040d78de48193185c311809119ea022c05ed0091a9101a6014806880ab02546e08055026204b46f583ff1b19015605e8de5074e025c6ec81e5012233d4023808b1a9200a402f80951b8243c431586190c46032477480550e3a019c6b783fb01ca3a7c116945a81930d240488cf50116352401480971bb201a696684c301921e2c0e2806881931d24061d1571add02f604b8dd903ca02440458d4900be02546e082cd07fa10041fc8deb1b1a1c741d4916501363a7c800407399ea37a435e83351f0a378a033cdc119ea1c740778ef91add014600385730b5217c406182a28017002c064810f00a2032c05e80d70231002e07b807300ce06ac064800b291e07e443180510a9601cc07b800b00ce06aca4781f90196441c06c40678192019c02880cb1806035c0e940f78192032c03981c500ce01dc02881d909c6035e2a591068193032c03981c500ce01dc08780510bc2179406484db03b607f43ac92bd02ad0326087806700a201cc06580d701921d6408b847b179d035e00580670422014403980cb0bc217940fe828d291e0aa40d581a703461a7c35086a30df619e434786890c1a1d6470a81ed040a42b488d81a909664034018839d0b3e122c78f823e80cf01447bd80ca8017014403981c5019603dc5448105039a049c0df8d5503fa019c63680d700162b74156811a80cf032c3ac8050801701cc09380f7037e35540fe80cb00a207145448105039a17842f29027090e002c37d831d15ba1c8c033854506d213742c141bf81963dbc028412781ee043c0f7411b81ee2b6c2228aea821709740df8dfc8193043c06440f9a46246aa07bc05101961d6403981c5019603dc003821704ba4b442e9833d0f16033430f869d021619c4084919e81ef0144065800704ba3dbc84a4051800e01cc08781e7040207e40e280cb0bc2014403b820303c206ac6b586770d02084c56280f90516097410b874080a301cc08781e7040207e491481c5019610fc2f085e500a2046c56281e9055203e434f81a10cf21a3c0e880671eb2078476b8e150f2603dc8f18127041a0a8c1178e0e8237097410b8ed30082046a109c10f03ce01cc0e280cb00ee080c8a181e0841f1404888420b83f60f92103d0a723550816640844518a907b64f2844513a5076e0658073038a01dc59d8445169d074e62f84451915073654984451529055e2738b38826b098484f800480e701cc087c1b5000d01ce00381ed2676043c15881d302ae04d42f280cb03b601cc08281cd051a1cfc34f868f1c2a03dc21f919a821f07b40ed80cb25a2097406680c7040a01c40874205842e350a0f6c1d301963a2c0f641ef954a111455441ed920e08040f381ff087e36243359057040612242f085e5256a12ca0f4c0cb05160a343f781e083cf4cdc5bc41e19652111459241db819648a47458a3e83a710fc89a81d283b31c0456a41d381963dbc03941cd942e111450d40cb923210fc0658f2d0cb9032e55a892512323ee406581cd17b207ec2f085e50f0e151411e80d7225a503495a807d20dd073638f89188397097484a41c79ee21f320e1c53d202e4b9473e41c1879e2bf20dac415000906ce1bb83cb08320c2a0d8c22f02b902de2d985b5016d06be32b831f1c5e132c6f141ad8a7a4b6a0cbc197122106962b9818e832f00443ac8bc8832714e41ae418fa35e0042061c25d09423b4c0da80c300821f120a5c14b175a269c0fd8a3082f705ec0b980248317388468e81991bed060e4d3814713c1017620a805d0032039a095c00704c20ff4272403d850e492a010c1830042140c003402183061044010918d008200f40b0818303161054095418b82a204847fc865e825704ac815821f03161504010918d008a060c1e3930f0b223b0ca1b412b84c600848c68041265a40aa010c5491e4a060c1e3818309fe062c7ad8161031e0084816812b0b2d063e0c5818309fe15240b08f5b05e23fe42cc808901263944090418d88063a920c5c077265d060e00381830a9213f48158f6f1f663e3424d8f5b05960c3410c92d88307463401e804103163ac481582bf0126060a0c5d18d008200f404a8eb12056060e0908277059106061cb8f3c82ff05fc3f581ff03f21fda0bfc1fb03f220d207cc1f901f105a6872836e822304444d341678b7a16fc4e8415f9b3603b41988d9c82ab37941d28dea80e33b4c020817500e21ba20a9c4f30ba5052e0a581f91db5)) (q (ReplayFast.packedGroup 6 0x37a401c80311bae07540164031808e04c4238839b00c6077c7e7862d1e2a196c30c814f03fe016a016c0011a92021467a8047011237640078deb0012370409880551bd211c41cd80030b6a16dc0b681bb04f209cc6da8de100c20a9c77f4029842e019a000c00f1bd600246e080551bd211c41cd803900be0ed436486c70d9a188c32d814d00d600040148f3719ea023c6ec81f500dd00260078deb0006021c0498d491bb200fc6b780090c9e00c40e281c9005a375c6da813702da06ec04f8f548063002431280871a9202340368cf4801300fc6b780871a92023467a800f1bd600e435a8619278203ac6c684011bca00249cb8030807f08b40014031807e379a016c0030b6a16dc0e281c90085003e02a8de9001e378c024802d19ea4ddc30a86b11f8e00c2024c049005b00b4018c3fd1bc900b60078de3010a352401880551bd23f1c3598623005901261ff800f1bc601546f48cf507fa37947e386b30c461c7404380bc801f01546f4800f073a0e640798dee808709e46eb400f800601546f4804907fa0ffc6f28d8d0086003c67a90ff0c86013a007c0431bca00e4047808d1bb23704096800f03ca0132021cf67000633d407280eb1ade02a402183f301aa054410c82170545013e05090071b6901266f080491b82024c6ec81e3009e35240468cf5008e017c001803907fa0ffc6f28d8d0272003c31980eb0d7635bc9cb816301524e746f3404980923d9c67a404980aa01246f4404f80aa37a4042808719ea3704024c3fd00b23792016c08500d63522001c0031d5637b2001c0031a9201246f2803919ea37b4016804f1bc500b602a8de92012189435a8fc68007000c0248085010e03940168de300ae37b202cc3ff0ca2363202bc039009f0d342618010805b021467a8de5007200b402b861500aa37a43588fc6809b17b46f74003800600246f280499bda00d61a183f90b5900266f580091bce01546f484711b82021c6a4808d19ea024c6ec839b006a07140e48dd71dfa3ac46f7850f03ca15e47a285670d9d00d602a8de908e237040438d49011a33d40498dd9073600e403686250c4e1ad430c86d101920edc2bb8fc7063e378c2648234801301546f484711b82024c6ec80871a92023467a839b00720b1c004806d28ae1892004c0551bd200e40e281c91bae3ac428783610d861aa430c86c71ef207ec1db400380aa37a46f5839b0072000c6f280351a9201246e0808d012633d46ec8029007e379c0048d9103e63cfa01fc08d19ea024c6ec803f00aa37a41cd8039076a1b24311806d038a072406c404980be013402a8de9073600e4024803f00aa37a41cd8039009e33d40478dd903be375c02c86cb0d921ad43118065272e379a032c5251d620714037404f80aa37a41cd80392476013c09f803900aa37a435a861927821c740778d6f014a0fec71e82c10d3900fe6f7803f1bb2024c6e0804d007201546f4806500e6191403486c680e701546f4839b0072158491d80390d6a15a2032cdc100be01546f4839b0072012679b8e74807f017c02680551bd200e40f2857907723c543648dc10c4602348048cf4806b000c6f2804d1bd600e402a8de90112021c6ec8dc100e6379c03280351bde07942bc8f14806b379c16380871b8202246ec808519ea013402a8de91bd600e42ab8035007e378a01ac02d03021b2c36480350d5a1b040ef8048807f379c03280871b8204c40448dd9010a33d402680551bd200e401f8dd703be1ca478a84c90aee15d46f68637069a004201fc03f03aa46342618dec80e701546f4839b00720ed40438dc1009a01546f4839b00721b2c36386b500e6468c79b4073811237640f281df1bde375c2928169011237640ef8dd703ca01d46f740039bd6000c0398de705aa02cc6a480891bb207940ef8def1bae4e2403ac0751df902ce6f580551bd20e6c05986270da20162059cdeb000601cc6f382d5016633d40478dd903ca077c6f78dd7271214947539157089635bc9e68161168102ce02a8de90736030c6ec80930165030e01c80590d9618647bc81f300d902ce02a8de9073600e477b804f007202ca039c0551bd20e6c01c80590d961b2430c86ad0d82188c0398dd90112024c0478d4919ea02ce06b93c080e700e40f281df1bde375c0398d4902c24cc46f180b3008a032467a80c3059a0cfc012832b09be4a52064d2cd1ef101ce0428cf51bda37bc01c80551bd202cc6f1802d058a0126a3b80dd05d1000e02a8de91bd60e6c0248d49010a021c02c8cf51b8201546f4803901ae000a02cc03900aa0ed46f44003808e1b2c36386191e6e000c02b404980aa37a46f5839b0072017c2008d8d009204ec74a400999ea00a40238dd900be01546f4839b007236441da81c503921b1c6eb8753001240ac6da82771bc100e66f6803900aa016426c8eab00e501a63738f2880b317bc1fe8039865a01546f486bd1bca0cbc01c8de280ab025c0458095012237646a48dc119ea017c014804700aa37bc02c80c900ae417c19680cb259a162407b8de5215201a4261834b0c4614346eb81b303be379c1cf862a81ef01546f780971bb2024467a808b1a920164064905f259a16240148057012a3704065832d07fa13648c18deb08023f942ba850705820b646c68de70a1e0e8412d83611ade1b0c320916081e737b40598de481b3) (ReplayFast.packedGroup 6 0x614002882d03fe066c33386850e0a4dec983806910e608640834027800e009c4218043032e00fc0084043800e00140218b150fd9010e413807d03fe009c42182870086204c04187fd1dae069442040838aee0714106882700fa07fc013884304ba085c0418e17020e141a041c027034a210a021c043014e1ff2021c577038a083441380271086010c21f87b10021010e0218557031e08cc29e807d03fe020c42081850be2469c1458ca50079010e119828700fa07fc01388430106004435b85431082469c2f58185087e3294092402780861ff4064807d004e065c58a87ed000e06b4391868f000a209c8a188130826032c41e4043808603260648010808701f40138197162a1fb40fd80070022033c42084f31a5e083402140cf962a1fb403e8027032e06b439686a70e461c440038463027a204c0d080f10282209a064c027032e001c2ab85590191009e0138557000e484c0084027804e0042065c50f08de01dc3df4027804e05e43f64027800e033c01380cb000a209a067c5bf081e20ea013c00f001620e401387be81970a1c29c81c526da210424785490a1e097c3df81ab1f66204a064d1af108101f606487d9017a1f7c3da807d261a3df2064c00f0fba1ed43ec8457017a1f7c06480130a76002c22080d10fb633fc11883d3096e103c37f91450fc903263da8f6f0fb1030e7d093b9015d01f606187d1050e0a1403e40c381861ed203ec7d500fa1f5a061ce8b0fb102f63da87590fb102a63ac806582b250ac03240139146004c4fc840f0fc603240cb800f13ce27542df800b017a26b40548983028e030c2ec8283051a1d5476e85331d121eb2064c013082a27e2061c9991d5a272205ec013036a27e205dc20f000902a600989f9036a004c4fc840f002627e412e8ed3135a004c4fc825d042e003c4f385d3082a065c3f18147003e01c603884990dd1007e86185070c3a007c1be809507d900be6d980a8805700ac01740b38022224c3ac89b081533fc400840a580f6004203fc21704ba01fc968409f893615bc0b240878016037c00d40739b2e342c0758d7280db05fc0a1406ba34e0162034c007082a01ac039806d00d101ce0348b1b16a226440398a1b03f6027c5a6881b00a6067c334866f0cf21cb404387191c7e40340d08101169d027e58d8b511322206c029806909e601cc50d81fb0672342c7b08d14810f001458440759a0a17446854069969626440028007013e01a40438074813f001458489911636097404f93a51036056481980530672339a04fc25d163626445a5801b05ca206c02980391c5a01be7558d0e80d3004c5a9809f1322004c5a9806909ee103c03740a184c236cc002408780e603d405080871695028658484f326da2d440ff881b02f208340508b1b0672014c68540a1a3c22ca2043c007081e2c245a881ff0a76002c95a808716a2006c8d082e5013f105458d40878a7616f42d284891d1e157c5a7407596a22a545a6820b143601ce5948e8b11c501be2e984ad065a2c6c5a5801b05ca206c19c82291322014c80e8d1a80db13f42e9825d082a2c6c4c884fd1036014c19c8a9526da2d348d384e080d7004c5a94069952a2d3424380690df6473425a8b2905ca496c00d4069830a19a40ce8053103500ce49088f10f82147c457402f805e00cc65c40659baa374c1988cec80c7106c1318b6c804f13f401340618bda4daa02dcf4b08b1009e4b08303004d01660c2800080af0114187841b1a9501563b2922e809f4df468b404da34e0002024d147044e01147b1401b8036297c4938e8b180d011e24c81732572048c122817a8087097470b4039808a085c7b64031882a001a00dc007003606d45c3401b809200c456b8039166e0a3400585d9008631242de801b008d012600d803115ae00e459b828d0bb2002c62885bb008f00f44e7404380622b5c01c8b37051a1764143800b23ba010c6279017291e0aa42cd81a103561a8462686890a864e6c993937a808713f40188ad700722cdc108828727da4db49098c4d1896155c2478192807f13f49f6401b8a7a313c29c8c4d0a7e312401c803123ba2b5c59b948f0342006a01cc0070072313c0e2803f27da01dc493403f939e07e40188ad7038a13f427b8c4b264e429c92440398072273c2eb8c3d00622b5ca0285d5189a155c2b983af189500e60fe853d0aee00c414382a5038a002c4e7820d007200fc747907b024900fe56b85bd189213cc99391a7194900e600582870aee0a940e2820d03fa32bc0e14031807e2cdc01885d7187a19fc4934031807e2cdc0038031189e002c12e8038806300fc59b80310266313201fc031050e1e8c3d2800b0bb200fc627853d03fa010c62885bb20d21daca0d84a71fc217048ae828f073a4dc49e44043807e313c0fe853d0bb20a1c15281c5001609741068cab08f100fe2ec8007050e002c9f590631892312c24380ba8063001c018803f139e4fac8318c491f5e312a018c03f0016313c021803118a1010e0fe81ab0a72175414385bb1cf900fe28781c5019e249a01cc1fd050e0a940e2820d1956070a018cc4f03fa06ac132850f054a0714106810a805b15640ff842c805349ec53c853d1915003e20980068013103c00340038b6a0fcc34d4001800600240008d49010a00a40008d49010a33d40448dd9001e37ac0048dc100aa))) (q (q (ReplayFast.packedGroup 6 0x29c03485d302a6176414184fb13c202cc2de853b010e19ec21a8159285617c414587550556225405a86a31f72183410689690496399a018c003000e1324018897b04ba01c484a40318062013e034889b1d5a2702022c40f003500c614685d90466132415280030026226c018804f0016006c2df9017008a25a2027c063098a141a018c28d05060a940018013000e00c4154802b008b3a2c4e040318506176434f8415081e02cc005801b010e16fc4f086f70eb2010c5ee402fa3561c0c337819b030a2aa414392b4805b071c0fd801880574b144b4402181ce46f40b5833c803b0a6426c818d0bdd00663db85f51155003ea1b84150b55000e003800304ba02841178229001e00640188339003a103c209800b005e0eac04b809501163b9c09481210bd246f41a38021019207740bc80cf1ff600442ab85890be638e422d815d038a01f404190f52852062c0068cbb028a0a9c015805f1e62013c23a86250c4207ac3788639062e1bec062887921822202010c02f001e001c001825d0826022c04a80a1058608bc010802d0f160cf47a18f75016100b60078021000e000c117802f00623dbc12e84130116025409485e9068e04848de8ee7012e02841618229003a0ce400c84fd02fa131c04f90b31f7e01dc6a6809b0546057401380bd005a38e487a9429031604bc01580bf1de618d4146828f062e2022017c007001e000c12e80310826103c00580a1058608a400e833900323dbc017801503e2009c008854902f2027c03b84e50926116c5e086a516c5003600688708033003c7b780030452001c16984150031003e0018229001e0b4c022803102b6015200cc045081e0c32007c00f0032022c0078019010a0224018802f800608a4003825d0142007400a8011014a0c52007c0070142003c0ac4019805e00c4003800304ba46f411480a1067200749c18413081e1d4400c93ed0d724764008838d0f4d00661e2810d1ce6116400c9135210e3d7a017c003000e0974050802f00b21d4400383c50006467411483c91d6a4fb4207925f02d2153489a806100b501660018229000e09741408eb500b2007419c80a1002a026405293ed232501660038d53037a032c89a402f800e10540174047851a12fa017c0070672104c0178003045e001c12e80a10ea21bbc20793ed008e002c0ae8e710f8e1f0c1b287ca808f15240be84c7016e3efa017c00700060ce4117825d0142009c00884fd0dde057200ecf8b0f720caa00ac7510d71000e0038db30672001c90e8ee5003a3dbc0038db30ba613f400a830b00060eac0178047042e095c20083ec80931bbc77c932c808f00747b780070142000c1d58db30ba613f400a830b005e001c2e983ed07fa380c01a401d800e00742078048803b001c2e9801d043200d402c401d80060eac003802f07da019c00385d309fa48746d980a1201e0ff47f2840106560fe4209840f264217bc2d78047001605642b79433198240d403e802d077620ac42f801d1001019e00183ab000e174c27e921d1b6600bc05083e300ce3a4c1fe8401065600d420985ef0b5e08640ac856f198239c40ac83e300160dac76f8eed01a5019e1f180590093000c1d580070142174c6d984fd009200e403382bf06160af480e9135202a0e1a033c58b0ab50166003800307560fb4017404f8c2633ca001c003000e174c2c485ef0be213f490e8db30142016402780490545016610b83f707fe1ce2027c007000602442e985890bde025423e921d07fa163c01791a707fe034402c8d2b2862013c1be80070ba613f401780a1030650ac172840f1ede26f2027d3d300a6339c6828cd31a22019c027812d03ca0e9ca1f81cf0c09016600380910ba616242f78db3243a0ff42c784fd005e01f400480d500b202b41728f6f0f85016602c887881ab192400081991a1d034600380030ba616242f7847d08b613f401780d1100e2014004800b100211b423a82e51daa200a068c0070ba616242f783ff243a469c04880a1012a11f41fe84fd005e0344a1882e5081e25e456d8053009d03465558ae9028e0df2001c0071b6600bc00180d107fa035407e40d18006001c2e98db3005e034410b80fd006a035686183ec81a3001c2e980031b6600bc0688219006a0ce41f640d1800e02842724083905e1fec41985131061012610c804505a60152001c0071b66174c27e80fd07e60c2c30e8f6f0005011e70c85db08da10f2016c02d001e01a2016c7bb005a20847bd8814805b00b4041881e805b001c20a8027005a207429b88151d161fa489686fb0e46034441184f70b4500b60038415004e175423791af09e64db40a98557081e208c40b800b0a6a0ecc2df9059005a1d642a88047009103461d9858303f601f2041c08310321104068881d01aa2052041c4c90a1e001c22685db08da0a2c8489135082a1fa475085d3143e13f403e88110106207206ace8b0fd230fc7b7882281a31d6440a402d8fd2001c1438261102100364168805030a003443b887310de415406887f101aa00b443a40d5830a13248d38001019e155c28940cf819e44d2068c1f9040d033e2f485d120a5032e2f48503078e1e3200ec283003903262a6856f041216540458dbb049d020e07c92a48087150c24d9333080e05e40ba83dd07b60b448ea82dc807f201427e850109e621d4438807d0b8a) (ReplayFast.packedGroup 6 0x13ec0088eab001200e401a83ed012a025c1be864901fe01fc016942a800b000c003800d000a003c0da825d174a2e7c41689a50ba6072c27d801100a6006433d801b041a28bc9628eab1a09006e10b8ed306fe209200cc25d003600e4172806e801f001c0da8007001e469c002800d173e20b44d28aa91742061400085d1081e006c00c802380a60b946fa400f800a0034003813500762e7c4d2800f0ba2103c00d8229082a004480e833900a645b2007c00d000e04d44d2803b000a174c27d801100a63b9c554800100922e7c7558cd3046e3434207801b05ca01641514005802a3b9c0028499000e054c2799101045250da002c021002a00140068003000e469c00740218176001a007cba5134a2aa45d08185000217440bc8ddf258a28ba002c003000e003c00a8004801f04d49f440058006001c002826127d1001600680070ba6140400289a5155201ac5d0400d80060a9400793e9001e003400ac00704ba054c2e9821702ea12ec0c88022801b003c0068069050600ac1528003000e1bbc00a80210052174c0bc802f006e08bc31e86ab1dae201201bc0031ece3d6c37640298042001c152800d0dde003c01580031d5617440bc803f005e01d46c980ed1b8900860038015234e0a9400686ef001e00ac001808d02b202542728759098a0a8c37681790a86126c017910707fa10541fb80430dd6174487983ed213a2aea00ac00d001e3b9c003815309e604ac880400f801a01a414185d9054a000c003801504ba174420786ef0016003c0148021036100c6003825d1dcd00a600182a5001a01a42ec8283000e0054207800b001e08bc12e86ef0ba200ac049808d05463b9c6f8828d15de07fc039400f801e1aaa012c229045e001c20785d104ba000c272917101c6008401283fd002d008620a8338803310540084015800e103c00385d31d5600ac00a803b09f6004402980030032085c01c801d1a1e0fb408a809703fe341200cc0070ba6005427d8eab005600ec0088053001a0a9400186ef003201d4049820d054633040b881770be208b43f340198036001c2e984fb00220a9400181ff005e320c08a805102ee343c6458eef0b1a4e0c6354015800e000c84a400f90de180c43a400d800e000c007800d0ba60864996807b0a0e106c00a85b300423ab400c8c20804301047af85af0c163f440514019801a003c053802b1d5a01340c28ac8802b001c00185d304324cb403d85070836006c0058041017216e450983cd1d5a0fac36b86ff184a307c8138c20801b00640bc8219001e001c00a8003054a008484883fd014e0ffc047809701261744015800d02ba005c16984150e910086015802903fe00640078007002a174405382a502f20034010805d011a365c6e380e9045e35ca010c0070ba208bc03980a704320082014c019000600a40bc8c828053000c01580a7001e065400385d1190e2bbc0c28015191621d438b828b054a00a40468dc3038e3ab4612402999fa08bc8968d710df203ac342823a8033001c207801b001e000c00a8717051600ac152820d00ee00a4018803c802b086408380070ba2029c007819500560a940018037002a2ba46418c7f030a07fc6ef8093041a370c0228ede802b001c01b8019081e0a942a380fb001e10540538219002251d480e80150116393a022c17704320a047568f59020639343cc932501b500662de87830516001c2e880a7001e065401582a5000608341a0802f00323ab47ac80451962377c0c28aef140a0abc80b4045990e29dc17a891318cd0066001802b005e0a9410680070ba2003c0538159003100de00385d1014e003c0ca802b054a000c0db820d068200dc0ac8045005e006600c8c8700f24c72017c1ff03f229ea00cc02b054a0564001820d000e17446e381c7005e0062022c159041a2ba463f8edf029636fa01bc1b9000e174410c8037018e03340558798806f001c75681b704324fbc3c58ed900ae00dc02285b90a4617bc04083fd012a005a022c003000e16cca1b8017004b10541e5400f814e0864003800f0d6e02bc14b80c2801f001c053802b054a000c022804f0b66003c0ac8ead00ee009499685d11dce13a42ab8c1f184a428c61140258432047408985eb03ae0a02007c04f008a029c001800700aa3ab403b8025009613ec32c8339001d012e003840f0432038c2d98003082a50dc00890c30d5d00960bb8007265a03842e8817105ae0092007c007014e103c10c80e300763be400785d109f650c40258010801f16cc007800680ab013c2d98007014e103c02a932d0ba20fe427a40558082284a027c045000e103c00d802b0076086415285b9009e105400385d1014e43bc10c85b9081e0a940018011201e13b42ab8339203a00541e58095012e3ab487a81c71dbe428c77d404f800e029c20782190006174c024932d09f6187c0088059003e0b9476f404580560a94001800702f2083403b802917fa0a2c0188045007b0f8c00585bf007a22d2018c2a502b217546458efb03fe328a015c2a50006001c009803113c601544bd80090016006c2df804f02f21adc4b4802b023e2794143928b0baa070c034404f800e000c00980090016006c4f0804f0bb20a0c06f84150165016600384fb09e617440018219265a0ce400e801f0c3a343c09f815e80ab00c44f182a50006004c003825d042e)) (q (ReplayFast.packedGroup 5 0x1ef446188f511e6008c35f81c10e561e140c293b0801f08bc00385d104c2000c036833d01ce0572005c00104521dbc19c80310012001c2e88261000605e40ad800b03e21ae41e580950eb202a401690f4801702cc0cb81fb25c10026004800d0002001c20785d104c20014001822f045200c419c800b00221dbc00b800f012a025c37784e50c7a116c03e808b21ea00940e38edf0e561f0a007c00b0022000419c80310012001c2e882610006005c1e580971d5a01940c58e1d0662342a005c001067200c4114822f00120034003840f001617441308005000605e40ba8f5b041a003c92f807725be46f40ac85b3201e18f4204807d004e027422d90f506660f840e3400f800e00041308003045217440048f5b001a4b7c24c86ec80130004003840f0452056c80e40018006001c2e9800f026a13cc27d80111d560054004800100da0304106826b0c910006003800f026a00342e984fb0012000416184f300a23a2c0c3830b06e20ca45f240018012004c0068007001e04d477380010ba63aac27984fb0022056400c8ce70332371404b913708c20daa00cc009002a001c2e9800f09e613ec0088135000a000c0e38edf05f61f0a00ac007081e003400385d3001e3aac09a8049002613cc27d801100a6334c77380010992001400a8019000e174c00784fb09e600440068135009200140018219265a016400f82e5028e2dd475688f28033001c2e9800f09f6003409a8ee71d5613cc008800300320864996901d003a007c6d683ed1dbe01dc74586588033003400385d3001e3aac09a8049002613cc27d801100a6334c77380010992001400ac0151a260eb478382a31a1900560078007001a04d42e98eab009202542728cc107ee08b482d855a8027001c2e9800f09e613ec008800d026a01240028003002601f41d980090016059c00d80151326269c141804712f900560018013002a006200dc07d000e174c27984fb002204d40018219265a016400f8147022100661d9898d130e42dc3788fc2802b000c009853b0bb23a64142828312be2244745899e801f001c0019095000e174c2618021001a003c00385d30a02131416180030eb2196419c8049000a05e400a83ed004e4c2474884bb00f608b49a48409198206241ac845b027e2ef41ba8372802b403ca3a8fe50032150c10c852e801f00340108049000e174c2808159001e16d410d821d04320ce40bc84c1098605f411685eb1982009c00a82dd1d1a00641f683792691006600183fd212100560108003000e00342e98501001e0ce4024817902b208b41068032801f001c03d85d2801b0054003825d0ba6085c00181b50396) (q (ReplayFast.packedGroup 1 0x9840068005000600240f8822f045200c419c876f0016004480e8017079602540078e8b1d2e3ee40328383285243d465d81c71dbe455c0ff81f70c42) (ReplayFast.packedGroup 0 0x1c2098007082a001c000840f0ba2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31715 : (runProg 6 (evenMask 217) (s31715,get4 s31715 0) p31715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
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
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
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
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h72 h76 h82 h84 h90 h94 h107 h108 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31715 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4803 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1205 u8 8),(R Z5211 u38 38),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5703,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3322,(R Z7641 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z316 7),(R Z4894 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5300,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 Z2491 108),Z5839,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3545⟩,⟨⟨Z625,(R Z4989 u14 14),Z625,Z625⟩,⟨Z1754,Z5509,Z1754,Z1754⟩,⟨Z2706,(R Z6819 u28 28),Z2706,Z2706⟩,Z3782⟩,⟨⟨Z917,(R Z5098 u84 84),Z917,Z917⟩,⟨Z1962,(R Z5605 u38 38),Z1962,Z1962⟩,⟨(R Z2902 u64 64),Z7185,(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z4321⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4822 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1276 121),Z5231,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2300,(R Z5733 u38 38),Z2300,Z2300⟩,⟨Z3372,(R Z7716 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4917 u14 14) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u127 Z1592 127),Z5431,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2544 121),Z6031,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3616⟩,⟨⟨(R Z699 u94 94),(R (R Z5009 u14 14) u38 38),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1791 u43 43),Z5529,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2757,(R Z6876 u52 52),Z2757,Z2757⟩,Z3826⟩,⟨⟨Z1023,(R Z5117 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z5633,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R (R Z7255 u28 28) u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4547 u38 38)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4844 u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1365 u28 28),Z5251,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2351 62),Z5763,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3425,(R Z7806 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R Z462 u14 14),(R Z4952 u14 14),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1659,Z5451,Z1659,Z1659⟩,⟨(R u82 Z2599 82),(R Z6738 u28 28),(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3663⟩,⟨⟨Z764,(R Z5037 u14 14),Z764,Z764⟩,⟨Z1850,Z5559,Z1850,Z1850⟩,⟨(R u126 Z2800 126),(R Z6899 u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3861⟩,⟨⟨(R Z1074 u69 69),(R (R Z5141 u38 38) u84 84),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2070,(R Z5656 u38 38),Z2070,Z2070⟩,⟨(R u57 Z3020 57),(R Z7413 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4740 u14 14) u38 38) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4864 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u90 Z1433 90),Z5271,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2423 u43 43),Z5784,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3503⟩,⟨⟨(R Z518 u43 43),(R Z4971 u14 14),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1712,Z5471,Z1712,Z1712⟩,⟨Z2652,(R Z6777 u52 52),Z2652,Z2652⟩,Z3737⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5061 u84 84),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1894 u38 38),Z5584,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2832,Z7042,Z2832,Z2832⟩,(R Z3989 u76 76)⟩,⟨⟨(R u7 Z1135 7),(R Z5172 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z5683,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3191 62),(R Z7588 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4764 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4808 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u72 Z1224 72),Z5217,(R u72 Z1224 72),(R u72 Z1224 72)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z5711 u38 38),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3328,(R Z7671 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u72 (R u71 Z363 71) 72),(R Z4901 u76 76),(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨(R (R Z1521 u14 14) u26 26),Z5308,(R (R Z1521 u14 14) u26 26),(R (R Z1521 u14 14) u26 26)⟩,⟨(R u57 Z2512 57),Z5845,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3575⟩,⟨⟨Z644,(R Z4995 u14 14),Z644,Z644⟩,⟨Z1758,Z5514,Z1758,Z1758⟩,⟨(R Z2716 u84 84),Z6832,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3787⟩,⟨⟨Z940,(R Z5103 u84 84),Z940,Z940⟩,⟨Z1969,Z5611,Z1969,Z1969⟩,⟨Z2910,(R Z7192 u28 28),Z2910,Z2910⟩,(R Z4469 u38 38)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4827 u38 38) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5236 u38 38),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2320,(R Z5738 u38 38),Z2320,Z2320⟩,⟨Z3382,(R Z7741 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z421 65),(R Z4923 u14 14),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5436,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u121 Z2551 121),(R Z6443 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3620⟩,⟨⟨(R Z704 u94 94),(R Z5015 u14 14),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u107 Z1805 107),(R Z5535 u38 38),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2766 u125 125),Z6885,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3830⟩,⟨⟨Z1030,(R Z5122 u84 84),Z1030,Z1030⟩,⟨(R u7 Z1997 7),Z5638,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2944 57),(R Z7276 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4849 u38 38) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1373,Z5255,Z1373,Z1373⟩,⟨(R u126 Z2380 126),Z5768,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3437,(R Z7817 u52 52),Z3437,Z3437⟩⟩,⟨⟨Z473,(R Z4956 u14 14),Z473,Z473⟩,⟨(R u1 Z1674 1),(R Z5457 u38 38),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2613,Z6747,Z2613,Z2613⟩,Z3690⟩,⟨⟨(R (R Z779 u8 8) u14 14),(R Z5042 u14 14),(R (R Z779 u8 8) u14 14),(R (R Z779 u8 8) u14 14)⟩,⟨(R u108 Z1855 108),Z5564,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u126 Z2809 126),(R Z6961 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3866⟩,⟨⟨Z1079,(R (R Z5145 u38 38) u84 84),Z1079,Z1079⟩,⟨(R u72 Z2076 72),(R Z5660 u38 38),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7445 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,(R (R Z4746 u14 14) u76 76)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R Z4877 u76 76),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1461,Z5275,Z1461,Z1461⟩,⟨(R u127 Z2430 127),Z5819,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3509⟩,⟨⟨Z547,(R Z4975 u14 14),Z547,Z547⟩,⟨(R Z1735 u38 38),Z5488,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2661 u123 123),Z6786,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3754⟩,⟨⟨(R u65 Z851 65),(R Z5066 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1905,Z5591,Z1905,Z1905⟩,⟨(R Z2850 u63 63),Z7071,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4099 u14 14)⟩,⟨⟨(R u7 Z1143 7),(R Z5178 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u44 44),Z5688,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 Z3207 126),(R Z7592 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4770 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4813 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1248 57),Z5222,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5715 u38 38),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3339,(R Z7689 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R (R Z4908 u14 14) u84 84),(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨Z1556,(R Z5420 u38 38),Z1556,Z1556⟩,⟨(R u57 Z2521 57),Z5855,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3593⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4999 u14 14),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1762,Z5518,Z1762,Z1762⟩,⟨Z2729,(R Z6841 u28 28),Z2729,Z2729⟩,Z3803⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5108 u84 84),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1974,Z5615,Z1974,Z1974⟩,⟨(R Z2925 u128 128),Z7227,(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z4501⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4833 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5241,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2336,(R Z5743 u38 38),Z2336,Z2336⟩,⟨Z3388,(R Z7749 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z428 65),(R Z4927 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5440,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2581 u52 52),(R Z6527 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3642⟩,⟨⟨(R u7 Z714 7),(R Z5019 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1822,(R Z5539 u38 38),Z1822,Z1822⟩,⟨(R Z2771 u125 125),Z6890,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3835⟩,⟨⟨Z1049,(R (R Z5127 u38 38) u84 84),Z1049,Z1049⟩,⟨Z2038,Z5643,Z2038,Z2038⟩,⟨(R u57 Z2948 57),Z7302,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4695⟩⟩,⟨⟨⟨Z155,(R (R Z4854 u38 38) u76 76),Z155,Z155⟩,⟨Z1381,(R Z5261 u38 38),Z1381,Z1381⟩,⟨(R u126 Z2390 126),Z5772,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,(R Z7825 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u90 Z485 90),(R Z4961 u14 14),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1694 65),(R Z5461 u38 38),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2637 u52 52),Z6753,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3696⟩,⟨⟨(R u72 Z798 72),(R Z5048 u14 14),(R u72 Z798 72),(R u72 Z798 72)⟩,⟨(R u108 Z1861 108),Z5569,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u126 Z2816 126),(R Z6990 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3875⟩,⟨⟨(R Z1102 u18 18),(R Z5151 u84 84),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5666,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u108 Z3117 108),(R Z7452 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R (R Z4751 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4884 u76 76),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1472,Z5289,Z1472,Z1472⟩,⟨Z2463,Z5824,Z2463,Z2463⟩,Z3519⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4980 u14 14) u38 38),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1741,Z5492,Z1741,Z1741⟩,⟨Z2693,Z6806,Z2693,Z2693⟩,Z3759⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z5070 u84 84),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5595,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u127 Z2856 127),(R Z7105 u52 52),(R u127 Z2856 127),(R u127 Z2856 127)⟩,Z4201⟩,⟨⟨Z1182,(R Z5183 u84 84),Z1182,Z1182⟩,⟨(R u108 Z2175 108),Z5693,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z7603 u52 52),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,(R Z4777 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4818 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5227,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u108 Z2280 108),(R Z5728 u38 38),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3353,(R Z7703 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4913 u14 14) u84 84),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1579 u63 63),Z5426,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2535 121),Z5864,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3610⟩,⟨⟨Z683,(R (R Z5005 u14 14) u38 38),Z683,Z683⟩,⟨(R Z1787 u43 43),Z5524,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2741,(R Z6854 u52 52),Z2741,Z2741⟩,Z3818⟩,⟨⟨Z976,(R Z5112 u84 84),Z976,Z976⟩,⟨(R u7 Z1984 7),Z5628,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2930 u128 128),Z7247,(R Z2930 u128 128),(R Z2930 u128 128)⟩,(R Z4535 u38 38)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4838 u38 38) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1359,Z5245,Z1359,Z1359⟩,⟨(R Z2345 u125 125),(R Z5748 u38 38),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3415,(R Z7774 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z440,(R Z4932 u14 14),Z440,Z440⟩,⟨(R (R Z1654 u94 94) u128 128),Z5446,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2589,Z6723,Z2589,Z2589⟩,Z3649⟩,⟨⟨(R u7 Z722 7),(R Z5032 u14 14),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1845,Z5545,Z1845,Z1845⟩,⟨(R u62 Z2781 62),Z6894,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3854⟩,⟨⟨Z1067,(R Z5134 u84 84),Z1067,Z1067⟩,⟨(R Z2055 u8 8),Z5648,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7355 u28 28),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,(R (R Z4736 u14 14) u76 76)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4860 u76 76),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1393 u123 123),(R Z5265 u38 38),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2396,Z5777,Z2396,Z2396⟩,⟨Z3471,(R Z7840 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z496,(R Z4966 u14 14),Z496,Z496⟩,⟨(R u65 Z1701 65),Z5467,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,(R Z6762 u52 52),Z2645,Z2645⟩,Z3713⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z5054 u14 14),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1871,Z5575,Z1871,Z1871⟩,⟨Z2826,(R Z7020 u52 52),Z2826,Z2826⟩,Z3879⟩,⟨⟨(R u82 Z1115 82),(R Z5165 u84 84),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5670,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7578 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R (R Z4757 u38 38) u76 76) u84 84)⟩⟩,⟨⟨⟨Z293,(R Z4889 u76 76),Z293,Z293⟩,⟨Z1490,Z5294,Z1490,Z1490⟩,⟨(R Z2478 u64 64),Z5832,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3528⟩,⟨⟨Z615,(R Z4985 u14 14),Z615,Z615⟩,⟨Z1750,Z5497,Z1750,Z1750⟩,⟨Z2698,Z6812,Z2698,Z2698⟩,Z3775⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z5092 u84 84),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1952,(R Z5601 u38 38),Z1952,Z1952⟩,⟨Z2888,(R (R Z7135 u28 28) u52 52),Z2888,Z2888⟩,Z4231⟩,⟨⟨Z1193,(R Z5190 u84 84),Z1193,Z1193⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5698,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3317,Z7624,Z3317,Z3317⟩,(R Z4782 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4805 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1207 u8 8),Z5212,(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨(R u107 Z2226 107),Z5705,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3325,(R Z7647 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z4896 u76 76),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u62 Z1504 62),Z5301,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2504 u128 128),Z5840,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3547⟩,⟨⟨Z631,(R (R Z4991 u14 14) u38 38),Z631,Z631⟩,⟨Z1755,(R Z5510 u38 38),Z1755,Z1755⟩,⟨Z2709,(R Z6827 u52 52),Z2709,Z2709⟩,Z3783⟩,⟨⟨Z922,(R Z5099 u84 84),Z922,Z922⟩,⟨Z1965,(R Z5606 u38 38),Z1965,Z1965⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7186 u52 52),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z4403⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4823 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1277 121),Z5232,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,(R Z5734 u38 38),Z2310,Z2310⟩,⟨Z3373,Z7717,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4918 u14 14) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1600 u79 79) u87 87),(R Z5432 u38 38),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u121 Z2547 121),Z6307,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3617⟩,⟨⟨(R Z701 u94 94),(R (R Z5010 u14 14) u38 38),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u107 Z1793 107),Z5530,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2758,(R Z6881 u52 52),Z2758,Z2758⟩,Z3827⟩,⟨⟨Z1025,(R Z5119 u84 84),Z1025,Z1025⟩,⟨(R u7 Z1993 7),Z5634,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R Z7256 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4561⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4845 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1366 u28 28),Z5252,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2354 62),Z5764,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3427,(R Z7810 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R Z4953 u14 14),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨(R u1 Z1663 1),Z5452,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u82 Z2602 82),Z6740,(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3665⟩,⟨⟨Z765,(R Z5038 u14 14),Z765,Z765⟩,⟨(R u108 Z1852 108),Z5560,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u126 Z2803 126),Z6900,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3862⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R (R Z5142 u38 38) u84 84),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u72 Z2071 72),(R Z5657 u38 38),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u57 Z3022 57),(R Z7421 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4741 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4865 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5272,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2426 u43 43) u63 63),Z5786,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3505⟩,⟨⟨(R Z519 u43 43),(R Z4972 u14 14),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1720,Z5481,Z1720,Z1720⟩,⟨Z2655,Z6781,Z2655,Z2655⟩,Z3738⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z5062 u38 38) u84 84),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R Z1895 u38 38),(R Z5587 u38 38),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2838,(R Z7043 u28 28),Z2838,Z2838⟩,(R Z3991 u76 76)⟩,⟨⟨(R u7 Z1137 7),(R Z5173 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z5684,Z2136,Z2136⟩,⟨(R u62 Z3192 62),(R Z7589 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩,(R (R Z4765 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4809 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u72 Z1228 72),Z5218,(R u72 Z1228 72),(R u72 Z1228 72)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5712 u38 38),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3333,Z7672,Z3333,Z3333⟩⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R (R Z4904 u14 14) u84 84),(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨Z1553,Z5310,Z1553,Z1553⟩,⟨(R u57 Z2515 57),Z5847,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3579⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4996 u14 14),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1759,Z5515,Z1759,Z1759⟩,⟨(R Z2717 u84 84),(R Z6837 u52 52),(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3789⟩,⟨⟨Z943,(R (R Z5104 u38 38) u84 84),Z943,Z943⟩,⟨Z1971,Z5612,Z1971,Z1971⟩,⟨Z2911,(R Z7200 u52 52),Z2911,Z2911⟩,(R Z4471 u38 38)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4828 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1317 90),Z5237,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2325,(R Z5739 u38 38),Z2325,Z2325⟩,⟨Z3384,(R Z7743 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z422 65),(R Z4924 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5437,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2556,(R Z6493 u28 28),Z2556,Z2556⟩,Z3632⟩,⟨⟨(R u7 Z707 7),(R Z5016 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5536 u38 38),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R Z2767 u125 125),Z6886,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3831⟩,⟨⟨Z1032,(R Z5123 u84 84),Z1032,Z1032⟩,⟨Z2030,Z5639,Z2030,Z2030⟩,⟨(R u57 Z2945 57),(R Z7285 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4657⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4851 u38 38) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1375,Z5256,Z1375,Z1375⟩,⟨(R u126 Z2382 126),Z5769,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3441,Z7818,Z3441,Z3441⟩⟩,⟨⟨(R u90 Z476 90),(R Z4958 u14 14),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u1 Z1675 1),(R Z5458 u38 38),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2632,Z6748,Z2632,Z2632⟩,Z3691⟩,⟨⟨(R (R Z780 u8 8) u14 14),(R Z5043 u14 14),(R (R Z780 u8 8) u14 14),(R (R Z780 u8 8) u14 14)⟩,⟨Z1856,Z5566,Z1856,Z1856⟩,⟨(R u126 Z2812 126),(R Z6969 u52 52),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3868⟩,⟨⟨(R Z1098 u18 18),(R (R Z5146 u38 38) u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R Z2077 u103 103),(R Z5661 u38 38),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7446 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4747 u14 14) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R Z4879 u76 76),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1469,Z5285,Z1469,Z1469⟩,⟨(R u127 (R u107 Z2433 107) 127),Z5820,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3510⟩,⟨⟨Z548,(R Z4976 u14 14),Z548,Z548⟩,⟨Z1736,Z5489,Z1736,Z1736⟩,⟨(R Z2663 u123 123),Z6787,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3756⟩,⟨⟨(R u65 Z853 65),(R Z5067 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1914,Z5592,Z1914,Z1914⟩,⟨(R Z2851 u63 63),(R Z7072 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4103 u14 14)⟩,⟨⟨(R u7 Z1146 7),(R Z5179 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2159 u44 44),Z5689,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7594 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,(R Z4771 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4814 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1253 57),Z5223,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5725 u38 38),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3341,(R Z7690 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R (R Z4909 u14 14) u84 84),(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨Z1558,Z5421,Z1558,Z1558⟩,⟨(R u57 Z2522 57),Z5857,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3594⟩,⟨⟨Z679,(R Z5000 u14 14),Z679,Z679⟩,⟨Z1763,Z5519,Z1763,Z1763⟩,⟨Z2731,(R Z6843 u28 28),Z2731,Z2731⟩,Z3805⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5109 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1975,Z5625,Z1975,Z1975⟩,⟨(R Z2926 u128 128),(R Z7238 u28 28),(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z4503⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4834 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1341,Z5242,Z1341,Z1341⟩,⟨Z2339,(R Z5744 u38 38),Z2339,Z2339⟩,⟨Z3390,(R (R Z7752 u28 28) u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z430 65),(R Z4929 u14 14),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1637,Z5441,Z1637,Z1637⟩,⟨(R (R Z2582 u18 18) u52 52),(R (R Z6561 u28 28) u52 52),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3644⟩,⟨⟨(R u7 Z716 7),(R Z5029 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1825,(R Z5540 u38 38),Z1825,Z1825⟩,⟨Z2772,(R Z6891 u28 28),Z2772,Z2772⟩,Z3837⟩,⟨⟨Z1054,(R Z5128 u84 84),Z1054,Z1054⟩,⟨Z2047,Z5644,Z2047,Z2047⟩,⟨(R u121 Z2961 121),Z7306,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4699⟩⟩,⟨⟨⟨Z161,(R (R Z4855 u38 38) u76 76),Z161,Z161⟩,⟨(R Z1389 u123 123),(R Z5262 u38 38),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u126 Z2391 126),Z5774,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3449,Z7826,Z3449,Z3449⟩⟩,⟨⟨(R u90 Z486 90),(R Z4962 u14 14),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1695 65),(R Z5462 u38 38),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2640,(R Z6754 u28 28),Z2640,Z2640⟩,Z3708⟩,⟨⟨(R u72 Z799 72),(R Z5049 u14 14),(R u72 Z799 72),(R u72 Z799 72)⟩,⟨(R u108 Z1862 108),Z5570,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u126 Z2818 126),(R Z6996 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3876⟩,⟨⟨(R u82 Z1103 82),(R Z5153 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u121 Z2115 121),Z5667,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),(R Z7466 u52 52),(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩,(R (R Z4753 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u72 Z288 72),(R Z4885 u76 76),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1484,Z5290,Z1484,Z1484⟩,⟨Z2469,Z5825,Z2469,Z2469⟩,Z3522⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4981 u14 14),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1743,Z5494,Z1743,Z1743⟩,⟨Z2694,Z6807,Z2694,Z2694⟩,Z3760⟩,⟨⟨(R u82 Z897 82),(R Z5071 u84 84),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R Z1922 u69 69),Z5596,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u127 Z2862 127),(R Z7126 u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩,Z4203⟩,⟨⟨Z1183,(R Z5185 u84 84),Z1183,Z1183⟩,⟨(R u108 Z2177 108),Z5694,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7609,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,(R Z4778 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4819 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5228,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 Z2282 108),(R Z5729 u38 38),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3355,Z7705,Z3355,Z3355⟩⟩,⟨⟨Z387,(R (R Z4914 u14 14) u84 84),Z387,Z387⟩,⟨Z1580,Z5427,Z1580,Z1580⟩,⟨(R u121 Z2538 121),Z5869,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3613⟩,⟨⟨Z685,(R (R Z5006 u14 14) u38 38),Z685,Z685⟩,⟨Z1788,Z5525,Z1788,Z1788⟩,⟨Z2744,(R Z6861 u52 52),Z2744,Z2744⟩,Z3823⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5113 u84 84),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1986 7),Z5629,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2933 57),(R Z7249 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4539 u38 38)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4839 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1362 u28 28),(R Z5247 u38 38),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2346 u125 125),(R Z5750 u38 38),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3417,(R Z7780 u52 52),Z3417,Z3417⟩⟩,⟨⟨Z444,(R Z4933 u14 14),Z444,Z444⟩,⟨(R (R Z1655 u94 94) u128 128),Z5447,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u82 Z2590 82),(R Z6729 u52 52),(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3651⟩,⟨⟨(R u7 Z723 7),(R Z5033 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u108 Z1846 108),Z5547,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 Z2783 62),Z6895,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3858⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5135 u84 84),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2067,Z5650,Z2067,Z2067⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7357 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4737 u14 14) u76 76)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4861 u76 76),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u90 Z1421 90),(R Z5266 u38 38),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2401,Z5779,Z2401,Z2401⟩,⟨Z3472,(R Z7846 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z499,(R Z4967 u14 14),Z499,Z499⟩,⟨(R u65 Z1703 65),Z5468,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,Z6763,Z2646,Z2646⟩,Z3715⟩,⟨⟨Z811,(R Z5058 u84 84),Z811,Z811⟩,⟨Z1885,Z5579,Z1885,Z1885⟩,⟨Z2828,(R Z7034 u52 52),Z2828,Z2828⟩,Z3881⟩,⟨⟨(R u82 Z1121 82),(R Z5166 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5680,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3181 62),Z7580,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4760 u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4890 u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5295,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5833,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3530⟩,⟨⟨Z618,(R Z4986 u14 14),Z618,Z618⟩,⟨Z1751,Z5500,Z1751,Z1751⟩,⟨Z2700,Z6815,Z2700,Z2700⟩,Z3776⟩,⟨⟨(R u82 Z909 82),(R Z5095 u84 84),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1955,(R Z5602 u38 38),Z1955,Z1955⟩,⟨Z2894,(R Z7156 u52 52),Z2894,Z2894⟩,Z4235⟩,⟨⟨Z1195,Z5208,Z1195,Z1195⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5699,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3318,(R Z7625 u52 52),Z3318,Z3318⟩,(R Z4800 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4806 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u72 Z1222 72),Z5215,(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨(R u107 Z2228 107),(R Z5709 u38 38),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3326,(R (R Z7650 u28 28) u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u72 (R u71 Z361 71) 72),(R Z4898 u76 76),(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨(R u62 Z1509 62),Z5304,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2507,Z5841,Z2507,Z2507⟩,Z3572⟩,⟨⟨Z632,(R Z4992 u14 14),Z632,Z632⟩,⟨Z1756,Z5511,Z1756,Z1756⟩,⟨(R Z2714 u84 84),(R Z6829 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3784⟩,⟨⟨Z926,(R Z5100 u84 84),Z926,Z926⟩,⟨Z1966,Z5609,Z1966,Z1966⟩,⟨Z2905,Z7189,Z2905,Z2905⟩,Z4421⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4824 u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1279 121),Z5233,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2316,(R Z5735 u38 38),Z2316,Z2316⟩,⟨Z3375,(R Z7725 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4919 u14 14) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R u121 Z2548 121),Z6405,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3618⟩,⟨⟨(R Z702 u94 94),(R Z5013 u14 14),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1794,(R Z5532 u38 38),Z1794,Z1794⟩,⟨Z2761,(R Z6883 u52 52),Z2761,Z2761⟩,Z3828⟩,⟨⟨Z1027,(R Z5120 u84 84),Z1027,Z1027⟩,⟨(R u7 Z1995 7),Z5635,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2942 57),Z7262,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4563⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4846 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1369,Z5253,Z1369,Z1369⟩,⟨(R u62 Z2360 62),Z5765,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3428,Z7811,Z3428,Z3428⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R Z4954 u14 14),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨(R u1 Z1666 1),(R Z5454 u38 38),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u82 Z2605 82),Z6741,(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3670⟩,⟨⟨Z768,(R Z5039 u14 14),Z768,Z768⟩,⟨(R u108 Z1853 108),Z5562,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 Z2806 126),(R Z6915 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3863⟩,⟨⟨Z1076,(R (R Z5143 u38 38) u84 84),Z1076,Z1076⟩,⟨(R u72 Z2072 72),(R Z5658 u38 38),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u57 Z3033 57),(R Z7434 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4744 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4866 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1447,Z5273,Z1447,Z1447⟩,⟨(R (R Z2427 u43 43) u63 63),Z5817,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3506⟩,⟨⟨(R u107 Z535 107),(R Z4973 u14 14),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1726,Z5482,Z1726,Z1726⟩,⟨Z2658,Z6782,Z2658,Z2658⟩,Z3739⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z5063 u84 84),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1902,Z5588,Z1902,Z1902⟩,⟨Z2848,(R Z7051 u52 52),Z2848,Z2848⟩,(R Z3997 u76 76)⟩,⟨⟨(R u7 Z1139 7),(R Z5174 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2141,Z5685,Z2141,Z2141⟩,⟨(R u62 Z3193 62),(R Z7590 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩,(R (R Z4766 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4810 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5219,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5713 u38 38),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3335,(R Z7685 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),(R (R Z4906 u14 14) u84 84),(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨Z1554,Z5418,Z1554,Z1554⟩,⟨(R u57 Z2516 57),Z5848,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3589⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4997 u14 14),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1760,Z5516,Z1760,Z1760⟩,⟨(R Z2718 u84 84),(R Z6839 u28 28),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3792⟩,⟨⟨Z958,(R Z5105 u84 84),Z958,Z958⟩,⟨Z1972,Z5613,Z1972,Z1972⟩,⟨Z2917,(R Z7217 u28 28),Z2917,Z2917⟩,Z4489⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4831 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5239,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2332,(R Z5740 u38 38),Z2332,Z2332⟩,⟨Z3385,(R (R Z7746 u28 28) u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z424 65),(R Z4925 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1630 u64 64),Z5438,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2560,(R Z6495 u28 28),Z2560,Z2560⟩,Z3635⟩,⟨⟨(R u7 Z710 7),(R Z5017 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1818,(R Z5537 u38 38),Z1818,Z1818⟩,⟨(R Z2769 u125 125),Z6888,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3832⟩,⟨⟨Z1041,(R Z5124 u84 84),Z1041,Z1041⟩,⟨Z2035,Z5640,Z2035,Z2035⟩,⟨(R u57 Z2946 57),(R Z7292 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4659⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4852 u38 38) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1378,(R Z5258 u38 38),Z1378,Z1378⟩,⟨(R u126 Z2384 126),Z5770,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3443,Z7820,Z3443,Z3443⟩⟩,⟨⟨(R u90 Z483 90),(R Z4959 u14 14),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1689 65),(R Z5459 u38 38),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u52 52),Z6749,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3692⟩,⟨⟨(R (R Z782 u8 8) u14 14),(R Z5044 u14 14),(R (R Z782 u8 8) u14 14),(R (R Z782 u8 8) u14 14)⟩,⟨(R u108 Z1858 108),Z5567,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u126 Z2813 126),Z6976,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3873⟩,⟨⟨Z1100,(R Z5149 u84 84),Z1100,Z1100⟩,⟨Z2083,Z5664,Z2083,Z2083⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7448 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R Z4748 u14 14) u76 76)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4880 u76 76),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1470,Z5286,Z1470,Z1470⟩,⟨(R u127 (R u107 Z2439 107) 127),Z5821,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3512⟩,⟨⟨Z551,(R Z4977 u14 14),Z551,Z551⟩,⟨Z1739,Z5490,Z1739,Z1739⟩,⟨(R Z2664 u123 123),(R Z6791 u52 52),(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3757⟩,⟨⟨(R u65 Z854 65),(R Z5068 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5593,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2852,(R Z7080 u52 52),Z2852,Z2852⟩,(R Z4111 u14 14)⟩,⟨⟨(R u7 Z1148 7),(R Z5180 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u44 44),Z5690,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3257 127),(R (R Z7595 u28 28) u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4772 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4815 u38 38) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1254 57),(R Z5224 u38 38),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5726 u38 38),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3351,(R Z7692 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),(R (R (R Z4910 u14 14) u38 38) u84 84),(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨Z1559,Z5424,Z1559,Z1559⟩,⟨(R u57 Z2524 57),Z5858,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3596⟩,⟨⟨Z680,(R (R Z5002 u14 14) u38 38),Z680,Z680⟩,⟨Z1764,(R Z5521 u38 38),Z1764,Z1764⟩,⟨Z2735,(R (R Z6846 u28 28) u52 52),Z2735,Z2735⟩,Z3806⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5110 u84 84),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1976,Z5626,Z1976,Z1976⟩,⟨(R Z2928 u128 128),Z7242,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4529 u38 38)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4835 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1352,Z5243,Z1352,Z1352⟩,⟨(R Z2342 u125 125),(R Z5745 u38 38),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3412,(R (R Z7757 u28 28) u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z431 65),(R Z4930 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1638,(R Z5443 u38 38),Z1638,Z1638⟩,⟨(R (R Z2584 u18 18) u52 52),Z6713,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3645⟩,⟨⟨(R u7 Z719 7),(R Z5030 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1831,Z5543,Z1831,Z1831⟩,⟨(R u62 Z2774 62),Z6892,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3839⟩,⟨⟨Z1056,(R Z5130 u84 84),Z1056,Z1056⟩,⟨(R (R Z2052 u8 8) u38 38),Z5645,(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,⟨(R u121 Z2962 121),(R Z7322 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4733 u14 14) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4856 u38 38) u76 76),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1390 u123 123),(R Z5263 u38 38),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u126 Z2393 126),Z5775,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3469,(R Z7830 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R Z488 u76 76),(R Z4963 u14 14),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1698 65),Z5465,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2642,Z6757,Z2642,Z2642⟩,Z3710⟩,⟨⟨Z800,(R Z5051 u14 14),Z800,Z800⟩,⟨(R u108 Z1864 108),Z5573,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2821,(R (R Z6999 u28 28) u52 52),Z2821,Z2821⟩,Z3877⟩,⟨⟨(R u82 Z1108 82),(R Z5154 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u121 Z2117 121),Z5668,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7472 u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4754 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u72 Z289 72),(R Z4886 u76 76),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1485,Z5292,Z1485,Z1485⟩,⟨(R (R Z2475 u44 44) u64 64),Z5826,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3524⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4983 u14 14),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1744,Z5495,Z1744,Z1744⟩,⟨Z2695,(R Z6808 u28 28),Z2695,Z2695⟩,Z3762⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z5089 u84 84),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5598 u38 38),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z7129 u28 28),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R Z4209 u38 38)⟩,⟨⟨Z1184,(R Z5187 u84 84),Z1184,Z1184⟩,⟨(R Z2187 u122 122),Z5695,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7610 u52 52),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,(R Z4780 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4820 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5229,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5730 u38 38),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3357,(R Z7710 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4915 u14 14) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u127 Z1583 127),Z5428,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2541 121),(R Z6023 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3614⟩,⟨⟨Z691,(R (R Z5007 u14 14) u38 38),Z691,Z691⟩,⟨(R Z1789 u43 43),Z5526,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2748,(R Z6867 u52 52),Z2748,Z2748⟩,Z3824⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5115 u84 84),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1987 7),Z5630,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2938 57),(R Z7250 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4543 u38 38)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4842 u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1363 u28 28),Z5248,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2347 u125 125),Z5761,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3422,Z7798,Z3422,Z3422⟩⟩,⟨⟨Z455,(R Z4934 u14 14),Z455,Z455⟩,⟨(R (R Z1656 u94 94) u128 128),Z5448,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u82 Z2593 82),Z6735,(R u82 Z2593 82),(R u82 Z2593 82)⟩,Z3653⟩,⟨⟨(R u7 Z725 7),(R Z5034 u14 14),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1847,Z5548,Z1847,Z1847⟩,⟨(R u62 Z2787 62),Z6896,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3859⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R (R Z5138 u38 38) u84 84),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2068,(R Z5653 u38 38),Z2068,Z2068⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7367,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4738 u14 14) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4862 u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u90 Z1424 90),Z5269,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2403,Z5780,Z2403,Z2403⟩,⟨Z3498,(R Z7852 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z514,(R (R Z4968 u14 14) u38 38),Z514,Z514⟩,⟨(R u65 Z1704 65),Z5469,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2649,Z6764,Z2649,Z2649⟩,Z3733⟩,⟨⟨(R u1 Z823 1),(R Z5059 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1888,Z5581,Z1888,Z1888⟩,⟨Z2829,(R Z7036 u52 52),Z2829,Z2829⟩,(R (R Z3977 u76 76) u84 84)⟩,⟨⟨(R Z1126 u94 94),(R Z5168 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5681,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 Z3182 62),Z7581,(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R (R Z4761 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4891 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5296,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 Z2485 108),Z5835,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3531⟩,⟨⟨(R Z620 u14 14),(R Z4987 u14 14),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1752,Z5503,Z1752,Z1752⟩,⟨Z2703,(R Z6816 u52 52),Z2703,Z2703⟩,Z3778⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5096 u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1956,(R Z5603 u38 38),Z1956,Z1956⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7165 u52 52),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z4237⟩,⟨⟨Z1197,Z5209,Z1197,Z1197⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5700,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3319,(R Z7633 u28 28),Z3319,Z3319⟩,(R Z4801 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4807 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1223,Z5216,Z1223,Z1223⟩,⟨(R u107 Z2233 107),(R Z5710 u38 38),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3327,(R Z7665 u52 52),Z3327,Z3327⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),(R Z4899 u76 76),(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨(R u62 Z1515 62),Z5307,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u57 Z2509 57),Z5844,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3574⟩,⟨⟨Z635,(R Z4994 u14 14),Z635,Z635⟩,⟨Z1757,Z5513,Z1757,Z1757⟩,⟨(R Z2715 u84 84),Z6831,(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3786⟩,⟨⟨Z938,(R Z5102 u84 84),Z938,Z938⟩,⟨Z1968,Z5610,Z1968,Z1968⟩,⟨Z2907,Z7191,Z2907,Z2907⟩,Z4451⟩⟩,⟨⟨⟨Z35,(R Z4826 u76 76),Z35,Z35⟩,⟨(R u121 Z1280 121),Z5235,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2318,(R Z5736 u38 38),Z2318,Z2318⟩,⟨Z3380,(R Z7736 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z418 65),(R Z4922 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1614,Z5435,Z1614,Z1614⟩,⟨(R u121 Z2550 121),Z6419,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3619⟩,⟨⟨(R Z703 u94 94),(R Z5014 u14 14),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u107 Z1799 107),(R Z5534 u38 38),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2764,Z6884,Z2764,Z2764⟩,Z3829⟩,⟨⟨Z1028,(R Z5121 u84 84),Z1028,Z1028⟩,⟨(R u7 Z1996 7),Z5636,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2943 57),(R Z7270 u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4649⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4847 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1372,Z5254,Z1372,Z1372⟩,⟨(R u126 Z2377 126),Z5766,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3430,(R Z7815 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4955 u14 14) u38 38),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u1 Z1672 1),(R Z5456 u38 38),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2607 u122 122),(R Z6746 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3689⟩,⟨⟨Z777,(R Z5040 u14 14),Z777,Z777⟩,⟨Z1854,Z5563,Z1854,Z1854⟩,⟨(R u126 Z2807 126),(R Z6944 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3864⟩,⟨⟨Z1078,(R (R Z5144 u38 38) u84 84),Z1078,Z1078⟩,⟨(R u72 Z2075 72),(R Z5659 u38 38),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z3071,(R Z7442 u52 52),Z3071,Z3071⟩,(R (R Z4745 u14 14) u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4876 u76 76),Z247,Z247⟩,⟨Z1450,Z5274,Z1450,Z1450⟩,⟨(R u107 Z2428 107),Z5818,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3508⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z4974 u14 14),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1732,Z5486,Z1732,Z1732⟩,⟨(R Z2660 u123 123),(R Z6783 u28 28),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3750⟩,⟨⟨(R u65 Z849 65),(R Z5065 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1903,Z5590,Z1903,Z1903⟩,⟨(R Z2849 u63 63),Z7069,(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z3999 u76 76)⟩,⟨⟨(R u7 Z1141 7),(R Z5175 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,Z5687,Z2145,Z2145⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7591 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩,(R Z4769 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4811 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1235,Z5220,Z1235,Z1235⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5714 u38 38),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3337,(R Z7688 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R (R Z4907 u14 14) u84 84),(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨Z1555,Z5419,Z1555,Z1555⟩,⟨(R u57 Z2518 57),Z5850,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3591⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4998 u14 14),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1761,Z5517,Z1761,Z1761⟩,⟨Z2719,(R Z6840 u28 28),Z2719,Z2719⟩,Z3801⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5107 u84 84),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1973,Z5614,Z1973,Z1973⟩,⟨Z2923,(R Z7225 u52 52),Z2923,Z2923⟩,Z4491⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4832 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5240,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2334,(R Z5741 u38 38),Z2334,Z2334⟩,⟨Z3386,(R Z7747 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4926 u14 14) u38 38),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5439,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2566,(R Z6525 u52 52),Z2566,Z2566⟩,Z3639⟩,⟨⟨(R u7 Z713 7),(R Z5018 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1819,(R Z5538 u38 38),Z1819,Z1819⟩,⟨(R Z2770 u125 125),Z6889,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3833⟩,⟨⟨Z1046,(R Z5125 u84 84),Z1046,Z1046⟩,⟨Z2036,Z5641,Z2036,Z2036⟩,⟨(R u57 Z2947 57),Z7296,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4675⟩⟩,⟨⟨⟨Z141,(R (R Z4853 u38 38) u76 76),Z141,Z141⟩,⟨Z1379,(R Z5260 u38 38),Z1379,Z1379⟩,⟨(R u126 Z2388 126),Z5771,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,Z7822,Z3445,Z3445⟩⟩,⟨⟨Z484,(R Z4960 u14 14),Z484,Z484⟩,⟨(R u65 Z1692 65),(R Z5460 u38 38),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u52 52),Z6752,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3694⟩,⟨⟨(R Z783 u8 8),(R Z5045 u14 14),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨(R u108 Z1859 108),Z5568,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z2815 126),Z6985,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3874⟩,⟨⟨(R Z1101 u18 18),(R Z5150 u84 84),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u57 Z2089 57),Z5665,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z7451 u28 28) u52 52),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,(R (R Z4749 u14 14) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),(R Z4883 u76 76),(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1471,Z5288,Z1471,Z1471⟩,⟨Z2454,Z5823,Z2454,Z2454⟩,Z3515⟩,⟨⟨Z557,(R Z4979 u14 14),Z557,Z557⟩,⟨Z1740,Z5491,Z1740,Z1740⟩,⟨(R Z2665 u123 123),Z6792,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3758⟩,⟨⟨(R u65 Z856 65),(R Z5069 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5594,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u127 Z2853 127),(R Z7097 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩,Z4195⟩,⟨⟨(R u7 Z1149 7),(R Z5181 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2173 108),Z5691,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7596 u28 28),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,(R Z4774 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4816 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5225,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 Z2279 108),(R Z5727 u38 38),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3352,(R (R Z7695 u28 28) u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R (R Z4911 u14 14) u84 84),(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨Z1564,Z5425,Z1564,Z1564⟩,⟨(R u57 Z2525 57),Z5860,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3604⟩,⟨⟨Z682,(R (R Z5004 u14 14) u38 38),Z682,Z682⟩,⟨Z1771,Z5522,Z1771,Z1771⟩,⟨Z2740,(R Z6847 u28 28),Z2740,Z2740⟩,Z3809⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5111 u84 84),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1981 7),Z5627,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2929 u128 128),(R Z7246 u52 52),(R Z2929 u128 128),(R Z2929 u128 128)⟩,(R Z4531 u38 38)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4836 u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1358,Z5244,Z1358,Z1358⟩,⟨(R Z2344 u125 125),(R Z5747 u38 38),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3413,(R (R Z7761 u28 28) u52 52),Z3413,Z3413⟩⟩,⟨⟨Z436,(R Z4931 u14 14),Z436,Z436⟩,⟨Z1640,Z5444,Z1640,Z1640⟩,⟨(R (R Z2586 u18 18) u52 52),Z6718,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3647⟩,⟨⟨(R u7 Z720 7),(R Z5031 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5544,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u62 Z2777 62),Z6893,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3841⟩,⟨⟨Z1058,(R Z5131 u84 84),Z1058,Z1058⟩,⟨(R (R Z2053 u8 8) u38 38),Z5647,(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,⟨(R u121 Z2963 121),(R Z7330 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4734 u14 14) u76 76)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4857 u38 38) u76 76),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1391 u123 123),(R Z5264 u38 38),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u126 Z2394 126),Z5776,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3470,Z7834,Z3470,Z3470⟩⟩,⟨⟨Z493,(R Z4964 u14 14),Z493,Z493⟩,⟨(R u65 Z1700 65),Z5466,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2643,Z6758,Z2643,Z2643⟩,Z3712⟩,⟨⟨(R u72 Z804 72),(R Z5052 u14 14),(R u72 Z804 72),(R u72 Z804 72)⟩,⟨Z1867,Z5574,Z1867,Z1867⟩,⟨Z2825,Z7017,Z2825,Z2825⟩,Z3878⟩,⟨⟨(R u82 Z1109 82),(R Z5155 u84 84),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u121 Z2119 121),Z5669,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7568 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4755 u76 76) u84 84)⟩⟩,⟨⟨⟨Z291,(R Z4887 u76 76),Z291,Z291⟩,⟨Z1487,Z5293,Z1487,Z1487⟩,⟨(R (R Z2477 u44 44) u64 64),Z5828,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3527⟩,⟨⟨Z599,(R Z4984 u14 14),Z599,Z599⟩,⟨Z1746,Z5496,Z1746,Z1746⟩,⟨Z2697,Z6810,Z2697,Z2697⟩,Z3763⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R Z5091 u38 38) u84 84),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1951,(R Z5600 u38 38),Z1951,Z1951⟩,⟨Z2878,(R Z7132 u28 28),Z2878,Z2878⟩,(R Z4211 u38 38)⟩,⟨⟨Z1189,(R Z5188 u84 84),Z1189,Z1189⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5696,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7616 u52 52),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,(R Z4781 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4821 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1274 121),Z5230,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2295,(R Z5732 u38 38),Z2295,Z2295⟩,⟨Z3359,Z7712,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4916 u14 14) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u127 Z1586 127),Z5429,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 Z2542 121),Z6029,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3615⟩,⟨⟨Z696,(R (R Z5008 u14 14) u38 38),Z696,Z696⟩,⟨(R Z1790 u43 43),Z5528,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2749,(R Z6872 u52 52),Z2749,Z2749⟩,Z3825⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R Z5116 u38 38) u84 84),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1990 7),Z5632,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),(R Z7252 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4545 u38 38)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4843 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1364 u28 28),Z5250,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2348,Z5762,Z2348,Z2348⟩,⟨Z3424,(R Z7801 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4935 u14 14),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5450,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u82 Z2596 82),Z6737,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3661⟩,⟨⟨Z758,(R Z5036 u14 14),Z758,Z758⟩,⟨Z1848,Z5549,Z1848,Z1848⟩,⟨(R u62 Z2790 62),Z6898,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3860⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R (R Z5140 u38 38) u84 84),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u72 Z2069 72),(R Z5655 u38 38),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7412,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4739 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4863 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1427,Z5270,Z1427,Z1427⟩,⟨Z2405,Z5783,Z2405,Z2405⟩,Z3501⟩,⟨⟨(R Z515 u43 43),(R Z4969 u14 14),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1706,Z5470,Z1706,Z1706⟩,⟨Z2651,Z6766,Z2651,Z2651⟩,Z3735⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5060 u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1893 u38 38),Z5582,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2831,Z7040,Z2831,Z2831⟩,(R (R Z3979 u76 76) u84 84)⟩,⟨⟨(R u7 Z1132 7),(R Z5169 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z5682,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3183 62),(R Z7586 u52 52),(R u62 Z3183 62),(R u62 Z3183 62)⟩,(R (R Z4762 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4892 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5299,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u108 Z2487 108),Z5838,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3534⟩,⟨⟨(R Z621 u14 14),(R Z4988 u14 14),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1753,Z5506,Z1753,Z1753⟩,⟨Z2704,Z6817,Z2704,Z2704⟩,Z3780⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z5097 u84 84),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1961,(R Z5604 u38 38),Z1961,Z1961⟩,⟨(R (R Z2900 u52 52) u64 64),Z7179,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z4239⟩,⟨⟨Z1200,Z5210,Z1200,Z1200⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5702,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3321,Z7636,Z3321,Z3321⟩,(R (R Z4802 u38 38) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31715 ok31715)
