import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s41131 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 8781560002974881234992) (lf 90117)) (node (lf 123705863938201) (lf 963870386285101084) (lf 123705863938201) (lf 123705863938201)) (node (lf 6912860231) (lf 8855392030659290234956) (lf 6912860231) (lf 6912860231)) (node (lf 130857454854342) (lf 972865490374623252) (lf 130857454854342) (lf 130857454854342))) (node (node (lf 774704907479523466) (lf 128654135877738) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 128104447402121) (lf 1026932876501614668) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302214727) (lf 9371981942711529554020) (lf 5302214727) (lf 5302214727)) (node (lf 132507192074449) (lf 7453340372176197894166) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 1080980468130512980) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 963882482523619404) (lf 16040452267) (lf 16040452267)) (node (lf 118761551708308) (lf 7305703361494888349704) (lf 118761551708308) (lf 118761551708308)) (node (lf 3244301) (lf 7453223284083444187168) (lf 3244301) (lf 3244301))) (node (node (lf 50031738707987) (lf 112162401091660) (lf 50031738707987) (lf 50031738707987)) (node (lf 1532077) (lf 1053958873251922004) (lf 1532077) (lf 1532077)) (node (lf 105785658228184424664121374) (lf 7305631306099873546252) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522881) (lf 999917875538673700) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3441021) (lf 1044943977952362558) (lf 1335443)) (node (lf 11476983971) (lf 8634040082585348653084) (lf 11476983971) (lf 11476983971)) (node (lf 5436383241) (lf 9371999943915899535436) (lf 5436383241) (lf 5436383241)) (node (lf 13355992209000575549514) (lf 7231979442191768993812) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 81605370723245044590002182) (lf 119858848129114) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267569981440010) (lf 1080987067146436704) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 909820591472197674) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 972891878788300822) (lf 811059) (lf 811059))) (node (node (lf 117108525703317) (lf 1035951068926492768) (lf 117108525703317) (lf 117108525703317)) (node (lf 797232803100295312) (lf 981902378591273046) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609976631447) (lf 972888579313844232) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227927) (lf 7453340377673756033056) (lf 3227927) (lf 3227927))) (node (node (lf 8043618172539877081226) (lf 954875281389813836) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551833775) (lf 1035951071812173920) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699579599) (lf 7453250294686092181516) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178833) (lf 1044946175365038118) (lf 3178833) (lf 3178833)))) (node (node (node (lf 188423) (lf 12215058567) (lf 999917877686157380) (lf 188423)) (node (lf 125905692598437) (lf 1035922483570327596) (lf 125905692598437) (lf 125905692598437)) (node (lf 129206375243971) (lf 9371999948313946046548) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826438324303) (lf 999917874464931860) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187857) (lf 112162400952396) (lf 1187857) (lf 1187857)) (node (lf 24741897609229) (lf 8412553061706957799468) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 7453115184498247565320) (lf 123709085556881) (lf 123709085556881)) (node (lf 3113082) (lf 8191075029336124031002) (lf 3113082) (lf 3113082))) (node (node (lf 100615985504407) (lf 1026906487148806172) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824083) (lf 1080987067951743072) (lf 12550824083) (lf 12550824083)) (node (lf 123159866687640) (lf 6493920523659648335884) (lf 123159866687640) (lf 123159866687640)) (node (lf 3211553) (lf 972888580924456992) (lf 3211553) (lf 3211553))) (node (node (lf 10537312397) (lf 1080983767537811546) (lf 10537312397) (lf 10537312397)) (node (lf 6644342851) (lf 8633995063081749282874) (lf 6644342851) (lf 6644342851)) (node (lf 123710025179297) (lf 7453367388276404027404) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162463) (lf 1044939578563608618) (lf 3162463) (lf 3162463)))) (node (node (node (lf 221195) (lf 100066028249116) (lf 1071978771601277022) (lf 221195)) (node (lf 127004935774371) (lf 112162401222732) (lf 127004935774371) (lf 127004935774371)) (node (lf 1495237412451287052) (lf 8855491115348650704982) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411994799) (lf 6493992586751244533782) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456905) (lf 981886982677020730) (lf 11879456905) (lf 11879456905)) (node (lf 3288719403) (lf 123157517598816) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 7231844327605877866504) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 7453340374375221149722) (lf 3227907) (lf 3227907))) (node (node (lf 119307280507017) (lf 981879286968041516) (lf 119307280507017) (lf 119307280507017)) (node (lf 1531963) (lf 1026922981836488762) (lf 1531963) (lf 1531963)) (node (lf 122060489179290) (lf 7674521151578461880332) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260715) (lf 972870989006585892) (lf 3260715) (lf 3260715))) (node (node (lf 14966595743) (lf 1053934682251280412) (lf 14966595743) (lf 14966595743)) (node (lf 6778691653) (lf 8412697184591615311930) (lf 6778691653) (lf 6778691653)) (node (lf 195719848296484) (lf 7453160227091591118868) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457383) (lf 972881984928333872) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 155659) (lf 3375481) (lf 127557845778480) (lf 155659)) (node (lf 1008894837821505688) (lf 1053942378832674844) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 118211393151171) (lf 8486466156383682871372) (lf 118211393151171) (lf 118211393151171)) (node (lf 130857387475110) (lf 6494019607249497178132) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 918828892453707914) (lf 1080958477629521964) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 128104984289417) (lf 981901278274338900) (lf 128104984289417) (lf 128104984289417)) (node (lf 7449731143) (lf 891787501265010696) (lf 7449731143) (lf 7449731143)) (node (lf 132507124957392) (lf 7453367393773962166294) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 7748434236364146507923) (lf 1035945568885194763) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 1035940076561678412) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641372183) (lf 7231979435594699227144) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 6494019613846566944800) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897410068490) (lf 123157517369440) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1417373) (lf 1008923976489762902) (lf 1417373) (lf 1417373)) (node (lf 123710025195727) (lf 1044923083875680268) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260743) (lf 972874287675736102) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 3359103) (lf 1044946176975650878) (lf 872488965)) (node (lf 1351717) (lf 8855473069064303984668) (lf 1351717) (lf 1351717)) (node (lf 180325276221448) (lf 8486466160781729382484) (lf 180325276221448) (lf 180325276221448)) (node (lf 131407411765419) (lf 7305793440084505690132) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433745) (lf 123157382692875) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 963869287847215148) (lf 129205167038635) (lf 129205167038635)) (node (lf 6510223437) (lf 127556503167044) (lf 6510223437) (lf 6510223437)) (node (lf 1720498) (lf 127557845565462) (lf 1720498) (lf 1720498))) (node (node (lf 954862087250813074) (lf 1080990363466727526) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1080961229026295952) (lf 1053959972629332054) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 999917878962176150) (lf 972891877848776712) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3162395) (lf 7305793446681575456800) (lf 3162395) (lf 3162395))) (node (node (lf 15944730714125) (lf 1008922874964869204) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019321196298398) (lf 1080989267109216356) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9371954918371161194654) (lf 7231916387398939181068) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3424597) (lf 127557845696550) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1237127) (lf 117657945858134) (lf 1044949476047454278) (lf 1237127)) (node (lf 1026915284316102818) (lf 102266662355002) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8043708269824413548682) (lf 8486484176279750525014) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110621361574202983892762670) (lf 7010456384819777716246) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5435957261) (lf 117659959124054) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292645) (lf 9371900847131911159852) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322190992) (lf 7453151213295266594824) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 14093884496544902529118) (lf 7010501423015074758682) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 118209782145171) (lf 12080971928) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517816152213) (lf 1080989266974998628) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909840411) (lf 7453151215494289850380) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195173) (lf 972891879459389472) (lf 3195173) (lf 3195173))) (node (node (lf 2214846487) (lf 1080987066072694880) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 8265096210403906191418) (lf 13356277955) (lf 13356277955)) (node (lf 123709958062240) (lf 972886380558991372) (lf 123709958062240) (lf 123709958062240)) (node (lf 3318163) (lf 7674755355251759988778) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1269899) (lf 1008892087766876188) (lf 1269899) (lf 1269899)) (node (lf 100617059360931) (lf 123157517500512) (lf 100617059360931) (lf 100617059360931)) (node (lf 112713566560397) (lf 9371954915616207143002) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773452463) (lf 6494019608349008805910) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14027202705) (lf 1080966174210916410) (lf 14027202705) (lf 14027202705)) (node (lf 3154468903) (lf 131953610621040) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 972865489569316872) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 1044942876024799258) (lf 3318163) (lf 3318163))) (node (node (lf 119307817394313) (lf 102266662223930) (lf 119307817394313) (lf 119307817394313)) (node (lf 11585104751532957909018) (lf 954875283403079756) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690034775) (lf 6272586616372495335436) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522861) (lf 972874287541518372) (lf 3522861) (lf 3522861))) (node (node (lf 12819095703) (lf 918833290499686428) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 8412724206189379584058) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369535652) (lf 7010456383720266088468) (lf 15369535652) (lf 15369535652)) (node (lf 3441003) (lf 7674728336952530599984) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548899) (lf 3473785) (lf 7453367415764194721854) (lf 548899)) (node (lf 1335331) (lf 8633913981795782049820) (lf 1335331) (lf 1335331)) (node (lf 963883583311200390) (lf 8855419052257054507084) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132506789388457) (lf 8781415872393642328084) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 647185) (lf 102266662084666) (lf 647185) (lf 647185)) (node (lf 1044931881915957384) (lf 981902377785966678) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14966989007) (lf 855760903269236748) (lf 14966989007) (lf 14966989007)) (node (lf 132506722107568) (lf 8781532967083465801750) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1243008891726479364) (lf 1035947770123173978) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11216124826914795126800) (lf 963886880570130516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104422856248573974) (lf 972881982243979272) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326223) (lf 7231916398394055458848) (lf 3326223) (lf 3326223))) (node (node (lf 120409073885339) (lf 131953610391664) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341791) (lf 1080981570527821910) (lf 4228341791) (lf 4228341791)) (node (lf 140202833862871) (lf 7453223273088327909388) (lf 140202833862871) (lf 140202833862871)) (node (lf 3457353) (lf 7453367402570055188518) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409392645) (lf 12080701451) (lf 127557845893182) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 100067102228524) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 8412724220483030745172) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772237994) (lf 7674737328758622568468) (lf 15772237994) (lf 15772237994))) (node (node (lf 1695883) (lf 126455917625355) (lf 1695883) (lf 1695883)) (node (lf 6862972516324592599178) (lf 1053941280394788908) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510223377) (lf 127557308473424) (lf 6510223377) (lf 6510223377)) (node (lf 8523800679) (lf 6272613645666841002010) (lf 8523800679) (lf 8523800679))) (node (node (lf 1252017190627065862) (lf 1080992562489983082) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12282405043) (lf 1026940573888315482) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509781) (lf 1071975467697684488) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293467) (lf 8191237162221244547104) (lf 3293467) (lf 3293467))) (node (node (lf 1279038238836817932) (lf 1026938372986011734) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 516145) (lf 1144040761404145766) (lf 516145) (lf 516145)) (node (lf 1843297) (lf 972874285930905612) (lf 1843297) (lf 1843297)) (node (lf 3359063) (lf 7231916403891613597738) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1188959098322862084) (lf 126454038577163) (lf 8781650087062056714310) (lf 1188959098322862084)) (node (lf 1368103) (lf 119858848399450) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 8486511197877514797142) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192090799) (lf 7010483406417541988374) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288604689) (lf 123157517262944) (lf 3288604689) (lf 3288604689)) (node (lf 95119232770189) (lf 8486484153190006341676) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 972859992011096072) (lf 1728595) (lf 1728595)) (node (lf 17114710238) (lf 972868789312208922) (lf 17114710238) (lf 17114710238))) (node (node (lf 7896026202252887867526) (lf 123156577845344) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642841239) (lf 1144040761269928038) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696388194831515674) (lf 1044916486805815308) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211559) (lf 127557845647392) (lf 3211559) (lf 3211559))) (node (node (lf 4228112411) (lf 1144040759390879846) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 8855392020763685584954) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 8191264172823892541452) (lf 6913040483) (lf 6913040483)) (node (lf 3440993) (lf 8781559999676346351658) (lf 3440993) (lf 3440993)))) (node (node (node (lf 42334217707533) (lf 1080949681804935196) (lf 42334217707533) (lf 42334217707533)) (node (lf 8486285992611741450374) (lf 131953610522736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114362968260748) (lf 9371981937213971415130) (lf 114362968260748) (lf 114362968260748)) (node (lf 9372026984762365821102) (lf 7231916392896497319958) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1812111379) (lf 1035940071326973963) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 981886985428484154) (lf 7449468967) (lf 7449468967)) (node (lf 186922681647172) (lf 7453223270889304653832) (lf 186922681647172) (lf 186922681647172)) (node (lf 3383707) (lf 972888580521803802) (lf 3383707) (lf 3383707))) (node (node (lf 972861642219094152) (lf 119858848268378) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819325083) (lf 1053954475205410892) (lf 12819325083) (lf 12819325083)) (node (lf 69825498701911) (lf 7453178237092054122508) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391803) (lf 972881984123027492) (lf 3391803) (lf 3391803))) (node (node (lf 1318945) (lf 1008905283047260188) (lf 1318945) (lf 1318945)) (node (lf 116561924366530) (lf 8855464078357723643962) (lf 116561924366530) (lf 116561924366530)) (node (lf 13208400242012121219142) (lf 7674539170375017906196) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244399) (lf 7453376415266868084784) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 7453376422963449479230) (lf 1597575)) (node (lf 6644129827) (lf 9371864809538799108124) (lf 6644129827) (lf 6644129827)) (node (lf 8486466157489704943750) (lf 9371972922318135263308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957033582760) (lf 7674638249566820237332) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 385031) (lf 116560313245780) (lf 385031) (lf 385031)) (node (lf 58827831877675) (lf 1144031964371599446) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 765696607303057434) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 972888580253368342) (lf 974899) (lf 974899))) (node (node (lf 117108257235091) (lf 1080983766665396314) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318390276241) (lf 1035944474608189524) (lf 97318390276241) (lf 97318390276241)) (node (lf 122610110881991) (lf 7453376393276635529224) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277077) (lf 1044931881311010848) (lf 3277077) (lf 3277077))) (node (node (lf 6862900449933387776138) (lf 1026922979823222842) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911309471) (lf 1053962171786805338) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245099727) (lf 1044925282898968588) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293515) (lf 972886382303821862) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 11275534475) (lf 8781541999571487998020) (lf 4630683653)) (node (lf 99517145063587) (lf 963864889532268588) (lf 99517145063587) (lf 99517145063587)) (node (lf 113813212455107) (lf 8634112170965712289876) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826572574827) (lf 972888580119150612) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1433759) (lf 128654941184106) (lf 1433759) (lf 1433759)) (node (lf 8633913991695749628042) (lf 1035927981396901932) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123709085573325) (lf 5903588682303826657288) (lf 123709085573325) (lf 123709085573325)) (node (lf 1040507) (lf 7305631313796454940698) (lf 1040507) (lf 1040507))) (node (node (lf 10256777031044682629126) (lf 98966516727836) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550856883) (lf 1144034164200161370) (lf 12550856883) (lf 12550856883)) (node (lf 123159866687700) (lf 5903624713299868942348) (lf 123159866687700) (lf 123159866687700)) (node (lf 3440925) (lf 8191246169420499304480) (lf 3440925) (lf 3440925))) (node (node (lf 10537361557) (lf 1008926173499752538) (lf 10537361557) (lf 10537361557)) (node (lf 175926021586976) (lf 7822338323837052616762) (lf 175926021586976) (lf 175926021586976)) (node (lf 1585320401457250336) (lf 7231979437793722482700) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359067) (lf 1044931881982099498) (lf 3359067) (lf 3359067)))) (node (node (node (lf 92368641532038) (lf 92369446854684) (lf 1071975472126869578) (lf 92368641532038)) (node (lf 1324114368627269638) (lf 128654941421674) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 42336231399437) (lf 9371972927815693402198) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735759) (lf 7674566193072293806102) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10805715085) (lf 131953610285168) (lf 10805715085) (lf 10805715085)) (node (lf 11879686285) (lf 112162401321036) (lf 11879686285) (lf 11879686285)) (node (lf 5839151123) (lf 7010456377123196321800) (lf 5839151123) (lf 5839151123)) (node (lf 140203706269886) (lf 7010555466210603302938) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 84122774184073) (lf 98967590469676) (lf 84122774184073) (lf 84122774184073)) (node (lf 104465887019158) (lf 918836590779400250) (lf 104465887019158) (lf 104465887019158)) (node (lf 122610245001371) (lf 6272568601973985820684) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326247) (lf 6494019616045590200356) (lf 3326247) (lf 3326247))) (node (node (lf 6375858207) (lf 918826693429919772) (lf 6375858207) (lf 6375858207)) (node (lf 5704818755) (lf 8412679170193105797178) (lf 5704818755) (lf 5704818755)) (node (lf 55531981545509) (lf 1044949472155140108) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424613) (lf 1071975469979385898) (lf 3424613) (lf 3424613)))) (node (node (node (lf 81000834017446539126980612) (lf 12215189639) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92919941079177) (lf 1144016571208810554) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465227) (lf 8486529217773582450784) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 972874286601994262) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 963886877818667092) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 1053944579466543162) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530389) (lf 972868788104249352) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260681) (lf 127557845598234) (lf 3260681) (lf 3260681))) (node (node (lf 32437673631771) (lf 128654941290602) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276699) (lf 981901279213862996) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909938719) (lf 6272613637970259607564) (lf 52232909938719) (lf 52232909938719)) (node (lf 3522875) (lf 972888581192892452) (lf 3522875) (lf 3522875))) (node (node (lf 88521357631641) (lf 1080962877085319196) (lf 88521357631641) (lf 88521357631641)) (node (lf 125358554316997) (lf 9371981919621785370682) (lf 125358554316997) (lf 125358554316997)) (node (lf 131407277777095) (lf 7231844334202947633172) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408241) (lf 7674755358550294872112) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 972891880533131312) (lf 155653)) (node (lf 123705863938193) (lf 981884784794615836) (lf 123705863938193) (lf 123705863938193)) (node (lf 6912925767) (lf 9371900864724097204300) (lf 6912925767) (lf 6912925767)) (node (lf 130857454854310) (lf 1044923084412551188) (lf 130857454854310) (lf 130857454854310))) (node (node (lf 918820095555379338) (lf 131952670539787) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 97318121808009) (lf 1080976072030158924) (lf 97318121808009) (lf 97318121808009)) (node (lf 6375989323) (lf 9371999957110039068772) (lf 6375989323) (lf 6375989323)) (node (lf 132507192074417) (lf 972881983183503382) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161207443) (lf 981902375571374166) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 981896881033134156) (lf 12819226791) (lf 12819226791)) (node (lf 117112082825364) (lf 7453277314084833198088) (lf 117112082825364) (lf 117112082825364)) (node (lf 3260685) (lf 972867690203217952) (lf 3260685) (lf 3260685))) (node (node (lf 85231410240267290920763402) (lf 116560447602772) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1532061) (lf 1080980471016194132) (lf 1532061) (lf 1532061)) (node (lf 105785658228184424395685918) (lf 7453205258689818394636) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3547567) (lf 127557845680164) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3473789) (lf 7674755366246876266558) (lf 1597587)) (node (lf 12013854883) (lf 8855401011470265925660) (lf 12013854883) (lf 12013854883)) (node (lf 180325276237892) (lf 8043744303011894837332) (lf 180325276237892) (lf 180325276237892)) (node (lf 13355992209000575549482) (lf 7453340371076686266388) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1187979) (lf 119858848161882) (lf 1187979) (lf 1187979)) (node (lf 129204361732267) (lf 1144039660952993892) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750412365) (lf 909823890007081008) (lf 53331750412365) (lf 53331750412365)) (node (lf 679987) (lf 1044949472826228758) (lf 679987) (lf 679987))) (node (node (lf 117110136316053) (lf 1144037459983581280) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080961229026328744) (lf 1008923976355545174) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 118211661586583) (lf 8191264170624869285896) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277079) (lf 7674701306558673305632) (lf 3277079) (lf 3277079))) (node (node (lf 1286173) (lf 963882480644571212) (lf 1286173) (lf 1286173)) (node (lf 140200551833759) (lf 1053965470321688672) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202699579551) (lf 972870987395973132) (lf 140202699579551) (lf 140202699579551)) (node (lf 3342673) (lf 8781559997477323096102) (lf 3342673) (lf 3342673)))) (node (node (node (lf 319495) (lf 12215058571) (lf 127557845942340) (lf 319495)) (node (lf 125906229469349) (lf 1053936882079842348) (lf 125906229469349) (lf 125906229469349)) (node (lf 129207314784459) (lf 9372026969911710318676) (lf 129207314784459) (lf 129207314784459)) (node (lf 110620845065368920025317422) (lf 127557845549076) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140957193) (lf 116560447463508) (lf 1140957193) (lf 1140957193)) (node (lf 26941055082509) (lf 8633913990591875072044) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579089) (lf 972854494452875272) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089087) (lf 1044923084815204378) (lf 2089087) (lf 2089087))) (node (node (lf 118208171548823) (lf 1053928084913078300) (lf 118208171548823) (lf 118208171548823)) (node (lf 6863008549520194945170) (lf 1144037462735044704) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123159866671256) (lf 7010429357724455305228) (lf 123159866671256) (lf 123159866671256)) (node (lf 3244321) (lf 8191264183819008819232) (lf 3244321) (lf 3244321))) (node (node (lf 720662262378037388) (lf 1144034162321113178) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033746499) (lf 8855355991966666555450) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 972885281047347212) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211615) (lf 1044942877098541098) (lf 3211615) (lf 3211615)))) (node (node (node (lf 352267) (lf 954848892238331932) (lf 130857454731374) (lf 352267)) (node (lf 100617059377319) (lf 116560447733844) (lf 100617059377319) (lf 100617059377319)) (node (lf 1495239061920055308) (lf 9372026971011221946454) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140203773485263) (lf 7453223278585886048278) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14026940553) (lf 1035930175722176523) (lf 14026940553) (lf 14026940553)) (node (lf 3288719399) (lf 125356540854372) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 7305631303900850290696) (lf 14698602707) (lf 14698602707)) (node (lf 3252619) (lf 972881983451938842) (lf 3252619) (lf 3252619))) (node (node (lf 88520954912905) (lf 1008900884732313644) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576050203) (lf 1035930181091246138) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410617757850) (lf 972859992279531532) (lf 120410617757850) (lf 120410617757850)) (node (lf 3309867) (lf 8191120070829955956772) (lf 3309867) (lf 3309867))) (node (node (lf 10671579287) (lf 1080956280015552540) (lf 10671579287) (lf 10671579287)) (node (lf 5704818693) (lf 8486484160886587736122) (lf 5704818693) (lf 5704818693)) (node (lf 128108474179749) (lf 972859992816402452) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506535) (lf 1044939578966261808) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 286731) (lf 3408249) (lf 1071975470382039088) (lf 286731)) (node (lf 1008894837821505680) (lf 1080963976596946972) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127007486173379) (lf 8855401037858544992332) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789404901) (lf 7305676346494193844244) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 139275) (lf 1080958477897957420) (lf 139275) (lf 139275)) (node (lf 792726454291169416) (lf 1026937274548125780) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449862223) (lf 909801899774525448) (lf 7449862223) (lf 7449862223)) (node (lf 132507124957360) (lf 7674728322658879438870) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1220629) (lf 1080981567373705302) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 1053954475071193164) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672326) (lf 7305766411889671651336) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244303) (lf 7453250305681208459296) (lf 3244303) (lf 3244303))) (node (node (lf 87421711769747) (lf 125356540624996) (lf 87421711769747) (lf 87421711769747)) (node (lf 102266662387868) (lf 1026938374999277654) (lf 102266662387868) (lf 102266662387868)) (node (lf 140202833862875) (lf 6272631652368769122316) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293511) (lf 7231979452087373643814) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 972891881472655422) (lf 1409359877)) (node (lf 55528357404707) (lf 9371981903129110954012) (lf 55528357404707) (lf 55528357404707)) (node (lf 1663051) (lf 8634040113371674230868) (lf 1663051) (lf 1663051)) (node (lf 15973834954) (lf 7453367392674450538516) (lf 15973834954) (lf 15973834954))) (node (node (lf 1695889) (lf 123157383045216) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 1008905284121002028) (lf 129204361715875) (lf 129204361715875)) (node (lf 7583965261) (lf 118760544362566) (lf 7583965261) (lf 7583965261)) (node (lf 1040503) (lf 1071975468637208598) (lf 1040503) (lf 1040503))) (node (node (lf 954862087519248530) (lf 1080990361923141643) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1080961228892078224) (lf 1080981570393604182) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 972895731106496662) (lf 1044949471886704648) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3195163) (lf 7453367399271520305184) (lf 3195163) (lf 3195163))) (node (node (lf 18143888187405) (lf 1035944472729141332) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019321196232862) (lf 1144039661892517988) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9371954918371161129118) (lf 7305703363693911605260) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3473749) (lf 1071975469710950438) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1368199) (lf 119856969080922) (lf 999917877820375110) (lf 1368199)) (node (lf 1026919682362613922) (lf 112162267005004) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8634004080183119200394) (lf 8855419057754612645974) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192090855) (lf 7453178242589612261398) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214731785) (lf 119858982346842) (lf 2214731785) (lf 2214731785)) (node (lf 11879686315) (lf 8412679162496524402732) (lf 11879686315) (lf 11879686315)) (node (lf 1080978823360118928) (lf 972858892499451912) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 14093884496544902529086) (lf 7453223280784909303834) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118209782210711) (lf 12215189656) (lf 118209782210711) (lf 118209782210711)) (node (lf 12148056213) (lf 1144039661758300260) (lf 12148056213) (lf 12148056213)) (node (lf 12765696389844703002698) (lf 7674512144379207122956) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227941) (lf 8191291205416773091360) (lf 3227941) (lf 3227941))) (node (node (lf 4228128799) (lf 1144037460855996512) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 8412670162993851039802) (lf 13624713411) (lf 13624713411)) (node (lf 123709957996704) (lf 8781541968785162420236) (lf 123709957996704) (lf 123709957996704)) (node (lf 3342687) (lf 972888581595545642) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1400971) (lf 1035913683047514123) (lf 1400971) (lf 1400971)) (node (lf 127005875298467) (lf 125356540756068) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724033677) (lf 8486529214475047567450) (lf 114912724033677) (lf 114912724033677)) (node (lf 9372026984762366017742) (lf 7453250300183650320406) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7674638256168252833928) (lf 1080966174479351866) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243499) (lf 139650192015486) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 6272631650169745866760) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 7453376403172240179226) (lf 3350935) (lf 3350935))) (node (node (lf 720660063086346376) (lf 112162266873932) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11585104751532957843482) (lf 1008918478931624012) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690034767) (lf 7010456379322219577356) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178801) (lf 1044931881579446308) (lf 3178801) (lf 3178801))) (node (node (lf 14966579351) (lf 954862087518715932) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 9371954898024021098554) (lf 125907840311491) (lf 125907840311491)) (node (lf 127558718357668) (lf 7231817312605183361044) (lf 127558718357668) (lf 127558718357668)) (node (lf 3457387) (lf 972885283463266352) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 7674728344649111994430) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 9371783744745506291740) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 8412724216084984234060) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957033582820) (lf 7231916391796985692180) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 253963) (lf 102266662117434) (lf 253963) (lf 253963)) (node (lf 1044931881915941000) (lf 1026938374059753558) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16040730831) (lf 118756652048396) (lf 16040730831) (lf 16040730831)) (node (lf 1007735) (lf 7453376400973216923670) (lf 1007735) (lf 1007735))) (node (node (lf 10182981046450943836164) (lf 1035947767908483083) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 97318524526761) (lf 981901279079645268) (lf 97318524526761) (lf 97318524526761)) (node (lf 122610110882003) (lf 1044939576281907208) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178773) (lf 7305703374689027883040) (lf 3178773) (lf 3178773))) (node (node (lf 120407194820755) (lf 139650191786110) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341883) (lf 1144031965311123542) (lf 8523341883) (lf 8523341883)) (node (lf 123710025162911) (lf 7674584201973245181964) (lf 123710025162911) (lf 123710025162911)) (node (lf 3490121) (lf 972885282792177702) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483134469) (lf 12214951943) (lf 1044957172092092478) (lf 2483134469)) (node (lf 1315106069256880132) (lf 837764099965665324) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291179273090748661770) (lf 8486511196778003169364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857655943338) (lf 972886381095862292) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1302663) (lf 126455917928550) (lf 1302663) (lf 1302663)) (node (lf 8633859947400709554314) (lf 963870387358842924) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7583965201) (lf 15571026043) (lf 7583965201) (lf 7583965201)) (node (lf 8523800663) (lf 6493974574551758274586) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777031044682629126) (lf 1080992562758418538) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550840499) (lf 1035947773143072858) (lf 12550840499) (lf 12550840499)) (node (lf 119311441764505) (lf 1044957168468213768) (lf 119311441764505) (lf 119311441764505)) (node (lf 3326235) (lf 7453376406470775062560) (lf 3326235) (lf 3326235))) (node (node (lf 1279039888305586188) (lf 1035945572240769110) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 516129) (lf 1080992565644099690) (lf 516129) (lf 516129)) (node (lf 53332689952801) (lf 8191147079233580695564) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424599) (lf 7453277332776530870314) (lf 3424599) (lf 3424599)))) (node (node (node (lf 92919001391241) (lf 126454038880358) (lf 972891882277961802) (lf 92919001391241)) (node (lf 1324083581831888902) (lf 123157383282784) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1679437) (lf 9371954913417183887446) (lf 1679437) (lf 1679437)) (node (lf 140203907735783) (lf 7231844335302459260950) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5436088337) (lf 125356540485732) (lf 5436088337) (lf 5436088337)) (node (lf 11611234445) (lf 8486529189186280128556) (lf 11611234445) (lf 11611234445)) (node (lf 5839167571) (lf 8191029983444245594120) (lf 5839167571) (lf 5839167571)) (node (lf 17114710206) (lf 6494019610548032061466) (lf 17114710206) (lf 17114710206))) (node (node (lf 7896026205551489900678) (lf 125355601100900) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 100617327796375) (lf 1080992565509881962) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825607806998102042) (lf 8781316788803793485836) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227943) (lf 1071975469308297248) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 774711505353801756) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 9371900854828492554298) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 1044946173620207628) (lf 7181475939) (lf 7181475939)) (node (lf 3490145) (lf 972891880130478122) (lf 3490145) (lf 3490145)))) (node (node (node (lf 42334217805837) (lf 94569275416620) (lf 42334217805837) (lf 42334217805837)) (node (lf 8486322024707362447494) (lf 139650191917182) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 112713499443340) (lf 8855491117547673960538) (lf 112713499443340) (lf 112713499443340)) (node (lf 9372026984762097385646) (lf 7305703369191469744150) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1812127763) (lf 1080976069815566412) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 1008908583192756282) (lf 7449600047) (lf 7449600047)) (node (lf 186922681647124) (lf 972867688592605192) (lf 186922681647124) (lf 186922681647124)) (node (lf 3178761) (lf 1044946174559731738) (lf 3178761) (lf 3178761))) (node (node (lf 972865490711134344) (lf 123157383151712) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12550824107) (lf 1080976072969683020) (lf 12550824107) (lf 12550824107)) (node (lf 53332690001951) (lf 7674539165976971395084) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440955) (lf 7453367401470543560740) (lf 3440955) (lf 3440955))) (node (node (lf 2214846493) (lf 1026919681556774940) (lf 2214846493) (lf 2214846493)) (node (lf 125358017388738) (lf 9371972912422530613306) (lf 125358017388738) (lf 125358017388738)) (node (lf 13208400242012121219110) (lf 972862191839690772) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3285391) (lf 7674737344151785357360) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 7674737351848366751806) (lf 1204363)) (node (lf 11208532131) (lf 8486457122796149047324) (lf 11208532131) (lf 11208532131)) (node (lf 5436399685) (lf 8855473095452583051340) (lf 5436399685) (lf 5436399685)) (node (lf 131957033566376) (lf 972874286467776532) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 385055) (lf 116560313278548) (lf 385055) (lf 385055)) (node (lf 90067113590792198824411146) (lf 1008926174573494362) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 855771898385514528) (lf 14966972615) (lf 14966972615)) (node (lf 1007715) (lf 8191264178321450680342) (lf 1007715) (lf 1007715))) (node (node (lf 117108525670547) (lf 1144034161180262490) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833321) (lf 1053958873117704276) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110881943) (lf 972886380290555912) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293461) (lf 8781442900588476366880) (lf 3293461) (lf 3293461))) (node (node (lf 8043492070650799079562) (lf 1053944577587494970) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200551866551) (lf 1080983769551077466) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202699612375) (lf 7453232280287582666764) (lf 140202699612375) (lf 140202699612375)) (node (lf 3391821) (lf 7674755353052736733222) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630814725) (lf 94568201674796) (lf 972888583340376132) (lf 4630814725)) (node (lf 125905424130211) (lf 981879288041783340) (lf 125905424130211) (lf 125905424130211)) (node (lf 120410416455883) (lf 8855473099850629562452) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574823) (lf 1044946174157078548) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695903) (lf 139650057355271) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 1053942379906416684) (lf 1417261) (lf 1417261)) (node (lf 132505178595533) (lf 6051162634893771505672) (lf 132505178595533) (lf 132505178595533)) (node (lf 1007723) (lf 7453205266386399789082) (lf 1007723) (lf 1007723))) (node (node (lf 87421443301523) (lf 100066028355612) (lf 87421443301523) (lf 87421443301523)) (node (lf 12282388643) (lf 1026943872423198816) (lf 12282388643) (lf 12282388643)) (node (lf 1008925627905638552) (lf 6051198665889813790732) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3490077) (lf 1044943975939096608) (lf 3490077) (lf 3490077))) (node (node (lf 88521223348365) (lf 1026940572009267290) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 8265060181606887161914) (lf 1597507) (lf 1597507)) (node (lf 1585320401457250336) (lf 7453340366678639755276) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391835) (lf 7231979454286396899370) (lf 3391835) (lf 3391835)))) (node (node (node (lf 92369178402950) (lf 98966516588572) (lf 127557846040656) (lf 92369178402950)) (node (lf 10847144907794593103878) (lf 131953476305008) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 8634112172065223917654) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735727) (lf 972865490508840982) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11879456909) (lf 139650191646846) (lf 11879456909) (lf 11879456909)) (node (lf 11611185293) (lf 116560447832148) (lf 11611185293) (lf 11611185293)) (node (lf 14430150867) (lf 7453178234893030866952) (lf 14430150867) (lf 14430150867)) (node (lf 3162371) (lf 7453277323980437848090) (lf 3162371) (lf 3162371))) (node (node (lf 119307280507029) (lf 100067102097452) (lf 119307280507029) (lf 119307280507029)) (node (lf 100617260679318) (lf 954865387798429754) (lf 100617260679318) (lf 100617260679318)) (node (lf 120410684874907) (lf 6493929530858903093260) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162411) (lf 7010528450110397169700) (lf 3162411) (lf 3162411))) (node (node (lf 10805829787) (lf 963862689703706652) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021443) (lf 8855401027962940342330) (lf 55531042021443) (lf 55531042021443)) (node (lf 195719848542276) (lf 999917873928060940) (lf 195719848542276) (lf 195719848542276)) (node (lf 3457381) (lf 1044957170749915178) (lf 3457381) (lf 3457381)))) (node (node (node (lf 112710479126669) (lf 117659019599958) (lf 112710479126669) (lf 112710479126669)) (node (lf 128104447402149) (lf 954875282463555660) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465223) (lf 9371981940512506298464) (lf 5436465223) (lf 5436465223)) (node (lf 202317723713616) (lf 1044931880639922198) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 12013707411) (lf 1008922874092453972) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 1080966177230815290) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 6494019600652427411464) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293449) (lf 1071975468905644058) (lf 3293449) (lf 3293449))) (node (node (lf 32437539397651) (lf 131953476173936) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911211163) (lf 1008922876978135124) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 6493974566855176880140) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277119) (lf 8191264186018032074788) (lf 3277119) (lf 3277119))) (node (node (lf 123705863954589) (lf 1144013271868620828) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630279) (lf 8855491099955487916090) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 7305631310497920057364) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457393) (lf 972888581998198832) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 286725) (lf 3473779) (lf 8781587024572645507120) (lf 286725)) (node (lf 123705863905425) (lf 1026920781068402716) (lf 123705863905425) (lf 123705863905425)) (node (lf 56630151012419) (lf 8265105227498765598796) (lf 56630151012419) (lf 56630151012419)) (node (lf 127558852591782) (lf 972867689397911572) (lf 127558852591782) (lf 127558852591782))) (node (node (lf 918828891648401546) (lf 98967590363180) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 128104984289445) (lf 1144026466813460556) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449731147) (lf 8855491124144743727206) (lf 7449731147) (lf 7449731147)) (node (lf 132507191877809) (lf 8191210135125922136086) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013756563) (lf 981902375839809622) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 1008918478797406284) (lf 16040452263) (lf 16040452263)) (node (lf 118761551593620) (lf 7674638242969750470664) (lf 118761551593620) (lf 118761551593620)) (node (lf 3293453) (lf 7453232291282698944544) (lf 3293453) (lf 3293453))) (node (node (lf 85232590831888008332066826) (lf 117659959230550) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1482925) (lf 1144030865799495764) (lf 1482925) (lf 1482925)) (node (lf 105785658223678075989245982) (lf 7674566187574735667212) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211591) (lf 7453250308979743342630) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 3506557) (lf 972888582937722942) (lf 1597603)) (node (lf 12013887651) (lf 9371909845535072895004) (lf 12013887651) (lf 12013887651)) (node (lf 180324605132808) (lf 8265105231896812109908) (lf 180324605132808) (lf 180324605132808)) (node (lf 13355992209000575352874) (lf 972881983049285652) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 1187975) (lf 123157382692871) (lf 1187975) (lf 1187975)) (node (lf 102815948431523) (lf 1144040760464621670) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510223439) (lf 118760007491646) (lf 6510223439) (lf 6510223439)) (node (lf 13651140118577370775602) (lf 8781587010278994346006) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 810733705035423890) (lf 1053967666459263076) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8855234388183685070992) (lf 1026938374865059926) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609976533143) (lf 1044946173351772168) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293463) (lf 972881983854592032) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236565) (lf 1008918476918358092) (lf 18143888236565) (lf 18143888236565)) (node (lf 860289795624386718) (lf 1144037462869262432) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9371954918371161194702) (lf 1044928581433901068) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3375445) (lf 972891879862042662) (lf 3375445) (lf 3375445)))) (node (node (node (lf 581639) (lf 102264783069242) (lf 1071975471724216388) (lf 581639)) (node (lf 125906229502117) (lf 1144008874627416108) (lf 125906229502117) (lf 125906229502117)) (node (lf 129207314800843) (lf 8265123247394833252438) (lf 129207314800843) (lf 129207314800843)) (node (lf 110621361578709332567638062) (lf 1071975468502990868) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 2214731789) (lf 116560447496276) (lf 2214731789) (lf 2214731789)) (node (lf 1351106279510458404) (lf 9371783753541599313964) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132506252353681) (lf 5682263782215928414216) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826975227999) (lf 6272631660065350516762) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 118209782161559) (lf 1144000077460652060) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148170917) (lf 1035953270701211748) (lf 12148170917) (lf 12148170917)) (node (lf 1794139) (lf 7231790286609372577804) (lf 1794139) (lf 1794139)) (node (lf 3277089) (lf 1044946174962384928) (lf 3277089) (lf 3277089))) (node (node (lf 1302559) (lf 1026943870544150624) (lf 1302559) (lf 1302559)) (node (lf 5570617411) (lf 9371864826031473524794) (lf 5570617411) (lf 5570617411)) (node (lf 123709622460577) (lf 7453376395475658784780) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244383) (lf 7453376411968333201450) (lf 3244383) (lf 3244383)))) (node (node (node (lf 614411) (lf 963856091493089308) (lf 614411) (lf 614411)) (node (lf 127005338443943) (lf 117659959361622) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724082885) (lf 8486511200076538052698) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485231) (lf 972867689532129302) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11879587985) (lf 1035930178205564986) (lf 11879587985) (lf 11879587985)) (node (lf 4228259887) (lf 126456052482150) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 7453205256490795139080) (lf 14430134467) (lf 14430134467)) (node (lf 3260675) (lf 8191210137324945391642) (lf 3260675) (lf 3260675))) (node (node (lf 119307817394325) (lf 1026915283241828396) (lf 119307817394325) (lf 119307817394325)) (node (lf 32439015923739) (lf 1053944579600760890) (lf 32439015923739) (lf 32439015923739)) (node (lf 999919527894007962) (lf 5903651734897633214476) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326251) (lf 1044928583044513828) (lf 3326251) (lf 3326251))) (node (node (lf 12819095707) (lf 100067639001116) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 8634058113476532584506) (lf 55531042086981) (lf 55531042086981)) (node (lf 15571132612) (lf 5903651739295679725588) (lf 15571132612) (lf 15571132612)) (node (lf 3359083) (lf 7305793455477668479024) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548875) (lf 3424633) (lf 1044957171152568368) (lf 548875)) (node (lf 1008894837821472912) (lf 7822257242551085383708) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 127008023044291) (lf 9371909871923351961676) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608659625) (lf 7453250299084138692628) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 253969) (lf 12215287943) (lf 253969) (lf 253969)) (node (lf 1044931881915957412) (lf 1053958872312397908) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14027448523) (lf 118756383612936) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367650955440) (lf 972885281718435862) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 46731190509587) (lf 1080981567642140758) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719405) (lf 1080976072835465292) (lf 3288719405) (lf 3288719405)) (node (lf 12618104422856248672278) (lf 7453340364479616499720) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260687) (lf 972870988738150432) (lf 3260687) (lf 3260687))) (node (node (lf 120407194837147) (lf 126456052252774) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 1035945574254035030) (lf 1564735) (lf 1564735)) (node (lf 123710025195679) (lf 6493992581253686394892) (lf 123710025195679) (lf 123710025195679)) (node (lf 3342663) (lf 7453340380972290916390) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 1044949475510583358) (lf 2483101701)) (node (lf 1315075282931302404) (lf 8855491083462813499420) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 58829979623499) (lf 8265123246295321624660) (lf 58829979623499) (lf 58829979623499)) (node (lf 15973834922) (lf 972885281584218132) (lf 15973834922) (lf 15973834922))) (node (node (lf 1302667) (lf 125356406300772) (lf 1302667) (lf 1302667)) (node (lf 129205167055019) (lf 1026919682630516780) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192781) (lf 127556637384774) (lf 62128917192781) (lf 62128917192781)) (node (lf 974951) (lf 6051252716781923729434) (lf 974951) (lf 974951))) (node (node (lf 954862087519273109) (lf 1080990363735162982) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1466419) (lf 1144031965176905814) (lf 1466419) (lf 1466419)) (node (lf 999917878962077846) (lf 999917873659625480) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3244315) (lf 7674728328156437577760) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305635348) (lf 981902376712224854) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1144019320927797406) (lf 1053968768856572006) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9371954918370892693662) (lf 7453277316283856453644) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3490133) (lf 1044957170481479718) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1630343) (lf 119856969113690) (lf 127557845958726) (lf 1630343)) (node (lf 1026919682631049378) (lf 116560313516116) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8634058124478226456714) (lf 9371927891819419615318) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203907735787) (lf 972862191973908502) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3288473609) (lf 119858982379610) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292621) (lf 8855401020266358947884) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898670224) (lf 6051207670890045292552) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 14093884496544902398014) (lf 972867689800564762) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6715326495144419672198) (lf 102265856917562) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 99517749035156) (lf 1053968768722354278) (lf 99517749035156) (lf 99517749035156)) (node (lf 12765696389844703002650) (lf 972858892767887372) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3309861) (lf 1044949473497317408) (lf 3309861) (lf 3309861))) (node (node (lf 6375612447) (lf 1035953268822163556) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 8486457139288823463994) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976446263456) (lf 7674755338759085572108) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375457) (lf 8191264189316566958122) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1663115) (lf 1035913685531148316) (lf 1663115) (lf 1663115)) (node (lf 127005875364007) (lf 126456052383846) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362968260804) (lf 8634112174264247173210) (lf 114362968260804) (lf 114362968260804)) (node (lf 9372026984762366017710) (lf 972870988067061782) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1204243) (lf 1144016569262653498) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 918836590645182522) (lf 7449468971) (lf 7449468971)) (node (lf 8043744303020015894674) (lf 6493992579054663139336) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3482023) (lf 972886381498515482) (lf 3482023) (lf 3482023))) (node (node (lf 7969714099905612644488) (lf 116560313385044) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11585104749883086422042) (lf 1026932877441138764) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701915) (lf 7231817308207136849932) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211569) (lf 7231979450987862016036) (lf 3211569) (lf 3211569))) (node (node (lf 14966841503) (lf 963869286773473308) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 8486529196882861523002) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 7305604288900155785236) (lf 1892455) (lf 1892455)) (node (lf 3506539) (lf 1044942877501194288) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 972885284402790462) (lf 1204359)) (node (lf 2885984291) (lf 7896125283639350624284) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575395639430) (lf 8486511192379956658252) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110461608) (lf 7305703368091958116372) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 385035) (lf 112162266734668) (lf 385035) (lf 385035)) (node (lf 1400875) (lf 1035945573314510934) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 127552745070604) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 8191246163922941165590) (lf 974947) (lf 974947))) (node (node (lf 86321931657363) (lf 1035947770391609434) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030849709) (lf 1008922876843917396) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441748167) (lf 972885280778911752) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195157) (lf 7453277327278972731424) (lf 3195157) (lf 3195157))) (node (node (lf 120409073901723) (lf 981886983549435962) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732696719070832476190) (lf 1008926175513018458) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 140202833862863) (lf 972867688861040652) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195211) (lf 1044942876830105638) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 126452897726475) (lf 972886384317087812) (lf 4630618117)) (node (lf 1315106069726666756) (lf 918828893258481708) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 99740291233317385855918090) (lf 8855464092651374805076) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 8781541973183208931348) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 128654940913671) (lf 1433735) (lf 1433735)) (node (lf 8633913991695816810634) (lf 981884785868357676) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62128917192721) (lf 5460866824533992112136) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986798679) (lf 7010483408616565243930) (lf 7986798679) (lf 7986798679))) (node (node (lf 1252047976952643590) (lf 1144046256076603504) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12148170915) (lf 1053962171652587610) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509721) (lf 5534689831825006821388) (lf 123709622509721) (lf 123709622509721)) (node (lf 3375389) (lf 7674737335355692335136) (lf 3375389) (lf 3375389))) (node (node (lf 88521223397525) (lf 1053959970750283862) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228259873) (lf 1144042960427401322) (lf 4228259873) (lf 4228259873)) (node (lf 193520556818512) (lf 1044931879968833548) (lf 193520556818512) (lf 193520556818512)) (node (lf 3473751) (lf 7674638261661448142890) (lf 3473751) (lf 3473751)))) (node (node (node (lf 756688309946753158) (lf 128653062135914) (lf 999917878088810570) (lf 756688309946753158)) (node (lf 10847144907794593103878) (lf 125356406538340) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921925) (lf 8486529212276024311894) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192058063) (lf 7305631311597431685142) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5436219409) (lf 126456051843079) (lf 5436219409) (lf 5436219409)) (node (lf 11879686309) (lf 8855473077860397006892) (lf 11879686309) (lf 11879686309)) (node (lf 6107603027) (lf 5903651732698609958920) (lf 6107603027) (lf 6107603027)) (node (lf 17114579134) (lf 7453250302382673575962) (lf 17114579134) (lf 17114579134))) (node (node (lf 7896026205551422750854) (lf 128654135984234) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 1144042960293183594) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 5682272791614206427148) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260711) (lf 1044957170078826528) (lf 3260711) (lf 3260711))) (node (node (lf 4228112407) (lf 98967322066972) (lf 4228112407) (lf 4228112407)) (node (lf 945866985711370435) (lf 8043744288718243676218) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 7181492323) (lf 8781559983183671934988) (lf 7181492323) (lf 7181492323)) (node (lf 3514795) (lf 999917875941326890) (lf 3514795) (lf 3514795)))) (node (node (node (lf 80999653353768227677749252) (lf 12080971911) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8486322024707295297670) (lf 963872586113663034) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362968211596) (lf 9371999951612480929882) (lf 114362968211596) (lf 114362968211596)) (node (lf 9372022478413690945710) (lf 7453277321781414592534) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5570256915) (lf 1080976068271767563) (lf 5570256915) (lf 5570256915)) (node (lf 11879702699) (lf 1026922981702271034) (lf 11879702699) (lf 11879702699)) (node (lf 186922681532436) (lf 8191093033839028895752) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211529) (lf 972891879056736282) (lf 3211529) (lf 3211529))) (node (node (lf 972865490711117960) (lf 125356406407268) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12550758555) (lf 1144026467752984652) (lf 12550758555) (lf 12550758555)) (node (lf 52232909938767) (lf 972862191302819852) (lf 52232909938767) (lf 52232909938767)) (node (lf 3473723) (lf 7453376408669798318116) (lf 3473723) (lf 3473723))) (node (node (lf 6509830173) (lf 1035926880811532316) (lf 6509830173) (lf 6509830173)) (node (lf 125358554259650) (lf 8634112156672061128762) (lf 125358554259650) (lf 125358554259650)) (node (lf 13208400238163494748198) (lf 6272613642368306118676) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3309935) (lf 972886382974910512) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 972886383914434622) (lf 1335435)) (node (lf 11476967587) (lf 9371900838335818137628) (lf 11476967587) (lf 11476967587)) (node (lf 4765294601) (lf 9371981929517390020684) (lf 4765294601) (lf 4765294601)) (node (lf 1925227) (lf 1044931880505704468) (lf 1925227) (lf 1925227))) (node (node (lf 647199) (lf 117659824873558) (lf 647199) (lf 647199)) (node (lf 90068884478223274941366282) (lf 1035947772337766490) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 118757994225696) (lf 16040714439) (lf 16040714439)) (node (lf 1007699) (lf 1044946174291296278) (lf 1007699) (lf 1007699))) (node (node (lf 117110136283283) (lf 1144034161448697946) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030833297) (lf 1080980470881976404) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441649815) (lf 1044943974328483848) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162391) (lf 7231979448788838760480) (lf 3162391) (lf 3162391))) (node (node (lf 8043618172539944263818) (lf 1080966175351767098) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140200551866543) (lf 1144034164334379098) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699612367) (lf 972868788372684812) (lf 140202699612367) (lf 140202699612367)) (node (lf 3457357) (lf 972888581327110182) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1105927) (lf 12080840839) (lf 972891881875308612) (lf 1105927)) (node (lf 125905692565667) (lf 1008900885806055468) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206509478091) (lf 9371981933915436531796) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856897103) (lf 8781559987581718446100) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695919) (lf 102266796302394) (lf 1695919) (lf 1695919)) (node (lf 26941055131685) (lf 1080963977670688812) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353743) (lf 6272523563778688778248) (lf 132506252353743) (lf 132506252353743)) (node (lf 1007707) (lf 7674566195271317061658) (lf 1007707) (lf 1007707))) (node (node (lf 100615582834835) (lf 963856092365504540) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388627) (lf 1035951071677956192) (lf 12282388627) (lf 12282388627)) (node (lf 1008925627905638552) (lf 6124985642184786214924) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3522845) (lf 8781541979780278698016) (lf 3522845) (lf 3522845))) (node (node (lf 10805813397) (lf 1035947771264024666) (lf 10805813397) (lf 10805813397)) (node (lf 4765294659) (lf 8412634134196832010298) (lf 4765294659) (lf 4765294659)) (node (lf 193520556703776) (lf 972881982512414732) (lf 193520556703776) (lf 193520556703776)) (node (lf 3473755) (lf 7453340383171314171946) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1138699) (lf 98966516621340) (lf 1044957173300052048) (lf 1138699)) (node (lf 96218610196643) (lf 139650057699454) (lf 96218610196643) (lf 96218610196643)) (node (lf 1495239061920104516) (lf 8855473100950141190230) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140203773485287) (lf 1044923084546768918) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14026940557) (lf 139650191679614) (lf 14026940557) (lf 14026940557)) (node (lf 792728653582860428) (lf 117659959459926) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 972862191034384392) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 972874286870429722) (lf 3187075) (lf 3187075))) (node (node (lf 88520954929289) (lf 918828892184739884) (lf 88520954929289) (lf 88520954929289)) (node (lf 104465886920854) (lf 963872587053187130) (lf 104465886920854) (lf 104465886920854)) (node (lf 122060489244874) (lf 7231799293808627335180) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195179) (lf 7453250307880231714852) (lf 3195179) (lf 3195179))) (node (node (lf 10805829783) (lf 981877088213221404) (lf 10805829783) (lf 10805829783)) (node (lf 5704884293) (lf 9371909862027747311674) (lf 5704884293) (lf 5704884293)) (node (lf 195719848542244) (lf 127557845483532) (lf 195719848542244) (lf 195719848542244)) (node (lf 3506533) (lf 7231979457584931782704) (lf 3506533) (lf 3506533)))) (node (node (node (lf 112711552868493) (lf 125355600994404) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318121824393) (lf 963882481718313036) (lf 97318121824393) (lf 97318121824393)) (node (lf 6376005711) (lf 8634112179761805312100) (lf 6376005711) (lf 6376005711)) (node (lf 202317723713584) (lf 8781442895090918227990) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14161191059) (lf 1035944469373550603) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 1144016572014116922) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 7453250292487068925960) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178765) (lf 1044957169676173338) (lf 3178765) (lf 3178765))) (node (node (lf 50031738724379) (lf 139650057568382) (lf 50031738724379) (lf 50031738724379)) (node (lf 855786745484361882) (lf 1026937275487649876) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825364418591) (lf 7010483400919983849484) (lf 69825364418591) (lf 69825364418591)) (node (lf 3350935) (lf 1044946175230820388) (lf 3350935) (lf 3350935))) (node (node (lf 123705863954585) (lf 918834390011314204) (lf 123705863954585) (lf 123705863954585)) (node (lf 5839052867) (lf 9371999934020294885434) (lf 5839052867) (lf 5839052867)) (node (lf 128108608413863) (lf 7453205263087864905748) (lf 128108608413863) (lf 128108608413863)) (node (lf 3482023) (lf 8191264192615101841456) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 999917876343980080) (lf 548869)) (node (lf 725166411895472272) (lf 1035927980323160092) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 98531217821735768159698950) (lf 8412679180088710447180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071984270166769830) (lf 7453232284685629177876) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 7527046286980976582794) (lf 1035922479140667403) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 128104447385737) (lf 963886879764824148) (lf 128104447385737) (lf 128104447385737)) (node (lf 6375989319) (lf 9372026982006338224234) (lf 6375989319) (lf 6375989319)) (node (lf 132506789224625) (lf 1044939577221431318) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161240211) (lf 1026938372113596502) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 1026932877306921036) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 972874285662470152) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 972868789714862112) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897477251082) (lf 119858982486106) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1482909) (lf 981902378725490774) (lf 1482909) (lf 1482909)) (node (lf 123710025195735) (lf 972865489837752332) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227975) (lf 7453277330577507614758) (lf 3227975) (lf 3227975)))) (node (node (node (lf 873787397950750854) (lf 3539325) (lf 8191264200311683235902) (lf 873787397950750854)) (node (lf 801734203301724323) (lf 8486529180390187106332) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 180325276237832) (lf 8412679184486756958292) (lf 180325276237832) (lf 180325276237832)) (node (lf 13355992207350703931434) (lf 1044939577087213588) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 1302673) (lf 123157383012448) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 954862088592457772) (lf 129204227498147) (lf 129204227498147)) (node (lf 62128917192783) (lf 936856482887630916) (lf 62128917192783) (lf 62128917192783)) (node (lf 1728691) (lf 999917874599149590) (lf 1728691) (lf 1728691))) (node (node (lf 954848893111279762) (lf 1053968763756265483) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1080961229026328720) (lf 1035945574119817302) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 999917878962176198) (lf 8781559980984648679432) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3326231) (lf 1044939577892519968) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236557) (lf 1080976070956417100) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019321196298414) (lf 1035953270835429476) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 8265145767599913156766) (lf 8781415867995595816972) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3391829) (lf 999917875672891430) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122439) (lf 112160387719244) (lf 972891882009526342) (lf 1122439)) (node (lf 810742502202319010) (lf 12215287976) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 129207314768067) (lf 8412697199984778100822) (lf 129207314768067) (lf 129207314768067)) (node (lf 110621361578709332299202606) (lf 5903651740395191353366) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3288473613) (lf 117659959091286) (lf 3288473613) (lf 3288473613)) (node (lf 1351106279510458380) (lf 8486457131592242069548) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1080987069898670284) (lf 5903624711100845686792) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 69826438225983) (lf 6493992588950267789338) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 100615985488019) (lf 94569275523116) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148170901) (lf 1053967669210726500) (lf 12148170901) (lf 12148170901)) (node (lf 52232909905947) (lf 7305577262904345001996) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178789) (lf 8781559994178788212768) (lf 3178789) (lf 3178789))) (node (node (lf 2214846491) (lf 1053965468308422752) (lf 2214846491) (lf 2214846491)) (node (lf 6644359235) (lf 8043735281518988918842) (lf 6644359235) (lf 6644359235)) (node (lf 123709958062288) (lf 7674737324360576057356) (lf 123709958062288) (lf 123709958062288)) (node (lf 3277151) (lf 7674737340853250474026) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1155211) (lf 981870490002604060) (lf 1155211) (lf 1155211)) (node (lf 127005875314855) (lf 119858982617178) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724082829) (lf 8855446081551400173658) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773452495) (lf 7453232285785140805654) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14027071633) (lf 1053944576715079738) (lf 14027071633) (lf 14027071633)) (node (lf 7449485359) (lf 128655075737706) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 7674566185375712411656) (lf 14430134419) (lf 14430134419)) (node (lf 3293443) (lf 1044939577489866778) (lf 3293443) (lf 3293443))) (node (node (lf 119307280490633) (lf 12215287960) (lf 119307280490633) (lf 119307280490633)) (node (lf 11585104751532957909034) (lf 1080966177365033018) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826911) (lf 6051225687487578062860) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 7453277329477995986980) (lf 3457325) (lf 3457325))) (node (node (lf 14966579355) (lf 837768497206870044) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021381) (lf 9371927876426256826426) (lf 55531042021381) (lf 55531042021381)) (node (lf 15571132580) (lf 6272586620770541846548) (lf 15571132580) (lf 15571132580)) (node (lf 3391851) (lf 7453367408067613327408) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 7305793463174249873470) (lf 286739)) (node (lf 1008894837687255184) (lf 8412553052910864777244) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 127008023109831) (lf 8486484170782192386124) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404841) (lf 972870987932844052) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 385041) (lf 12215287947) (lf 385041) (lf 385041)) (node (lf 1044928033423917192) (lf 1144030864859971668) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027448519) (lf 666609718919331852) (lf 14027448519) (lf 14027448519)) (node (lf 132507124760752) (lf 8191237156723686408214) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 46731190509573) (lf 1008926172627337306) (lf 46731190509573) (lf 46731190509573)) (node (lf 7583703085) (lf 1144026467618766924) (lf 7583703085) (lf 7583703085)) (node (lf 12618104419007622332438) (lf 7674701293364533772296) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293455) (lf 8781415878990712094752) (lf 3293455) (lf 3293455))) (node (node (lf 120407060603027) (lf 128655075508330) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341807) (lf 1053959972763549782) (lf 4228341807) (lf 4228341807)) (node (lf 123710025162959) (lf 7010501415318493364236) (lf 123710025162959) (lf 123710025162959)) (node (lf 3408201) (lf 1044939578295173158) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 999917877283504190) (lf 4630585349)) (node (lf 1315106069726666786) (lf 98967590600748) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 58829979639883) (lf 8486484175180238897236) (lf 58829979639883) (lf 58829979639883)) (node (lf 130857655943338) (lf 7453376399873705295892) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1433739) (lf 126455917895782) (lf 1433739) (lf 1433739)) (node (lf 129205167022243) (lf 1035926881885274156) (lf 129205167022243) (lf 129205167022243)) (node (lf 7584096337) (lf 118761215451216) (lf 7584096337) (lf 7584096337)) (node (lf 974935) (lf 6125039693076896153626) (lf 974935) (lf 974935))) (node (node (lf 1237015) (lf 1144040757645852683) (lf 1237015) (lf 1237015)) (node (lf 3959840803) (lf 1008926175378800730) (lf 3959840803) (lf 3959840803)) (node (lf 999917328870719638) (lf 127557845450760) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3277083) (lf 972885282389524512) (lf 3277083) (lf 3277083))) (node (node (lf 1279039888305635340) (lf 1008923974476496982) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9371806279240076607646) (lf 1080990366620844134) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9371950412022486253726) (lf 7674638245168773726220) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3539285) (lf 7010555475006696325162) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122313) (lf 123155503997024) (lf 1044957172628963398) (lf 1122313)) (node (lf 1026919682631073957) (lf 117659825143894) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8634058123378647646346) (lf 8412724221582542372950) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192090831) (lf 8191048005539336503318) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5435957257) (lf 123157517230176) (lf 5435957257) (lf 5435957257)) (node (lf 11611234469) (lf 8265123224305089069100) (lf 11611234469) (lf 11611234469)) (node (lf 1080987069898653840) (lf 7453160220494521352200) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 140203773386943) (lf 7453232287984164061210) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7895918115861830975622) (lf 119858042962010) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015642841255) (lf 1080990366486626406) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696389844702937114) (lf 8191020978444014092300) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162407) (lf 8781587015776552484896) (lf 3162407) (lf 3162407))) (node (node (lf 2080595991) (lf 1144039659879252068) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 8634031091878768312378) (lf 13624729795) (lf 13624729795)) (node (lf 123709555343520) (lf 972888579582279692) (lf 123709555343520) (lf 123709555343520)) (node (lf 3408225) (lf 1044946175633473578) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1155085) (lf 1053928084040663068) (lf 1155085) (lf 1155085)) (node (lf 6715398561535624495238) (lf 128655075639402) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 936861435992506508) (lf 8855473103149164445786) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8855513644349823500462) (lf 8781415873493153955862) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1543675923) (lf 981896878281670732) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 954865387664212026) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 7305649318299359805448) (lf 1744981) (lf 1744981)) (node (lf 3514795) (lf 7674755346455666966554) (lf 3514795) (lf 3514795))) (node (node (lf 972865490711134356) (lf 117659825012822) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12819325099) (lf 1035940076695896140) (lf 12819325099) (lf 12819325099)) (node (lf 53332690034719) (lf 7305604284502109274124) (lf 53332690034719) (lf 53332690034719)) (node (lf 3359035) (lf 7453340379872779288612) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140627843104918) (lf 981883685282988060) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 8634103149472806371386) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 7453178241490100633620) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162479) (lf 8781532981377116962864) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1044942878440718398) (lf 1335431)) (node (lf 2886000675) (lf 8486421093999130017820) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575865442438) (lf 8855464088253328293964) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 128108541542568) (lf 7453277320681902964756) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 253959) (lf 112162266767436) (lf 253959) (lf 253959)) (node (lf 32438747504683) (lf 1053959971824025686) (lf 32438747504683) (lf 32438747504683)) (node (lf 14966972619) (lf 118757188919316) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 7674755344256643710998) (lf 974931) (lf 974931))) (node (node (lf 99516071190675) (lf 1080983766396960858) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030849705) (lf 1026937275353432148) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441748119) (lf 1044942874816839688) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227925) (lf 972874287273082912) (lf 3227925) (lf 3227925))) (node (node (lf 120409073868947) (lf 1008908581313708090) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309487) (lf 1035947773277290586) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202833862815) (lf 8191093036038052151308) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244363) (lf 7453376409769309945894) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483200005) (lf 85772108652572) (lf 1044943978355015748) (lf 2483200005)) (node (lf 95119098552483) (lf 954857690277511212) (lf 95119098552483) (lf 95119098552483)) (node (lf 99740291233317385788735498) (lf 9371972926716181774420) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929895) (lf 7674755343157132083220) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695879) (lf 128654941151338) (lf 1695879) (lf 1695879)) (node (lf 8633913990596238000266) (lf 1008906383632629804) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 101553901350691461298487312) (lf 5682227753418909384712) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3080310) (lf 7231844337501482516506) (lf 3080310) (lf 3080310))) (node (node (lf 1252047977422446598) (lf 92369446961180) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 12148170899) (lf 1080983769416859738) (lf 12148170899) (lf 12148170899)) (node (lf 123709622493337) (lf 5682263784414951669772) (lf 123709622493337) (lf 123709622493337)) (node (lf 3391773) (lf 972886381901168672) (lf 3391773) (lf 3391773))) (node (node (lf 10805813403) (lf 1144031963297857622) (lf 10805813403) (lf 10805813403)) (node (lf 401441) (lf 1144046258962284656) (lf 401441) (lf 401441)) (node (lf 193520556818464) (lf 8781442889593360089100) (lf 193520556818464) (lf 193520556818464)) (node (lf 3490135) (lf 972874287944171562) (lf 3490135) (lf 3490135)))) (node (node (node (lf 83572548509830) (lf 131951596986480) (lf 127557845991498) (lf 83572548509830)) (node (lf 1324114368157466630) (lf 126455918166118) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 44535388921869) (lf 8634103164865969160278) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192058031) (lf 7453205264187376533526) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731940489) (lf 131953610252400) (lf 9731940489) (lf 9731940489)) (node (lf 97318390243469) (lf 102266796671034) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 6051225685288554807304) (lf 6107619411) (lf 6107619411)) (node (lf 140203706269886) (lf 972870988335497242) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 88520954929301) (lf 139649252262014) (lf 88520954929301) (lf 88520954929301)) (node (lf 104465887019174) (lf 1144046258828066928) (lf 104465887019174) (lf 104465887019174)) (node (lf 122610245066907) (lf 6051207673089068548108) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309863) (lf 7453232293481722200100) (lf 3309863) (lf 3309863))) (node (node (lf 6375596055) (lf 837761900137103388) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 8265105217603160948794) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 972891878117212172) (lf 1876069) (lf 1876069)) (node (lf 3391845) (lf 127557845729322) (lf 3391845) (lf 3391845)))) (node (node (node (lf 81000833945388945089052676) (lf 12080971915) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318121824421) (lf 1053944578661236794) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695823) (lf 9372026973210245202010) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 7674638250666331865110) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 1080976070084001868) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 1035930180957028410) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 7453232278088559411208) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227913) (lf 999917874867585050) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 126455918035046) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 963886880704348244) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451415) (lf 8191048000041778364428) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506491) (lf 7674755351953225105444) (lf 3506491) (lf 3506491))) (node (node (lf 10625756950164884652048) (lf 1053941279321047068) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1026937276964839618) (lf 8855473085556978401338) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13208400242012120989734) (lf 7010483405318030360596) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3342703) (lf 8191246178216592326704) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597579) (lf 3416479) (lf 8191246185913173721150) (lf 1597579)) (node (lf 12013838499) (lf 8043744272225569259548) (lf 12013838499) (lf 12013838499)) (node (lf 5436399625) (lf 8855491109851092566092) (lf 5436399625) (lf 5436399625)) (node (lf 61030076604459) (lf 8781442893991406600212) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647215) (lf 117659824906326) (lf 647215) (lf 647215)) (node (lf 90068884532267570048622602) (lf 1144034163394855002) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 909818392448942118) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 8781559988681230073878) (lf 811091) (lf 811091))) (node (node (lf 99516339658901) (lf 1035951066443415563) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030800529) (lf 1144030865665278036) (lf 132503030800529) (lf 132503030800529)) (node (lf 122609976631495) (lf 7674755336560062316552) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211543) (lf 7305766425083811184672) (lf 3211543) (lf 3211543))) (node (node (lf 8043618171440365453450) (lf 1144016570135068730) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140200551866527) (lf 1026943872557416544) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699612319) (lf 6494019602851450667020) (lf 140202699612319) (lf 140202699612319)) (node (lf 3490125) (lf 8191264187117543702566) (lf 3490125) (lf 3490125)))) (node (node (node (lf 73735) (lf 12080840843) (lf 1044949475913236548) (lf 73735)) (node (lf 125906229436579) (lf 1026915284315570220) (lf 125906229436579) (lf 125906229436579)) (node (lf 120410282221763) (lf 8855491114249139077204) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324327) (lf 972891878654083092) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7600842271574581133446) (lf 102266796335162) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055131661) (lf 7527109346167288709164) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353741) (lf 6493884492663606050824) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007675) (lf 972865490777276442) (lf 1007675) (lf 1007675))) (node (node (lf 118207768879251) (lf 1008892088639291420) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550824099) (lf 1053965470187470944) (lf 12550824099) (lf 12550824099)) (node (lf 119311374647448) (lf 6272559594774731063308) (lf 119311374647448) (lf 119311374647448)) (node (lf 3178785) (lf 7674755349754201849888) (lf 3178785) (lf 3178785))) (node (node (lf 10805813389) (lf 1053962169773539418) (lf 10805813389) (lf 10805813389)) (node (lf 5033730115) (lf 8486421110491804434490) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179345) (lf 1044939576550342668) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490139) (lf 972881984525680682) (lf 3490139) (lf 3490139)))) (node (node (node (lf 106507) (lf 100066028216348) (lf 127558248759390) (lf 106507)) (node (lf 100616656707747) (lf 102266796572730) (lf 100616656707747) (lf 100616656707747)) (node (lf 1495239061920104460) (lf 9371981935014948159574) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411994831) (lf 6272631657866327261206) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805715081) (lf 981886982408585274) (lf 10805715081) (lf 10805715081)) (node (lf 1433647) (lf 119858982715482) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 6493974564656153624584) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 7231979445490303877146) (lf 3195139) (lf 3195139))) (node (node (lf 119307817394327) (lf 954857689203769388) (lf 119307817394327) (lf 119307817394327)) (node (lf 855784546461073558) (lf 981886985562701882) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122060489244826) (lf 7453160222693544607756) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244331) (lf 7674611236765148987428) (lf 3244331) (lf 3244331))) (node (node (lf 12819112095) (lf 1008898685977493532) (lf 12819112095) (lf 12819112095)) (node (lf 6778626117) (lf 8265123232001670463546) (lf 6778626117) (lf 6778626117)) (node (lf 1603336999258325028) (lf 1071975467966119948) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359079) (lf 7453340386469849055280) (lf 3359079) (lf 3359079)))) (node (node (node (lf 112711552966797) (lf 126455112622182) (lf 112711552966797) (lf 112711552966797)) (node (lf 128104984289447) (lf 1008918477992099916) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449747535) (lf 8855473108646722584676) (lf 7449747535) (lf 7449747535)) (node (lf 202317723467824) (lf 7231979443291280621590) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10403111059) (lf 1035944471856726100) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 954875283268862028) (lf 12819226795) (lf 12819226795)) (node (lf 118761551708356) (lf 7231916385199915925512) (lf 118761551708356) (lf 118761551708356)) (node (lf 3195149) (lf 6272631663363885400096) (lf 3195149) (lf 3195149))) (node (node (lf 50031738740763) (lf 102266796441658) (lf 50031738740763) (lf 50031738740763)) (node (lf 1532085) (lf 1035944474742407252) (lf 1532085) (lf 1532085)) (node (lf 105784551419033653416149022) (lf 7231844329804901122060) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408193) (lf 8781559996377811468324) (lf 3408193) (lf 3408193))) (node (node (lf 88521223381137) (lf 954863187030343708) (lf 88521223381137) (lf 88521223381137)) (node (lf 6912794691) (lf 8634031101774372962380) (lf 6912794691) (lf 6912794691)) (node (lf 131407143297191) (lf 7674566191972782178324) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539313) (lf 1044946176036126768) (lf 3539313) (lf 3539313)))))))
set_option maxRecDepth 524288 in
private def p41131 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x420e0359082a3fb0c0433a425b8086096a8fdc0df2281028606a847d014147e602391f88e1b1c3405051f98a6a015a8dfc043237d47de07491f5891e02fa8f9c0e923e3124405f5169a2d201e2897c049225d01560ac80548e331fcc38c51ef94660e4c52251ed8b8214aa3c2d13b0f0947ae0d18206a3d313f4093514fa29e02828f3c2e9223d479607491e28f2b20643ca51e380d60bd405f444d80da11328f0c31d017d1616363858488a301b422851df80960bdc05f51dd83a201848ec51db892216ba8ecc0f30271475e150800f030547560148078a25344a405047118e2202828e9c4fd02b6150a8e8c03f026510de30f8436a2471c1c0504255a24609523bdc77b0141200e40f88030d49473e1c98a5ea39b1a1c19451cb807e00b402851c9879210428e3c0cb05c644d28e2c0a701721b1c3238677065144d601f915b0f921d5c129800f000a44d28adc03f0df61c948ad514fa29e09623bdc70d0fe61dea8e1c6870649470615d8320a37f03cc0e7806306c6060c8d591bda2a61cb289cc013014244e436f51bb8f921d8a8dcc1e906ad46de02481eb0a36053a3c6c77d0f1945a68b480a0a36b087412347098e1202828d9c2fb0d1146c610d8246a35f029c19051ada10a1c028d5c0f302610a6e1b1829aa353135c2b4854ca237012c88d51a783ca469617c83aaa347018c14d4771903e1dc28d0c7f30ec1467e14e919d80ea466e3b187c90e09466606d82d706411e8e03380db05ae0202375c6eb0f451b9e3e486e6a32f0bdc13751958d82202c40f881c8ddf1bbc3d6511b85ee446a8c9c4cf0b6d1eee40f87ba901b203c406470f8e1e02823d3c81f0f4d46461318356a31f099c1ab46cd8d6615c4366518d81b24522414c82b105244028c5c15d00b5462624980bea30f127c2d5518581ae459a8c1c0a7015a02028c0c0df040d45fe14e875d814244e43ae517d902e1d6a8bdc5bf0a5545e610b85ef04b545de050914f223d45d64038752a2a31d0c842c8070ded1dbe021908482730104050915102711db6415876e86231d743b68310a10b00ac02846ff90321bfa3b5c76b0621200635286c1210a20028b9d16f0d9945c6880916f8d82421441446f18de220a4879516580c6010c10b9165053a1d448b6c8190eb9453e8a78752a2d7010c8b251698e0e205c37e516780ce0202375c0a10dd61c42385c70b01411e1e4038786a2cb085c12a51638376081a8b0c3c30a12101a8afc02922bb030c88e46e38082033436ec0a10e0e1c2c36e86e30de61c848adc051000604c23b6c8190ed945660369157891a02fa8aad151014145368a680a0a2a7201c39051518e42453e403870aa29b1c348a5d0cb0261452603381bb01011c7640b871ca28f010401680cb223b0144050911d0de545163f9872ea26344c43a75143839e04c28a0c04700ad44fe40b874ea27b011c02a513b90321caa89cc8190e1144a6894870e833b01a40ce513781ee0532391c7230fe61d5289ac13100a244ce38e9131902e1bca38ac8190e2944860359120a25f057402b50bf80da42fa896c215225700dc116512984a61ba63748756a24f0c0c1ad5125905a1f9e40f87e6a2471d5c05086e90e1d448617f82b4812f026c04b911f842e094a3b5c0a10ed6447640b8706a237086c137405b808e016a88cc04b0606086c13847fb8cfa1bb637687faa22f159c2e551158d561b2c83bd0770d6d444e0128246a223128423641a180d206821d4c49b0b8d0e9e1d480b9074d443e32986d2a21b12bc870510b84461aa2377c6ef102544260a2835aa20f01ec23a51058d5a1ada881c17d0359440635590f2a1ff110c23850fd81ce082a87cc6b50806142a2dcc6c10b7243e440e50fba186009a87cc81f0f9d43de26d853321eb048428050f38d721b32878c4c30d1d1ea640787a8a1df1e943dcc82b0f7143b60728320a1d7142c3d287b190561ec2874c2ff0561439e17e82b2a1cb0fbc23650e3888611b2870c6b721bf16d4267c80d101e1f42263c4c70156133a86ec4d309e1436e01183f0a1b3087416782b0a1af011c070828300a94356023828700b50d261a480fb0249427e1e7909ea1a701b424a83cf08a1434607b8124a19f126c0f585250b4d433602380df02c6015a3c4c78921971fcc39150c9816202dc01350c78bc2431636087d9101e2082861c21f0d5143060268495082142fe24b8450a17b037c0ee815d040d42ee344869105f642e624f80bea16f03f427650b5892242ce0f085a6a163037c023816900ad42be0b285428f83205c3e050ad82ae03dc093420f814a02cc1054209841e029c10450ab8b8642a624884cca14f02e410550a5808e03841418058a147011c1438058a1430394193509f80da1254224509180da0f2c848509d891e16a602683c9082516962d480bb0b49426e24784cca133011c0718058a12f07842e184910b554256023848f0825424e02380e300ad4246232848d0891423e2478410a11b08fc013508b8d7a10b4844c54b210f1b043dc90859056206a841c3010569420611082b0a0ff202c3ebc81f0fad41f635e82c5858a1b043b387fd104541ee353826706b541e62ff906ca0ef202483ac82b105141ce083819aa0e3137c2708026a0df0c3c33f506d84420bf413a506b8d7a15a426b854aa0d312a48325067861e0b12832c4030845) (ReplayFast.packedGroup 6 0xd8c10b91698542452e3af917504a51d5e3ab83b11f791d5e06b912f22ca1d5c740914b1dc1459690c8f8c814300fc0505161891647121cac1d90729453e02f916884ab010c12a51478086453a891c6b922e520ae0e49146904f0bac910429b80c60a6a21bc065086d16162458584904b0bbc8ee4823808a45e240fc48322c1207635c9170903307249044817809a47da407c1c923a1201e0e491c68ffb017c8ea47f785d245923fac6b92229014601f80508c4b1aec31246278d76189a311c6bb0c45188635d86208aa71af42a9454f8d7a153a2a5c6bd0a95060e030818284a7010c129407980be01e214ec063053906160308184831301840c4407580be01d2219c0650865101e0228406830f01840c342578086095a12cc04304b104ce0208132826b010409a4137808204da098c041026110c60328430886b019421a407780be01da3f9c4ad08b90a8603182a08d931ae436443678d7e0d9a2a8c6bd0aa1153635e854c86db1afc1b6436b8d7e0daa1b4c6bf06d11b2e35c86ca853f018c14f4055809201523d9c80f0f651f6640787d88fdf207c40e479b903e1e6a39bc81f0e6d1b8640386e08e97201c3a54717900e1c5a3eac81722451b6e40b86da8f07205c3f747818f061e023bcc7830ef11da63c187688e7b1e0c39e47d38faa1f4a3dfc7d50f7d1ede3ea87b68f5b1f543d6479f8faa1e7a3c9c7d50f251cee3ea873a8fd71ff43f547e18ffa1f823cec7fd0f391e463fe87908fb71ff43ed47e590561f923efc82b0fbd1df63be87f68f971df43e547c98f921fd23a6c7c90e991f1e3f987c68e8b1fcc3a246df90321b7a3a4c8190e911b0641386c090432094360481d903a1b0240dc81b0d81201641186c08dcb208436046a5900a1a92009c6e500251b8637080128dbf1b7c00946db8db6004a8f3c04323cd450e0798041228547260e39228a32f012c8cb51a98d7a46a2366c6b90d99439e03590e6a1d301ac87450d980d64362847c04d211d426e071909aa157039c855444980da1122044c067011102160338084a0f3012c83c426f809609ba225c06d0895113e036844e84eb012c13a4271809609c2139c04b04e50ae603582b8856301ac15842b380d60aca15ac06b056942060359080856f01ac15b4413809a104a0a6c0490299054e024815282ab01240aa408380ce020a043c067010d05460248150829f01240a7507380d241ca0cdc069033506660348198833f01a40cf4415809a105220bc04d082d10460268410a1830f3c86051ab81c6428a836c04b20d9467e0dd81630e51447e3b790b582d23e723b7c0d722811c8618391888aeb1c842ba876f1f191d3e06882e300861d3a3b7cfdf244e3ef410b8ee100c23f7c17191371c461dbc6dd80c7057e00c40d4919e8edf44dc7118fbd1fbe0b8c02186f71a1a03343a7c76f0de6205c3a7911e8def036489745758e4248ac2ba92350dee452485a91ab239146766e7851d1b8942d603082e51f0a33dc7828d9b06c603340d38029057e467237bd213226e0b9403190b51bde3b3c66d8d71042e0afc14e875f100e1bdc91850b580c644dc17281d106c648dc10b90b4a47333240d48cc0a46f018c6cd8e07057e03c40d4829f0e5e060a89bc1dd0092055c89b45758aea48d676d8f87245f3ecc3d0c06106c60bbc10b87a0a453018407881a5030515d62ba92128ecf1ff43b345758aea47ac91447a185421d7c3a9c8070ea515d603182e524561c842ba8217245e055c3d088070ebe0a841b18cdb1bde48c4919d13124651d4e3a992338086447a918c0cd0edd48be0ee875b837e1ca606c82068aeb036403182e524561c8467b8ecf007e03340e88363245e055c703802b01e2014437988170e521d6c0c181a30ae948be0ee80d90092054c0ee820d1f3a14742e28f97083e3e6a040c0d900ce0b6c040522b8e4248ac76d8f871f660bbc10b9211009207740ae90bd029a068c0769220a4571c84915922f00ae4722917c05723d548b691681a7034a3522916cd83035237f28f5d1ab22911d8e14e87630f921c148f58074a443018c0e883632442060a915c05724530ed478251d78b663e7a395c0630e8a1d043f988190ec21cac8eb519da33a0a7a02bc04902ba037c02b47218e423e347ef8ee11f7a452c7405227876e3c828a5c0f3039e0b8c021911f22961d52390c3b11db63e1c7d98e7500c20d8c177821705421d7c40387210ef547261da8f0a8eaf46ac72581d505ca1d5c8a4c3b51d751d5e10b80630086035c88f87570ea61f2440387250ebe04c414e80ef057645246f751ab842e018c1728363216b0a843af88070f431d4c02182e5223d1dee0e8804323551c1e2e190b481430334028802f2022019c15d808508a611ac81180a1083e409c80c9025009a126c28c8051005e472480840a1814211f42d98707102e1e8418784b68aeb018c033829f057602021cac5770aea1dec1ca52258b8a133220cc04d0831488e0f085aea4431cbc150521f8b5616b490ec4e30ac5468632686d68e5f4684397521b81ce132a90cc3b11f0d485e0669134a42b073c89a521387623eca908c3b107663c52907c6310ac22e62906c8170e51482e24984708dcf004c3738756a41303bc098520780d2079c8f94059808e0162902c0f9004d480e0ee80bea40304f408451ff843609223aec75d0541)) (q (ReplayFast.packedGroup 6 0x467e06f80a1223e025c76a82e3233e073c8bc519f83be467c70680f100ce037c03080432412094c1098f5d25461c2c8a981311cd6462c1438fcea54749b47e492a1a3563f3a904c0df0eaa432c0989179a25e39aa04bd11f042e0b8c8bc83b7012d47560ac9140812f025c6b88ebb0142475466d9209254147560ef919f1bde4754950c0811d954a662928416a47b0f2494c4e9d9cc63a247498e9d247a3a6294fc15b236d45468a881f6a53b41642459054a3ef1b3c8fb5237858248da94dc45b00ed447e767911f1f094a662928410a52f03741748217008600bc7f3846b010a0aec14e87f722da17b4384909d08023fc2948c02b25214a568658012a527123c2645277a4ee11ec0268ff0a523033c947c2e9251b48cc028528b8f7e152a8f4d1e9041549b6936847b009a3f12944c76d10354a1e1e4851908214a161e483f0a50700941f9527da186092293bc47d24ee07b47fe52798a1204ca93bc47708fe49d605f8307200149b623e926d03da3f32936c47708fe02fc1838fd0a3ef0c1c3394097876e025a8cec47d1a4e1b3c69147198e32004a3b1c3c908311d6e15d8084812f447c10b82e1012e03343ad876323ee360a3b1c75b012e033488f82e101421d8c073919d24e21bcc028926d0052055c92e519d83be033410b82e124ea49cc028802924ba373407b841f233a053a93ac2e1246649b2938c21724e149b6066923100a200a46a447638eb6025c066911f042e0b84050926d0ec6055c92e91f7857e00a48fb4763842e077c3b1925d226e03dc1a8814f1b9e145e28b86a8a4db1d6c04b911f042e0b8493b924d24da0afc93a8d48a4db085c170829d0ebe421493652778142077c3ad8097223e085c3b18d4923ce1ba437d92308ec703341708063057e00a43b151e98a8a068c0c2475b8eb6025c066911f014248247809277249a395c93e928301ee479c37486fb00a249e4017807b1e5647a47a0527da49a395c07b92091e020334170927d2507056c7a05281857649fe0e09166a4fb07a40248067042e05340a7835123ce1d44374916d0df60a7402882bb005e0214795846b24263cfc013841f21863d0428a8f32a4f71b3c2d7527980a200bc7958f411e8a178c27e83f88e5f060c39782a0a4ef1d6c04b911f042e0b846fe9275a46249ce3799271a27e094a3adc097223e1d6c050526fa1860932935c49d0b511d6e3ad808124d549b6918926d02be3782936d2311c7149ae9049269a49a398c0af8f788eb7077c3ad52658d9e0eaa931c3a70e0b0e9418386d0812f447c04b80c1018e1c146c18cc1225e4972382c09701aa447c3828ce51e7e498c78091ab1e89498e10b82e124c51c1688f870501024992933c6451a4d499610b82e119e2498e15e914a8e0b433488f80810e0949869268e968e0b1c140ae924d1cc647546f047058182450204bd11f042e0b8404b870522f2360a382c21705c21c148bc8cc0a4bf330491c925b19911c1686680df2282057492e82bf0e0949769268d5e8e0b085c170829d23761c149268de11abe00c40d48074a4b700c403a52598576452a925d24d1d39025e88f80a1012e492c67280d72282056492b524b83be03640dd820702c6055c31ed24d199d025e88f82170142492c67280d7012e0c4415e8f0100b20a1c7a2431185c20c4414e409781ae019c92c830f008e085c02182e100c61fdc14e863d0ebe46ec3879175012d18f623b863d017e0c1c7a3525983d2495e9268e56a497492c66491d5010233c292ac1bf22cd494e36783070759492e9259251857606fc8c2524f9bc249368f387232285492e88f821705c2452a924c0d700b1491e07981c70e02454c09852458f7215ac2a5524381ba49062358084a47f107c7ce8fa11f2e48f627e85e324770f241fa5227842a00b48fb511fa23e489a91bc033042a01d48cd829ca44f0edc782511f8142447c6cd82bf244e366c70392358062031c917c1a900ea1c0438b922b81e20442913cd9b219a33dc913922982ca3e72913c0c7057e077c91380e71f3648a473380f7029e107c7ce851d1f2d48a60149210a44f00a410381a3244301d48f58700a4331d2c1165213879a1aa2908c0512266450a88fd11f19ee48240408f56a4130334170802d057a08548fbc29d0ebe47ae8428050a3bb164436851d585c20af48b9c03722cb085414e822d0e961d7a050d165014245ca8b4c36322d144f606f8163227947460d491c4a38f20843abc7d30b69028605087569fbf039c2644349834606a47068157069102868b282e30142085c7ef8d7122f30afc8a5d14b05393f7e10b82e322963f7a8a4d17523cd3f7e150829d06c60afc6dd40a1a2ca45cc0508757a4263ef23a7cf5d010306fc0404575a4623834252c1bb0e5102868b282e30eae010c2ba8063042e3f7c8f58d0d1dc23c840668807038e1d3c8f38e811c461d443aa86e922da1d1437d870f053a0af47b780a102b64092050c3490346033405081f701ba1294811434986920d5a7efc21705c63f7c68691e70ea21ba48b686fb053a0aec8c692311c453f7e10b82e323ce1d44374916d0df60a8414e83630576336c8c692311bdd1d5e3ab914924223f7a8a4c75722ca452478583b51f7945268bc91491dc147160788826a2f3085c17191e70ea245b41508363244d1d5e8b2875722e73f7c9178edaa2e3) (q (ReplayFast.packedGroup 6 0x33dc7c680c30052381c07890010136472402850019d9e400467b4f9fa41a01843ea818308fe11f41b08fa324ca3e7a8e4c6f30dea483437f8183052e01d2800c0e51f1a0be40618029246e3d5c02886f50dfe01d415d90009f1b068c0d381a91e0a381c07281df23913b6e38d8cf71cce366c0618f851d9e3e3476d9178a45302f42645219884248fc7c84edb9d9e3e1438d8cf71cce366c0618029012e3b6c02851c9a452081a76dc1a71e0a03947c681d106c60bac061803f00c21bcc906917d0faa0a8414f800f042a0aec0c48f570a8a3b6c800d001064142d62e1820a9db70bec7d1847f09163e6c7cf86d3212d399e04b80db00ce1c6c67b8ecf1f0a3b6c78280cb216a45e47c682f91cce00b40158f571c0e07043d14e678196071c01f806100a21bcc37c90850e3a1d140fb91c92286399a8ebc1ed0749472602481e9017e11dc38582ed1f461c8485c91d71f3545e67ff86f300a2000c00288269fff0d8c175920d22fa3ffc00782a0a16b036c7fec1a31ff30b648b34edb812e036c38d8cf71f0a3b3c7fe8edb1f1a0be40408f57005a3fe404780cf1f36459415d8321064e1a1c1474ff980a21bd438a8ff9037648ac7034edb99ee3b6c0dd8e0701e200ac7ff872d0e2e0442800c2851f413ffe1b181d103053ff604b80db0e3633dc7c281a30f463d5c76d8f8d03be082c7fc80cf1f3617147ce4ff9805a085402886f50e92385c1164edb99ee1e8c7ab80db05d600b48b28e178576459a6d6c0e100b11c6e7678f851b5a3c1438d8d9b012e385c76d4ff18c62220270bc0c5034e385a38dc0971d9e3e146d68f0507663e3438d83c49fcf07048c24e7585f207b48f9471b9a063d5c7f88e751fce08540788037223e1c4c38d920d0e9a472414b822c9a070be46814e7585f23f9c070803722ca0aec73a83209fe306947f3ce0702ce3e727d9c1ed21713e1e31886709b5b36b404b4f67806248c278ac64f017d3b6e8528f569ceb0a247d04e17858200cc10a807524321c026d6d0b50789340e1419198994749448b243c581c24502050c2d92319025e04b8edb1f663e1c17480a11ece340c9268e75078a3c540658ca31b5a00a49464ca38196071c0f4806105d2010c65180dd1ff24a4470b8ffb01ee056c0a7917922ed328e03380cb038e07a4024806105d2010c6518ff125561f543798051252e107c7fc4ca380ce032c0e3806105d2010c6518ff9252e1c8402890010de63f9c3ea4ca38196071c03082e9008649dc8bb46a581ee05521e2cfb3249a39d410b806105d2010c6518fff0182024406780c31ff236b4033872120024ab47f885ef0fee45ac15d87510eb246348b6877d1c2e0a84321864901e200ac1b286770dbe42ac1e383c51ffa19fc36286ed0d494ab60338721200207a47d9821700c20ba402192ad0bda1fdc8b582bb0ea21d648c6916d0efa385c150864901e200ac1b086c30dbe0eec0df908f040e05141d352ad891e105c28e8ffa9fff3ffc6d692a980524a3a93ac6f3233f44fc8f34fff83d2012410b82e90086019c06c8fff0bda467c7fe90b923d240042f78ff0a33f0364033806103a6467c23b848b24e9467e38487d522da1bcc14e8051057600ac8c68e169fff0ba43fb916b05761ba48c686fb1c2e00ac0284fe785d2027424592971ffa01448f486f30bda44fc8b5472183d201243904f67812e467c78a8f871f66085c76d806105d2010c9268e752552030406280d31b5a3fe48a081591c2e03c40d28fff1fe23d9c01b9165223e0aec38980850db611ac1de8fe69fff3b6c78a8e17034a03c47d98061091e4ab47b3cf6723563ffa956c21705d2010c01b911f0e2644fc36d916b077617b420952a99f0e3b6c9268e75255205847fd52ab88ee122493a52a99f0e3b6c78a82e90ede36b40d392371ece016c1438ffea54307dc03b87418dfe1d02918c2c122c9467e04b8fb31f0e3b6c92680571ce945e623d847d1fe214947fe511f806e0442252d21307e9025e04b84a5076e3c2a3adc46b0eb515d69448366894b447c04b8ed505c6129406080d5019a3f2467e917922861c94374825304264a847ae44a58142447c04b8ed505c6467c67e92151cd612946d0857503a63f343839230a3ef127c8fb523d893648f294cc3c9082148c667e802900a21bd438a86f3227e0b8c90a8e6b04a6003c9188e0d01ee46dc7e5523199fa00a40d481108aeb33f417192151cd615d4383c15f1f9515d602182e300c233f401480510de61f5423b913f241a485473581df04a6096400785ed0aea053c01180f7083238347e281a908f6121c0c28fc91f9a151438345758aea3f342438fc50a3a3f2a2bac5ed08ee14947e2847b09123f247e88fcf0d0247da252c097223e0b8c76a919f19fa485473580490142077c03380d90aea074c7e690b91fa212940ab8e0d24621bcc89f82590bda17bc7e2849b0a4a106401183d102aa49b61a886a8894b077c2528cfca1730c1c85c51e989364a622bac0d900ce0b8c90a8e6b0092077c03080430aea055c70680f124621bcc90687d508ee49b405f8fc9060e3f4424584891f9a3f142e1852523d242ca2bac1df094b15d425287290dea38340d1871501e200ac08852a78e2e1c028cfc097233e368476a91fb02ba058c7358e0d01e6450c0d48031254b1c7c38a8110a547450c904c72304b1) (ReplayFast.packedGroup 6 0x85c031804301e61cbc1b083ab2286432c386847f2339061e0c3895519ca071c174924d199e07a402482f913c233040d392371cae33c47f882851a4927860e38e9e92ab061c174924d199e216402481e913c2330491b8cf105f249c437e8d25050a0c8419482bb0d06497c317815712a93a6e0f481571a4306f410349e185f20ba403380bf08ee3bac0e98d232172126c6938d190bde1fdc8b582bb0eb20c9c3be86770c8521660f481a3040e057c690418785d2061c0378e9b1e0a3e8491b81e905f2015478081c710b10156023828300aa3fc40e180bf13c20b54192864f0c5d21660f4804705f2395c7fe8159038621641448f7c9f4301bc1748217034e48b402a82831e0200cc16092710e8e08b2782ce9b05d23c1491b90a51f3f49347314f05834e495a74dd12f03be0be417492710dfa3a6c91b924d1cc60a0c89e83211bc20aec92d4e9b834606a41038163249d061e0c38e9b030e3e7c6c181c703d2011c17c8fa11cae3ff40ac81c31e0a21627fec1e905f20ba410b883710aa479c3a8916d053a0aec1938f9b1f4719343174fa1a3aa48b27cfc04703d20be403380bf08ee0ba47cf81c703a63d0c85c849b1e8e3ccc2f787f722d60aec3ac877d0c8619dc19282891e893e7e02381e905f23a7e0338e569d37497403386f7008e0be417480630086493472b917703da3a6c17c848b08fa3a7c93086851f2f0b641934e57817e11dc77546f7838e073c72b4187808e0be40ef818702ba42f410686f71f363e5c05f84770b2a3bac0e98dd09f370e0c1d54f9790723c161448dd29dd70ba410b8063008644a20c3c2e9030e068c9268d5f037602046f08e630e5703c4251d11f24e21c4a0c3c1df05f20ba41038163030e357c6f087a3230a398c15d9172830f0ba410b8043039e4974023806300ce461405f82bb08ee45fa07ac29705d2085c0318043012e03d407080db01ca03a466d8d0d19ca33043ae8d1f06c6069c395872f05423ffc0fb800322da1bf438484a300ed03d614b809701ea3b840c38cda880b0ba410b8404830f061c64fc3b31d750e560218819006e03bc952418785d20e540d187611ae2061c91b8e4b193e3b2a3b0c7611c96462c767c2891de51d860dd8def0346075407781310e3e1c5488f8ecb21463bca1cac2e9042e33dc6b881871c96057486b8394880b0b048a5418785d2085c0ea81871bde44f41418395a3ce3b2c3a882c122da0a720c3c2e9042e018c021803101de04c438f872521961b7c374870d0776096c23b84050bda104c77540f5852e0ba410b80630086025c1ca8ecf0eba3e5c7828c8b1a1a33941b188270e560a8407a81f70ec245b48a28709103649140c34f0585d248dc78290a51edd3c161749237042e47448df8f051eae056486b83b31e013e5e03782e9042e069c9168ce51e420d8c150875f22a61d2c3bd8e5702b2435c7808033058208b2767c2e9042e366c7678f91a2d23432767c2e9246e1e847b7828323163e326cdc06f05d2085c0d1856b1a1a48e41b182a10ebe454c3bd8ccf03ba055c103456b8f42493485e8e80872b0a5c174821700c6010c04b83951b361d747678d0d198233941b191bf00ce1cac1508ccf03ee1d848b680490b624514384818708ee15142b58d2303d6433c05f8d1905f612246934ecf852e025c3d08ecf00b13e369268e809f0b0bec8cc4f57876637f2782c3b31cad366e1ca8297042e366c6868cc1104e46fc0788ccf1992077476dc15722c5366e14b82e9042e366c8b48dba9b3706fc6cd4ecf851240a2412c0f10e2e454c88f88251ede327e141918a872b0a5c1ca8c9f1ccf34341d98ce4993f0ba410b8c9f034633da1cac39503460a5c174821700c6010c6cd8d0d19820d8c0e8806705421d7c8b691530e121dec23b8ccf1c0f01249014d9b852e0ba410b8cf71b760d8c150875f22a61dec85e8d5e99ef0ba410b9259230920968a18e80872b068c14b8097072a20947fe8cc0904b0ba410b8825193f36ec916836305421d7c8a9877b23aa357a412c1a31b351d760e881c71e411c6e0d19166872b025c17d80b905d2085c031804304161c6c2e183951a1a349c691836303a2122c3ae4395812e0bec05c820b0b860ba40318043217a0d746cd8dbb1baa37446af8363241e122c1ca88248e37025c17d80630e3633dc6cd8d0d193e349a6cdd1850626016238dc0971b9a0b6438d4cf780c636ec6ea8c9f86c6074423f875c8e37347c8c28dcc852f025c7678f850e3633dc7338d9b1db60be47c690011e0a381c1768fa3052e02ac0748f9b0842107c7d08f911f2e0f242fc8412852f0bb47d181c7018600a464f80510de61bd437c920d0dfe1d1403a81f705760a5c1938183030e206c34280f50f723e6c2d9854a9c0f025c7678f850e3633dc7338d9b1db6400478281c71f1a0be406192371eae48ac05380e91f36030c014803f2432108420f8e071f423e447cb80f10bc60f247cf83f30dfa114c03b522b812e3b3c38d8cf71cce366c76d8f8d0186400478281c7005200fc03091c90de61bd437c87d50dfe1d1423b807703ee114c2d884a309923e6a8e4c0c300520142800c0971d9e3e1438d8cf71cce366c76d8f8d05f2030c01480e5239240041768fa300a21bd437f807505760b041938f570d0a48647cd5001812e3e1438d8e671b36400476d51c99d9e)))) (q (q (ReplayFast.packedGroup 6 0x23c06083c7245a209425181e900aa151c0628d91030e467c38945479b063d9c78044a3a4ba031492b43c785f2085c048808f0182077c1e3815d217a435c7cd86c30712428433b91e70ea21d648b6877d053a19142518dd505823dfa251c64d0cb2215476743c7811e49749268de11ece4294731436585f2085c048808d011e030403384a319163324078863d0ad6339439780d306ca347c9268ccf009207a43908e75102e349c6918d190bde45ac3a8875922761e343be81850c9215dc2a386c5080e0f1c400471b8122023c060875f0fe20a7415d83270cee1a14933463d810233c4938924d0e26333c42c818689470304047863d00ce0be410b8ca11d9e128c069871b0e564964413c2f9010a12ec193472b811e38dc681872b1eed1c6e0f4806705f2030438d81a5104e0aec39088170fee38f42f78e2e894737f468180f11e0200dc8b282bb0e36128a650c0c100b20a249254827834a034c71b463d837e3c121a4c28900b10b161a482c5052e03d473380c10c7a49348ea8e808c7b085c047916886930b1404b829701ea023c650808f227a0a248b89028858b0a5c10b80f50116023c0608097058a18f41a48d0d104e388c79080f101a6408c8528f6f042e010c01b9165223e0aec3898085227e1b6c235916b077640442f69095077a4062413c217104e03c47ab4d0d904a03c44138dbb018a3c82412cdfd018a35221a4c297042e025c07a80c1011e0b1431e88250692057486b91711c4636ec7b38f6e86930d247c64825842e1e8471188250ebe494414e463d9a1a47146644349842e46fc6e242c5834632841a48d9b058a0a0c3d1918b24b90d2610b916906910b1665081a31b360b1485e863c9943085c7c8463d9f3e18f492e8037230a1d1615d91648ad733240d28ce48693388c0d28f20858b15ac66440f5852e025c18580f5194236b41a48f431eea368401480510dea1bfc03a874504520b123c1c6590da11d1607a8097052e36b41a48e9f1c1a3b547ba8da100520144379871d228639ac07b8f430dea1bfc03a82bb0df21d140278f7d1e16071c0fb878301d23f242d98fcb253e3f323c1c6f30f060be47bd83270642007c0588677051e183c341868708263f447e48fc505e211fc2f786429efb03dc0f482f901ca055c1938321040e053c106828f1f36164434186d09eeb3a7c70681c11ee93dee0e3806100861bcc37c90850e3a1d148a181f71cd601240f48ecf08ee1c2c1788fd10e4242e47e485b31f993d0e74f8e0d1daa068c7ba8da10052069c0288f0b0de603940ef82070e3a055c7a14f7581b63fe274fced501e200ac02886f50e2a044401580510dea1d240d181a91b42036c3d191671eba0aec109822c869336b407a8ed5052e025c1858fbd05de074490a8f731cd63d741a482ef1ee63d740e8830b01e200ac02886f30dea483437f8e9f1b4206a47ba4e9f8056014437a871501e21e8c0d181108693383474f8da10052014437986f5241a44fc37f8253001e0d247bac07520fa06121a4c1a71e160d2489b4e9f85de3dcc7ae82d7231a3a7a7b9c21324e6472a6d6c0f51b5a025a7a1d1431cd53bce24e84129b5b3bcc6d68cfc9e0b0b648c24ef399fa0a247e74e9f87663c2a37bc28323160d743178a6e880342947ae418781e2447a07ac297012e03d40c384010dee3a7a74ec0e92399370694483688def100417c919f0de6472c7659199050a3bca200c401038e1bdc6e092a91b053a6e24d84189b833a6c37bc401039e074c17480671b821bdc93886f300a200bc0158d2500923c1473a8e9d1c753c160408f7a9d3b036c03382f9083e3a7476780811ef6126c7ba4e9d9d3a378271dc0811eed1bde06d806703a6071c17c86f71e8601247678e7509363cfc20f8f329b830ba491991ca880338ec10b82e908020a7415d923300a23c140178029005637046a48dd3050a178c1a5824e9d370ba407292710de60144014802b24ba3a6c6a44f05a39601440148d909c7749d471d4ecf809207a405f4e578382460a71dd1cb01b60be4028802b1c7646640338e569c773b3c3d18285038238ea767c0db00ce0be472bcf9f009207a472b4d2581023e7a0c3c0f5030e0a5c6928e9fa55235c2692cee1193e0ba410b91e70ea21ba48b686fb053a014415d802b231a37ba3aec5910da9061e07a829705d2018c0218097030e036c07280e90eba3a7c6dd90230052493469280511d02388c81286f301ee056c8db87d508fa409a74fc75d05d2085c1b18401054137166af91d11bc127860f5814c830f03d414b809713c207446e281d10eba0ba410b8187231a388c078802b00a21bcc37a917d0e2a0a840bc911f01023dba4f0c29701ea0ba410b89e108020a841b18dc5a55236ea200c2e900c6010c3af916d210a45d4384805122d611dc0178029080217b46e085a91b89278604b829701ea0ba44f081871a4a49fc7114d2580564a3a4f0c2e9042e018c021836322f20a840d1875f22da1e8c84291750e12472c028916b08ee00bc20085ed1ee616a47ba418785760b5c9138f6e81eb0a5c04b80f5030e336c07082f905d2085c7679259064125561c083a48e7f198c3684187830e029c05580e101b603940748cc119ca347c0d38955199e071c17492711dd61cfc23f847b08fa07dc6938d191a4616c429286cf0b5925560e382f905d2) (q (ReplayFast.packedGroup 6 0x17c031854f1226162c35088f10fda1b54368863508be1894493445f871a328448f863106de238c35f845e8fdb1a844788ca1123e162c3f686d50da20e34314845f00c2018c35f8c9888bf0184032805f10421b0439d879f0ef2117c66784a110d6172c0f881ae9933340c64c47ed9256019402f8063124e1b4431a86258c4a1fb43cf8cfc8d43328448f858b19ee15742af8443124e1aec94486a099ef328448f858b0daa1b441838cf7088610ec3374cf79942247c2c586d50da20c1c31a84d119ee23f441a805d00ca018c2b08d0d124e19bc31284930fd21ea42788d1987ae11b2686c6d503ca1b441838663017e0dc426083110406172a645c1e50da91a86650891f0b16110c49386bb0d421fac40246a180ca018c31286270c6a1a8436b8c8b1a070dc44714cfd8956117a67bcca1123e162c26e855f00c2018c36a838d0d520de447186bf25120daa2a7cca1123e018403287f10a9e154447e856709a2135c48485310a4e171c84e84fe99e30aa43164ca19942238c1bf88b099cb18442f34ca18d7e1b0439e8ca110d60e1c4584cdba32a1ada667c06100c60e0c1b588e299931e743de4cc1843a0aca413c06500c6209a651c80d0fd13286030805f193f07d40d74c8b80c2018c1b648598922131405f482580ca018c31a864d1049209e2e98626904b18944934801893219ba3f8c4d50aa11e2e021878b0f0e1ba4385800b04b51e2603284850fa91d8603380d9017d1d7e22684510eb70f2c23a47458eb6073c3a2475b8eb639240eb8ee48eb707540e881d91c9d1d3e07390b48e8b074c0e88e848e83033c06180cd1b5d1cbe0208509103e1e24099472b80620104062872b10321bf638e86fc8e5706ac03a471b85f61a1438ac4930cdd16662cc871389c61572383c1e301fe066237bc55720e51b1614291c28c9301d43a081f68c7b041419981988a8f03841a444a3a186047c202c3430d51100627185870ab90ef60a681550a3605d21b2c0f903b606d40cc431183320674083855c852f0af410a8310845b018402182ef03a244a20c3c2f9064d03d62c885c681430394103409787a21aa202ac387024d00ae04b829701ea0304047802b00aa33f406580cf01863c2c7e48da101423b543a7818705f23f3c3438f96830f084c7068fbd045a39ac0ee82530ea21c540c381a30e0e081a116c77b0e46094a02ac02b01ea023c14b809700aa3c2c11680c506ca3682116cf0b1daa383485281a508090236109825280ab433414b80f5005601546d08ed5011e025c70681a9077a100202ad0cd012e0a5c07a802b1daa023c706808d1a063d7401b81bf042642f48c28e6b057601548a1408d9f7a383404681a3045a10167ae83bd8426061c129913f0e2508b61418f850ded023685e87a3230a39ac7ae82bb0ef6084c01b8055845a1d34392402b81ea02340608297012e015406580c300563aec6b883bd014237ba1dec08b1c9606fc0ee820702be3bc2045c0ef23ce1c8c098402b81ea015406180cf01960244046808f01820a5c04b802b1b06373404591711b760be40ef925d01ee055c0a78207041a141c8f38f9b0b62170c3aa86c31ba20b163e385828117352407891711b760be410b92710e26497404581a3223e36448f3875122da0a7415d8321050a374a045c1df040e057c6e7402b81ea015406780cb01820a5c04b80670056022c17c80a11e7e495c0f48721102e3d1c2a38f32811700ac07a805501960a5c10b808f011645a4790408b842e49648c6402b81ea015414b8097058a0be403380cf0196085c045808f0182010c2028dfd1e7e03c4015925703d21c8440b8f471e6617bc8b587f70ea20aec36f83bd24823caa202c2f900ce033c04780c103be49c438984050056128c31e86491f36349402487211cea1b42324c7a324d2081a31ec08f24e200ac0788713009e18f40d1911e8c7b077c17c8067011e0304103820b0b8a05c476784b90e8a021a251ce3b030e45940d18e16880b077c17c80671c6e205c9268e2f1bc21c8471e841d0bde38ac3ad87f687ff484c1f842c581ea015406780cb052e085c045808f00860b147908dfd1e7e0d8c078802b05421d7c8ba86e1077645ac1ff85ed072a3cca162c0f500aa033c045808f01820a5c162840522e206fc0ee820702be4092202d24f01e200ac7c6821700860d8c150875f22a645d4370877b22d60eec1ff85ed1d260e562478412858b085c8b4902280ab03d4046808f052e025c02a8cdb058a35c40628ebb094643346f742c586ca0b14770808f1bde101475d80d31dde0b147708d031d9637bc01b806705f2023c06091650576461441381a31d9e0e5472544059a063b2c01b8ca2858b18f41628d71018a3aec0b190d7080a3b2a31ec08d011e37bc1628d71018a3aec251cf6723ce3b2c3aa82832196462c72583c781de04c2162c0c1193e1d8467b405581ea0a5c04b82c500aa0f1c25180c11982031467281df0192347c17c8217249a333c0ab820723ce3e6c8ba86c30e35128e060863d23aa128a31ec0c103be058c690456b89b613fa1e3c05506ca019c17c80c1249a333c0f483c719ca034c68f8721102e349c68c85478bde4a043fb43c783d23b6a1b2c2d91fcd015617c8217011a023c1b28055199248e466080f1019203143978d1f19ca0d840ef83ab0d86452438d405585f2) (ReplayFast.packedGroup 6 0x3734315517f888611ca6c8cd910bc945e6151862ca2ef01cc8b9c8050f3a118a3f4c5d30fd218828b8c56d0a9545a631b85d50c414596260916380f611c28aec5371b05455611485dc91db1ae435d88ed117e239a745c7a51ac31ec42864d5d895619ea491c06d00d2158222cc4591ac211546ae445988ae1164745490f9246243c2b8891c924715a42bb8922a2970f0c89c5149895a471a89ec3dd200144be2b38560a2533a4c2db511f89b6164429450d780da01ac31850cf8f5a13c285cc64b0d152496036806b0c62249444088b9216b090c2f350a382fa0da284ac3f508e541f62988cf6a053121432387c90e1d409e0368067097e11c27f8c5d30bb937d603680690b161582466c06b119a3fc40d381a91be93fc6466806700d634fc0d28d789d8310b42a54eb189aa13ca6f3c06d00d213742b14de589b614cc2804d7d8ace1b526b5c4a111bb2014376867a8eeb0a641b686230fd61dd23fdc7fb1009234640287db0bb52336033806b00d235a475881ab1bcd231629a8ffe8acb01b403484e30b36159245fc06d00d63e8a430c6bf0ae920ce0338069072335f46b5405da04e22fc00d80ad029a055405788dd0a6a057c46683a500ba01a443088d102fa07d475a405d919a006c056814d11ba057c0b0815b02aa14cc29a851b204e22fc036806700ba01a44688861106623140be81f5071e0e446f28d651d763b0466a810f09064572466c01b015a055481488cc91bb02b400d8155205223744664df79c4a06a46de4d7d9fe237dc0d48d7c91bb02b400d815520fa409c45f80af00d20e94430817d212a1d7446e83931dc5425605680a3041642526b5cd6b1d694256430817d00ce01a46f98ebf035635d2843c17d1b8141f6056801b20fa0532842c4cd08e141f683e8123111d41f6056801b02aa40a446691370216409c45f86bf10c223140be84d510421cec3df81ad0a9a07d42b385c911a140a603680692439409e1c3888ea0471bbc279501980ce01a40ad815f038535ce0d581a51ae54046036806708e1400647e84f09fff16442e44ffd8c9a1a3a7fcc6b7101637a63eb87ef0d3617726b5cde9035635aa7f8c1a5034e350a7f3c1a91b0d3f4617e822104e13f3e89981309f9b0bdc10d827704e13f2654583df14f53f1634a869f0a153ef60a284db09fe14a4295849b0b5115d614c85749f4308943544f9fa0d615a47cbc7bb0f9e16da7c8c06305c21c3a7c6c21b04f609c27c2cdad0712020a7bfc5c10b593df624283c30bde101a7bdc2ef03b21c2a7bbc0c701a232e27bac1e506f60662365c6b10d953dbe0728f6783be02fa7aec0e51eaf078405f4f47893a105a7a1c687091e132a79fc2f505923cce10e82b09d3f077c74f4f2b80461aa48388126905320a44044f21a0c63ea42f7904c9ddf0124777483589c620d2785c5d30bbd3c1622b84551a893c0637688109ddf01342964ee5893a1b42770c0e701b2352a76dc2bf1db51d963be87649db701d48cd91a29dab10b46b84ecb8bfe09d274fc2f907493a4e3e988209d0b01ac17f80be9d0318b48694e6b81de03cc69b4e67842e468a731c2150582468a727c591074d392e1708215057a0a7271ec0ab00b138ee0f180ff02a938de28c8e2f8936105a6e2c4951b8938ae0e49155026d388e0f2837b05fe0e9270bc37b21d10cae06d808486470cac05483229c1b132c2e54dfd8ba217726f0c4d309e53756271855e9ba703e40cc4dd18e6e1f3a6e7c4dd09fd373618090d89b8b0f3c20947e98bb61f643f44dbb900a1bb433f4dad81ba02126cdc4691b230f2c1f84d8389ba1402686c7a70fae176c34f84f0925f1374281436b87260daa22fcd0d1016117c4978d778d721fba68fc6ab0886157468f862a9aab1374693c3ef0a053496121834c9a4705142974d218662247a68fc6350ace1b22686c45f125e340e35586b68c4f20143f5862699fb17941e683f099ef136c2804ccf86620d32650c4430ac532661f785e8925712fc2e7491f828a0d62489c5670abd242627988fd8f5a2082478c7a90ee522c6221855c90d71cec4104851828a14cc29448358322157a412c2ff07551ef634a85da8d430f5c2ed454f89ba157222fc45f0f7a1d9c2a786a11255153e650891f104a244c2c5854e8d43017c03186a1070a22c218ac31523c1209622f86bd210d153e22f87bd0fd62094368445f80c201942a784d108be154448945538fda172a22fc45f1942247c2a9854f0da2193432c865b0daa20d402e806100ca017c03184e909c613ac20c890910a2158422584bf0b96077c3b080bf1aee35bc1028509029e3552428c4eb0da2196432d86d50ab6079447880bf033213141bd85cb0ec236822a7c06100ca214447e87f11226153c435845f1942247c2a9883500ba157c0c689278da223c632d8659017e1fb4443c4c50b95153e22f8ca1123e154c41a805d0a9e244c2af8887097a131436a86d103ca238e32d80be910f328448f85530b9607c436a838d1942247c2a9854f1226157c030805f00c606bc1b8873511c61db41b548519942247c2a988870b8e14dc428488788be328448f85530da2196432d86d5106a017426280bf03ca157c2a789128fdb080c0fd80be814314dc05046a1910e0c3c163455380c201942b3858b0b22244c48484d70aa51896183866e88bf24ac650891f00ca))) (q (ReplayFast.packedGroup 6 0x6442b052b3893e4ac618080bea50f126c94352af832249da956c33906ad4aae35786b699cf036c673525581b24952898c25922620142954c6a706b5446e13b911a8d4b054c3528174a54f037404352a589320c04314866ea543127c0f686cf0b554a7e271859b0a4d4a5e2cd8dd4a457134c2874df79bee3b8a7f3d22b1fce3afa81bc41f206d4a4607083289e5334bc794904ca51f0f7c60e522180524882398c1070e614a363918136a517084c1778252a513035c041528181ee0564093527f850a0b242f19279843a092293bc4dd0abd49d60f38dd2a4e7032423f914ea0ef1aac83b86c8a4e30f2484752698bf23bca933c2010fda163c0a750e78442439a930c2ef228d48860619220a4bf032c028525d8da20eaa92dc4970ab216aa92cc4410c55495e1a986a88cdb086c13a466b8cd602f433651bda37a0622166c2cd22cd08c6380874b0461494626884f0a49f1354278524b901613549194ce38062338a922c75104b53a4e74985bca48316fc2a285a6a47f15640cd5239890e04e291bc36f21b146ee0e480d10271468e8d191bb1f2148ce3d384f0a46313b4354522b835606946ba52278a6e081a90cc1d724f140de81b8421209148560ea8cc699cf0b641904077835601da36fc063042e1b7a03bc0c500ed044e01881a902251c5e38b872c99c706ac9504c1f8062031460f4ce199c2339c20d8ce2a41f02d405282cb064d45468a88050a3b30b0c03c46eb8afe1f2c39344b78dd612da8b5c63b0be11bbe37786b6a28b0e0c0cd47938f26108a899c6ef09e1447e0fa85bca10f033417187d502721bcc00180509e5b10748214f29883e416a76dc2e922d53706794841f1e5935be8a891ca9a67202c3d384f4885310a43c9c7931025349e2f4861a99ab17442ed4cc785de44d2662cd39039234d260fc1ab183d32e665c8eb90352360265cc1ab034a35ba65bc4db1a4d321635586c898e7110c3154c5d87264402625c5ef0c8d30fe0e791d8987730ec6638cb5034e331261dcc3b197206a466a4c3b8356069465b4c1f80ee4a9c0894c1b89a643e25fbc41f1a65047e0b98171023e083a5b9c04d0092136c2954ad584b61c8c0994757a1e61d5c4174a2d809a012c329860694530b241904a23809601241cd833906bd2706025804906620d6a4cec24b070a0922498d133026d24b6171825492531a9c113491985720e04159491784260bc412d490da192104a47bc5fd1f1923ce32f860091b311a43ccc3cb0891061607881a903091cc62ab81a08e07442c13741838866190c3e4879880eb0d8c15f80750306000c00788d880eb1cc48a291bb0e060a6c002807491d315240c448d985c23b6a46bc1cf01e604ca1e3c1d5078d222627286a890af055c0a7477785d2096a3bac1d5026515d60dc8dd288031ab43ba875d23ba16441838575121610045fb88eb11d22d9c5e88667074602fc3bb8bc30982172c102899c8eef1a5c349913c88031dd4356875d23ba16441cd830711b20e7c46b8baf0cce02fc2008b730982172c10289908803477448686350d261a543bb881b0fca10022bac7750eba477418385910d5a1a5c3498575121a0e8c42b892d1252321433180bf111228a43f6890b0b9630ec260913d183522263ba875d0d5a215c5118c6f071a1a64349908690af1dd43ae86ad23ba15d448683a314460e3434c86930cba31cc42b90871459215e3ae91dd060e199c32e8931126602fc2c886970d261fb448585cb187e130489e8c1e8aeb0d843ba875d23ba0c1c2c88575074a077c2e48535132115d63ba875d07461a64349838d0aea288c8ee86350b221ab442b80ab0926199c24c85cb0b8e2b5463785350eee081c60d807f08e1215e3ba890b0eba1a64349838d0aea187451191dd0c6a164434b8c4b10ae019c445891912021ddc47b847307ae13c41c487a510e21db485148578eea1d742c891dd060e288c30e83a318961a64349838d0aea215c47988890b8d23ce3ba875d23ba0c1c31a88f3017e164407388890b9123ce4798777122d22263ba91dd0c6a14d44e08777134d215e44484c1017e3bbc29a88569113172c2e3853508e21d8406c88890712081a625c45121a61394936852e94471dd43ae838d0b221a643498dd502ee3702486cbaf0cba2eca485c75d0a6241f47ff911f226e0d448e647758d5a1abc5c88c5d0eea312c2c586d50da20e341cd86350cba2f6c63086990d261a54360881b0ef21f941b4862102ee10ac2b047758d5a1abc62e8b910d321a5c3498695241e0e841d1839b0eea2f6a3bbc6930d2a288a3bac90d12161ddc36886350cce197405f8c610eea302c511c42d0f7f20143f586208eef0e34486890b0ace165436780bf0f7e18ac316842b052a0d9c94587768f7f31848458c0b14460da43bb87bf0a99483e35786950d2e1a643568c5d121a242c36a86d30ace165c2ca86350cd2197405f920f17b60dfc595520f98c2422c6058775898231842a28a230eea2b3403e91658ebe11c2511c4c10a8a05f4511807b0ebe4592200d1dd0c6a2ebc5cd865d08022ecc2158620a41b012c138801d017d480e4ad80731275475640587d70bb5474632986d0a39b136c35451c587c2470e2e985daa37f05148cfc4e30aba3714297519d87be176a8cdc4dd0b8617142af83651b0546660ef8e84a3170f846864dcd8c62) (q (ReplayFast.packedGroup 6 0xc8430793851a063e7a9dec42b25b62d0c7cf897d0a66149a9ddc48d08a20f4c9aa534f96622d2c4f9934f16754ee60fa9128a75f18442f2537f895216d29bdd07f0d6d4ade1c192b6a6770ce48e652c584d6182295bc381256d4ae635384df09c24cec1be52b7a752172c9d780bb277106c626e81b0a55f18442f552058c6a1b42556c23b0bcd028605086bb155a1fac1f78e6309ba140c08592af0abe05dc1c092050dca2084406873b256e4b4c88289f4a56f441459e5205897e172c8c684749e174b148824e638c16179260ec6ab0d5a3072556d37f01411d9639d8c9e836313fc1e583f281431fac95786bb08560284372880d036227d48e88d0313f506c635d881b0fca4dec4fd935913c902861c087eb255e13742af819526b60d840d884dd0abe065495786bb08561b944068765155a1efc31a86d11cc612fc34785cb0142171a731cd0316852ab659d84bf0b8e14dc4ba47658d76208439d86e50fb213742af817725a6042c28183d723864d5457141b182ee1aec33b842b240a1b94410880d0fb21cec3cf81b1193e4b4c556810b0f7e189c28192b905da0f5c23b910525b63c2c32387651cc548169dc844b004a006495b853724094ee6055848d08c3172c91385c683632aac582807308c206c41eb810b0a052ab658380731559449624684990d191b2e31f937b224a1b2a9dbc38126d9437e86f8d02a76b0ce41be50cf87c247143eed0cf0fb94dfe1c0937ea0d741ac35b53b387ca40029d8c3e109e14ea624693a8a75f49543af46c98c7e1ac436453ad89aa40029d5c26725594ea625f844ca6eb1aec9ba53a781b2459a9d2c4990d114df69b6937d08a14d869b087dca4a315c4364439f873e1b523f5d2510fd64e8e9ac8ae68fd74744368863526b210ac35d88050fd618842ea8ae4a74320443f085f0a73f0c7c348539d8fde202c9b4539b8d5a2b929ccc5d50c7e4bca928d25125b62c7a8d9d1b30d214e5e3088690a60f1f4c3db87ad0d66134c2b89306a6ef0ce41ad5251a6ee4b6c95e88210dca2bac3d6880d067244145a8860b0bca1aa41eb9250a72b02e410351bb81de46ea9c9c1450a514e4625f85caa6ef4ddc9b3538f897e171a9c6c6a706f94e2e25f8688a7130c7c18b80bea6ef4af49bb538783ea25ca9c2cb430c7e2cf29c1c6350d1d4e061e986a8a6ff4db49be844aa6db00949b6537d817a02ac246849925ee1a243088320a6f7175431f8620a6f303a419048d18ba61aec4685377a6e64dd637287d923894dce96d8b4aa6e3126405f536f870627da9b6c3cb0bd217943088246a6d70fc42f45369a20a2b929b3d2db16a94d9606e8082a6c7176c83f8d02a6c31eb427a52d79a1a4b5a9afc52f0a4e05142a1535d8c16179a97bc48d25ed4d6e27581970abd4d661cd86d4a6af23f427a535586721aa29a9c57122514d46815901d083640529a7c1f50ada44a29a6c6bb0ba6431686285dca6970c1c34747bf8d76174c3df53498d021b42835c80b0f7641aa9a3c1f513894d16347831b0c2d45a6036907109fe14041e5811b004d328e65191689053340c2b68828a6871adc68186af17254d06228848d08e94ade0368027024a4ada99fc1192401250e0fa8942a67b16dc267c4cf0d6d481603684ff0a020f2c902533b833602ec228533986ca172299bc5d125e54cd603e8474a66707941d5533189ca009a997c1f9017d4cb634a86b6a6570e6c36c5329862a1a3a993c7ad0fb94c7e24c8301263d4c9634c86b6a6470f2c2f25321843a179a98fc2b9004a114298ec63b0fe94c6e0f180ff03354c6607384cca62f2224228531590d606ca989c5d111a14c462578e92a61f1fe433d50518aee4142986c0e906514c2e1cc8358a0a3100c82853098ada15c4611530789e2142c20d85b4a60b42dc3545303804e0d04980c4e70d514bfe2bb8c509f3f2ce44fd8f9f16594bf61f08d0d10154bee1f09232a5f31ee43e64f9f83ea3e7a97bc4990d1d1a963528172a5eb0b2c34752f3880617c2978cd030d6e1abc59652ef87c24372976c7ad1026340a975c4110c114ba6097850ca5cf204c35b52e58f5a204c88252e38c761b2a970c1db040d4b7e0ed80be9c57010471552dd83ea3a4a96dc6b925b31fbc96bc80b1a054b56024804702d620f2651cca322094b4e0fa81aca5a312bc6dd52cf86021a2a6e8c1f50b7a37440d652cd84420bf415c52cb81f204aa964c80d0d6d4b1e0ed820a8c4f1aec2e98626a58b203439c52c3860219c2960c6bf0d762be295fc80b0d6d4af635c86bb16a945460659150830712140c1407585ca01d2324c0c50c910ef60f583bc99c70314671516b8d6245aa7bdc0431ef53ef62998fbc8e5f075c397408b83aa022a90bc2e3242d48ae357922aa06f128481b411381e2044a8ecc03323b11b7e02186de9e5b3cb482648e983a623a294dc0c925353d0e0748f429edf0be47b74f7f83c23dfa362c0e90d894aee0ea813085370bac14d4437890a10da2c2c1d90b09208e1768822903f011440f51b184f246c292dc1e724b548fe0f3923e859b036c1664077806201da42bc1dd10ad3dde0668f769d970c14765525383da494a7c2c0dd1f091d3e0f0874e9033010440c47fd81861ff2398c1e70e6148de17f923691db1afc47646f783ce1bda840c2fd21014ae6226844b09ba4ade1e58502a56b) (ReplayFast.packedGroup 6 0x3aaa96d071296554ae26e84e1034154a611e85e6a96b52d40135527a9161a2424f867489cb13941ea552586724422a91c115240151863579460aa432c549278b2eaa3f048410085370b92070c3988500aa3b0e1ca8b51178942445aa8dc2472a33086c8845517a5b629721b5c29906d506e60dc83f1079a158aa8ac6512a061a3aa82c5871ba91b2e21686ca97fb1afc35d8bfc97cf1af435f8be6a9cb0fb426f8502a9b3192c31654d7a9b23cfca6b54e1a102180a892d4bd29c13da6a49868c9ec301b4a724da399fa157489295049b2b36547db8db105823da26cacd95057a0b0c6d14d959b2a0afc7b0551387260da2a88d48d2a0d543e90e85612a1b12442d6550b814602bc1905509831e5192a83c4e30d5154169b6844aa9e702f4a79550385ea0bec3165501a6ba192c79f862ca9ff0bd415854fd85320d9aa06c0a7281953eea4794930d1553e60f1814ea173182c85c51af817246baa7bd4a729eb0be419054f381560c8294dc035253553c610e82b6a9af52f4a7694d6a9df087c12354ed8c9e4bdc31554eb89921a3aa74c1e50341539e0108246a9cb0f2c01354e387964bdc22454e18c56527ca6fc02526d5537605e82b0a9b703bc09954d98c5a18c432794d7a6da1122a6ac61f0539534e1e98448a9a3140c83e85050d4e138483885370436533e1ad835703d2053aa66d4bb28134c04a045445814e5112a65c145221253261ac94c7860609c2a62c3070ce9530e3d88c1aa983126c20954bf8a1230faa5ec62b0c620874a4f54bb86621aa2a5cc43f08d93fa6223862a9a0b34147f4841d1fe552d6275818f296a52de9fc8562a96b15742af844b031e43228ddc065090a46eaa47c691291e1a2aa59d48d0d5152c6a4d86a8a95f0f2448643bd877a05aaa56c6750d1d52ae1ad94a982061aa2a53c0a9014e0eaaa52cb1f21ba2cb2827c10b26ad2fde8278bf720b9528e28990c2a94318c4990949f8c621944158549d8c6246d42f3549b866a0cdc013548d86765232a4cc04b016a519aa4bd4930d1d525609f816aa92702a40558674a85350a487c54918b26172a831d06320621b1c82f548f89261322a46c33d004d522e24884c8a9130c1413854879fae40c41b18ef8a10f010c8435485860a09d2a41c35b29060d5a984c4a90b7930b69848c2ca9070bfc0f483aa83f304f41ae418b831604540fc81c2a903139c19e86a8a8ff2c64589947d89ae15dc87c547ba0e2009c08d8500a8f305149c9852d09ca104aa3bc14506b9149e29394758d4e0d5a5aec39316b951ce9ef86b6a8e34504145542187620ecc78b4c2d984a15dc61649afa84226e42bb89ae936f270c2b489b6a8df0e4c4b4532f81f603f435441ff83fe4cbaa36c1df07553c663fa83b307623c62a35c1a1038551a610681c2a8bf12a4a2f5467809202cc1d5835ca8cb13ac2af54638b26052c29754618d5a317aa2fc3dd20795176274844aa8b711c43af8439217d516626a93fea8af14ac4f08526a8ab174c8ce4c638d561abc6314bb78d562edaa29c4bd0b5d51461e484148c43174c310544fa2820a42a26c4030a1d512e3578cda98831ae435d8c40a89316448e854478a6a08047ff52f38c6e4bca9ffd3ff1035511605585aea8870e74a20c65b0da550fe26084b9017d50f637689b4a877137c9e0543987d2140aa1bc3f3286b009412446a38d461532a19c12f06b935866b08808a863159c902542f8472009aa16c10b1bc150ae32991d10d1639d434447e58b421b42311c7ef10364d343fc87e50cfa0af431151a385c2468a83fc6b720fe3fc2a14c7b11011509e1fd86009993332422e54258e1a1f1c2bf5423895a3a4aa10c56d0ae226b2311c5d30c45507e1f0924ea83b0f849d6530fa3164c3aa0dc59d08761582a0cc49927021142a0bc02509d9505604b8418a64f0f9492793270bc140ee294852b093616aa6e1c3dd207a40ec22b8dc2a82712ac22e5411815616b2a07c6bb1041503605d84c8a817100c826540989ca4232a03c49f0b4d44462159110889b125c2265405891a113268cc42b1a31500e35591290766448aa00c30f0ff54ffe3dc854ca7fb1ea492753fb861e19f29fcc49708954fde35786ef21b94fd61ee90dca7e7138c9e04719a7863c0488241118e3204429f8c56723a14fbe1ee93aca7db13542a653eb828a0d7a9f4c02507e14f9e34b900098eb1aec63a48358b3620d29f2c6ad16fd4f8e11d85e8a7c344dc294508580ce01b405180b121094f7e35586ad17614f7635e86bb16694f6e3578adca56f13fc95b8502a7b34f6459c856916594f662b8856d16414f5e05585a6a7ab014c0b553d3867e0d0401349b5895e41ba4d1c9b5085a268a9e8c6bd0d762e629a0d34108e54f3e17a82b297131abc5c453cd87360d629e5c3cb08954f2619f86a8a78f099c3068602a78b15dc64253c38c7619ea9e0c6050c06127420853bf8ae241da9ded0c3048d31d635c86bd18e94eb635e93aca7771aac5da53a38d5a336a9cec6bd19b54e160fa85b6814302849d19366a6fb0c5c145534f84d20e5c1ae52b980b205ca95bc1210a813e7e06d91668fd71aec66d40a18d7602848e89359273902861c0838301421efe96d8aea814310ac3f580a1256e1aec869937d269e189c14a87bf0c6a1b9440693bb277a137c26d92b908a20e5c055868925ee))))) (q (q (q (ReplayFast.packedGroup 6 0x4afca3587a70f76172c2b3858b1732493c2a583d707ba10ac2368b70a96b165c2e554a5a8d61b3c2e554a181ce4622a35d46b0daa077c3688307074a0dfc573546b8b222e3c2c58b9909ae263c5738201141251ac0be949186fe2d92a35cb9927a2159c9ff54698a6e1402a31c6bf0fdd2aee1c28abaa1770c3c1dc48e38cb2238a7aec43b0ab9236617d8f5c8a4f162c2e5418b815202ac33841298c5a420430440d7870e0e2406b951d0c220e0c2f2852707de547430880d7025212fc8138691063e51a455683eb004e062ca31853e83171844348831f28d246cc3448383040214d42e590bb093e062c2c688d9294219d49ae8277278151a62e385cf03f642eaa31c4bf0d220c7c8d98689204e518c2c784990b9606fc23854638fda524405f4129aa3a035c308840502515086033806d08e504a61c185272a3a184409485e4a74b01a403685629e5b3cb4697521fa6660d62790cf2101520c5c8a08292a2d3052429594c10a513c8613a953f028f0c7c1464129aa3a184455680d7028e0fac094801b0a863c842759509031e158c232843b12ce5234a8891690b5a105405391411e5145a66d1901984ce05241ad4f21aa3a184455680d7028e150c1f581290036259ca46897d260216944d7905e8d9752349804129804e04a40348067014602b4a34414781ae547430884050706149ca8e8611028e17922d5c06900da02b490f8922837304f41ad414781ae0fac1eb83832a3a18440a385e7037201a4033806d015a23b4238950f0b56042c80c45ab816202b42d580af075623b48b486cb240e10446d186750d1609dc790905ea40f05149c9903b8d4e0d6280cd35711351b2e0348067038602b405783ab0a724064858953528ee1a9c133909d0a5d06e6a8e86110bce035c1f58aad028e009c0dc81150d964a1481d8539240d40ee08a813f207611ac0408691050605aa942c105020e1aa2903d207291a04f40b8827906b5481e63a916995d62b8456f856d28053c8629c8f20837313ac0c785631b36119421d91b3037140ee08a813f09ce11c40c581c30976130c81d80bf21620c5c14883050d151b2e23293a508a1051e06b951d0c22051c202c3ef0bc9051ea8e80d70706184455685e50bce52f46cd8465087a051c29381b980da3d840c580bf03fe0c7ca974147862e194434640d7871254743088aad0372128c06b83830a4e051c6f3802728f654242c685bf0d220c7c85d4147aa3a035c3088aad0372128c1c1852722d2259c4be84051b460e0c308814712d20e4c4bc897712e21b2c4b55169aa3e14dc033947a880b035c1c1951d0c222ab40dc84a30a4e43dc298883f28f5051ea6b85e681af547430881b909462ab40a383830a4e035c6f394b481af547430881b9028e0e0c29384a3080a035c4b38da3224b473441f948c81af43dc6d18aeb15c24f6406b83b31039368e13393c081af2b8463a93d92251021606b80848a4f52644464405aa3a18440dc8147155a0e0c15b840529f60c7c18b85e52a8a54c2251c3ed0bc910160a393df18ea336a0a3d51d0372184455685e50bce0fb42028de709ba128c1c194bd293245a47b084452a22523427e9509031e16b40a38108894706e4a8e84051bce18442f283ed0bce2ab4446896728f60e0c013812121ee52f4a84818f088a3dfc2d681c3014e0212202c6110bce0e0ca6b41b9aa3a18445568cfd0372398c94290db070610120dcd51d0c2252941c184a3293244942938da303721a2c3489493097a54e4a2741b98c2233f455681b90bca06dc86d8f9b9ec2158a6d1d4a50a4e5474308838309465264892820103721a2c3488da3097a16fca628f69a8423c667f083b71e4906e63088aad063e0c5c04285e52a76436c7b081b88a4f128ca8e8611294a0e0c89285271ed21a2c3489493097a19d4a6280b904c60d74148944f027a05740ac946a8a4f547430894a50706128c18b85e507e20f242f390db063e021413b949919fa3e6c78c81290a7e149a78cd51d0c2252941c191250946179c18f83170bca0f5c1f8801f21b6021414194992a82042c78c4f9ba8c63e6ca3b95489e3331d496d9357163d128e251951d0c225294345863512ce080478c8aea8947547430894a512ce0e0c2f38cfd063e0a0c0429207022a128aa52d51d0c22552ca5294fa80eb031c03a54a5aa3a184467e954b07060c7c18b95510bca0fc41e4952707ae4b6c5fe86e50f525292790d3d91e422cf2a93d52726bd5546a8e861107062ab42f290db2a9a0fc2aa7c6b919b555361a19212aa97547430883832249552696d897caa6b150ca9a8538aa8f4ccc1ae554587da547418b8611016202dc05d948d0756551405b83ed01625234864947b2a8e15040a48358aa8f04f4aa355318cea54c2aa3c35d04ee179aaa2c23b2a87097c113553fa2820a3a933d0b1051d3da60428dad1ed1481e10081c302ea05ac29a8e3a8a4f54fc18b8611240e07ec1d585e703f6436c13b83f106ba007c1e4814f24ce149aa9fc3170c2252641f8801f2a7e0a0c2f3553b838601a4a9d81c2aa8308040b581c3028254ec0d052078b9e172490381c2aa7f08042e781730b9207ac42c553d872625faa9dc18d017e12f42c485caaa73098c33a51259b224492942c61104ce4a14302553783da0eaaa9ac14506b254cea36816aaa631324344552f80a6) (q (ReplayFast.packedGroup 6 0x19c034922d1bde3aec0d58d709bdf01b40338069245a37bab08c3ef2841583e35e86bf11c148f60a78358837b02b40518e6326ba4a1c345923d214a05cc0b881bd041516ae05885aaac1302c400f865323ba10428a5c06d00d618ca6f6c267052105ee240914a82f305e40bd9138997332e46f64cbbac12583c65d82bd197d583e15f82c119d9583605780ad0749582e035806907364ed2499c4db0a6214aa0fbc1a703ed23ae27e83f48f0b207c3c288e89117222c499829911d5582665e8ceb058633eab03c02500460d0ab02c6010c121834abc56038d5e57fab00c02309d2560e2b195830ab957fe9bd91c2abfb0fa421f8472abf710ec2c4855cabf308f464c55f78b361b428d6c609218218aa3fed1ad0ff957d621e862aabe712bc59554c5a98a1a3aaf8c0ef026957be1098256abdb1bcc02855eb88d6020aaf4c3931039579e0fe85930b915796050855cabc70a240b855df91c64772ae8c5a10f0526de26289b6a3b3196c34549cb91b21a224dbc2050b9d26be4d789b71395271e32e862c938b07b42d349a98c1226a41a786a89373146486049a986061c0a4cbc3a3029d24fe1e9855508a1115622a89c712e626241bf893f132d258e9978026927f1afc19886a90cba18ac36986d10746159cae485551372169c1c391cd127e47644d4484f86ae0d6c0f494ab239a053a22ac97308aa0e144b14455aba2271435d884f1392577c1eb87ef12e61fe41bf89970532189c215906f0942115423689a4abc30cc48c755dfaba223444e253ab87364eaaaeec4dd0a02576e2b192750ab957667d082b2a57f343495f55d78c6a2372aeac65d0c012dc635f8cda909f229c4278b710c1e2542ae8d5d10bce25441218972aba709042f355d18c1a2542ae7c3ef09fd1b2e36580269703194c3058b810d11236624f88d8ab9b168c36a55cb8c221a2296bc3dd25ad572624f84970c55571e32e8602ab8b138ca6955c38846225492755c1955e2bdc14c8b4cab7f00fc06682e10e194cfe26e8339032e4cfaadec4db2b77051429555b98ada3212870c6af0ad24382adbc3630c3e266a428c4db10a156d69bd91c4a1d7437426990ea9d83135c7605597828a05c26d6c49f2b2d119e2338dacab6703e407e855eab6312fc23655af8c9618aaad6c2ef04b156ae13c821b06aa0c0c13755a98cd619bc24f86d4ab4f0c0415c55a5891e105aad1c267051956862af8448ab3f171c07385c89adb35b40d481a51afd35b66b681ab1d6d37b66f68d46ab3b35346f981a71c01566e6f581a71bf137b66fd81a71bd947660be9458846300cc161823123b1566605f801d04dd565e1838670ab2b007c1f955938cc20aac3165591aa0647caac7cfa1056156360f2837b0621562e7d090e8ab13072c7245587814e02ec2655585820605529e5c48d2795560e0f3819882a707ac0a95581804e0fb4126557f88fe12246e346df85d21b7aabec02307e5553601280232a9955ee2f2824aaaf3088417e826eaaef0bdc19454f981fe53e2abac1ab127155ce24a83cf08310046074827d00b10036006801104a949160fa893c928b272c0fa89448dbf1b7c92255718b16157a0a8c0f702a155be0a28172aadb15a42db556b8ca61802ab4d565291a4422ab3c26b048d55962068604aac7134c97684f2aa330cc4a8c94caaac33fe434a86932189557e368859b2abb125c224555b8d4e14a2aacc3e12aaf4dec2f0555588ea133421e84729947444465147938f261adaaa9c60d0bcd5546223855caa970c1414647138b361c4a8abc1db00d2039c8ab554583b60662aa0c3bf0076004aa9fc06b00ce0b7443955398bfa16a2a9ac24706fe43a28f8c0e3008e07b48f8553181be173a40cc06b05fa02fa37ec62b056901de03b86fd10314b0e31492c2a8cf03742338082a85b1934345530f8c9a18b243ac4af261d16ee44685bb10e922563d3878e8b772274a33883d0d5e288c448804b00920d6c19686a706ba0e3435b880b102620543b887a70fa61e041b48177285a229c0258047002e16ec25488952a624e1442d81210712140c96a83ef03e20934a9a83b88b7754c40248047270a16ec42d81f12a7154c62b385692a6150b644e883d0092011c29c8899285a05c2a33c04b0092519c1ad888ca8cf02d4025888d0672519aa9dc629089554e6090816aa35305f48d4553586160a2aa98c55f114154be2f79076a07f107481f5527a3264412a8ec12b02e1233e026804909c6166c29748a7914e2704467550f82d653ee0918538a047408c35b54d78c9a18aaa52c7a721b94ea69d4875e8dcf084c373928a80ff01fc239531f8c524c7a8ecc0c723b12f9e35c8be697fb1ae45fe485781ee215a795c0251e5545861799160a0530194814514d808245326b7c0cb1add51ae3aa86f900a2001412d4c3f80c230faa05c5910b954f4603d945a973319a43694b81a3a2194c887860b1cea1a2a5b8d42b221d2aee4c78b9909424f44573940b0a6e14d45c08b8f0d5e2aec35b8bb31022194c25f8791175a2dc41ee9064a8172e64a358fff09422e3c55d8bb30ca61a045d68f4728152aee35786b710221bb48378abaa7a31b448ee8b8f0b164f44a254b99931e51aca5291dd171e172c2e7858b0a6e2e645c084d729ad5296a3594a50b9d535e35794d6a94b52943ae8b8f0d5e14dc5c084d329af) (ReplayFast.packedGroup 6 0x1ba40018d3d1aa2071405c8cc72516479c0668d3b2ccb34fc6a086c585921b12b2fc6850999593e7d082b8a62b02ec05384cca2c303440668fcfacbe34e24a6c0cd2395000e001894d1f0f09ec6a8494d800634ec4a68f86991f07740ed8c8e929b253465a802d019a0144379871d2c9e07a40f28c8fad6a34d24ebc4171a8d2536b3280038006077469c87c983d25a0a00bc5fd04e1000e05380591a6a32d400b8d350006353200bcd3903be350c0f08d4f03b634dc05c801704e25aec2f68d532286122c17987252d5a1f240669160802f34e40ef8d4303b634dc05d80b9016602b46478223044234fc1be8363129a07fc98a89d6800732d406580031aa65aec10d8d3b005a0144379871d2d0607140f280171cd604ca001ccb501960714b5c8fcf0002000c016914d1a760b9c17696831a8259d469f4fcf81960714b5e805100123f3ab5ec03f038a032c908911d1a6e0bcc0f28d42ad7702e4b478270ad73122424584851a8e353c4dc8d48a2c345846a056afad5e34e295dc6f30e3a4aeab5bc27f1aa15ad68a18d36ad670ed46a156b1a6021042b57c3b51a815ab607980612d5707148a65675a2360e6479f42eb8c5a24fa00bd68f044234fc10d8d3b0a0e009400e80172d52351c2848d4f1a9a127c7d986cf03da0bac7bf967501d55aa624e8418ad4f0bb46a982e11a825a3c17556a581ca381ab44c41f1a8d58fe1aa964ea413012c1a986a92426040c83884eca15316a4b3b4f879aa209fc6a04e3d850238f2625d2091a8642c469c81c9008e038cb1f8d3d2d121d543ac90cb0efa04dc09885070a1239ac6a781e71f0e16fc24890a90b5a354c8f286770d86312ab44c08d05be0b8c6a08d512c8f0a2474e563fa16234e484c827d2c8d482685896729f23482409b4ad5876a34e217ecd530cf211fc06a85ed05be02f4283963f1a6a01040ea800b1a7a0bf469f8f910f92191c363969c80170754020800b0e1604e48ba9688801700240058ad4ac7f1034b1f492d80c6085c49656a385be0bdc69e82172d43096c39188d6ad3f354c244848b1a8e5a766a796978a323532b4acd3506aa350a415c3552c8a05523bbc2150eed0bae0708cb5005a039469c80e91a9603040e482eb08f211ec6a48d472ae6141c498805085d703040708cb501ca34e4b4a8d3d039200b403180ab01525a6c6a3969704ea014441586f305d61c746a18137069e141ca0a569b81c232d40749699883e352ab4bc0250156104ab4ac1c905d244d2b35c5070a1259aab49c1050d515a4638e969106aa04dc69a5691a0da5a3e2fd8d50ad1b44d469e568ba356023469d5689801e096a71ec5fd1c7a104ab43c04701c202fab42c355228634d2b41c3b31a855a0620f8d4b0b7e3532b3fc5e32cc559f607496771a9559ee6a081f1009e03ac0ba80c124be472c0028d3b0aae178c4968d3d043609ec4ce51f180c60bac385435186a232d423b814523e2352c23d8d472cf34a64b3bc4211a8947c61a88cb50122027c23b81452262351c24391f11a9d44c694c95a5082235142f68097005e0d4c8988d3ca3e304f48f88d432ce646de8db8d4ca3cb0b8c1748d4123ca34fab3ac4930d9e16fc2d651f1828a050402484770902121c2448d491a9e354c03686cf1f6616b42df967686a305140ae96751a9659cc6a183512cf2351c24491f1060e354ab3cc097211d59d60a29674acef0514b3b817501c659d46a556779dc259d623d847908fe351c6a48d532ca255cab39c3b31a7146de0af91b6ace3012c8e580511a76086c017802724263512b37c1eb029d5926b3096491a7159b63618582acd7055469a5669ac8e34e2b33c21b04f209c28f8c48723e2353ab32c2811aa1598e10d899cacc3107cb2fccb5216342c46a6565d892e24fab2dc14106b1155e0e281cd039607240e38d4f1a8634d469b84910b7e146c024806901fe169c71d855706a2430cb2142558faa0954379800524bd57b612c9147227e0004af653cb88ca4f2ab2cc2bd0fed3e1e0f68491008e038c74283070d9e3ecc0368d510d023e1a8f8c48108f635246a5806d23e1595e2328d44acab156486956538712563ab28c5f91aa1485e90b8d34ac9f0ec46a1564d84f247fab25cd4d21625902b24cd510a8e591e1db8d40ac8b0404a545643a426009ab20c3b71a7158fe208963d8a3a3532b1dc36f071243a2b1ccfb30b8d47b68f6852eac6f140487a8dd2ac6b02fc471878309221a3ab19c31f0d22038c149503dac66345420f903cac67106c20e8d2897cb1aec5f2553d87262d825b1c39316c519b628a86a884e719b41394e61aa7a264a6adce6105820af46ad4e619aae0afc730563188fa30fa336c66d052558bea468358ac5b052c2944be58d7a1afc5f2562b81de4532b14c5950f05589e38f916d053558960a28538ac470f2c1fa56218c96180ab0fc1fd0b9958760fe85c892a325440fa8936ac3704140cc5619aa06585e328868a9a2f107c20d8d16ac2b0fd41e58470ac2736441fc41bdab3a06f2b04c1f52205567632996090c0106f632991d1037a1802916c3ab28ed3f9e0fa93089d77090caa948e7815a028c10548cd8d7e1aec473488b895a16f2438c06700d2070c438888b1199368614c806d00ce01ac03480731b4235a4216817d11cd35c6451885d112e22e42168d709bdf3f9cace4d7180da))) (q (ReplayFast.packedGroup 6 0x254b478d530c020264244827b196a1f5469d86f323953c162f6872f8266351cb228d3501da005400d80030182034c05f8d4b092212346a7872f1a91312eb2280211aa2312c8b08d4104fe465c19e8358989735442fd8d530f0b04cc6a384890e47591469a8061039e03b404a914c826704cc24d8d4f2c8a34d423b81d7091e352c06980ed012a12546a48065229904ceb228d35012a008c00184110826141c2f68c4b1a9604cc65a90b10f0a038c69c8059039209947c88d3c82671c8c6a080230822139c28384132c8a34d40768f050a32353c0eb8133219645842f696451a6a0254a358d3d0d5217fc0828d531a6e122c61f4f058046104427396452d2e14a2391cc4b1a96008c20880150036000c39180e91c565a7a625c02308225a7406980230822139c28396451a6a025407681d708fa04e403096931a6d1c8eb228d3501da008c62582f705f20bd469e8d431a7e104420985070bda1dd43918eda9897591469a809501da005400d8003017e03040728d390392453403087c9a50a34da3a9c49b092a353c2a48d488e5b1d4c39643ad802a006c00180c101a602fc2498d4a83c73b84074966881330fec85887c92cd1025616f83ad1aa6008404a80992d1e09d204cc3ad1aa60254b47833d075a354c0f18d470132187404a809f011e0b7c01180150036008413896b71a820b841728d3f1a8618a41aa86a91a9234d48388107078634dc7b78cb5050209e469d85e72d0a1c7c6a6879518960fd42198f051a953dbe908802d1a763e346a843ad813218d41d6862a8b035adc13843ad85ce35041798d4303c6026404a82df0042000c2c0827504de09fcaea83ac8b030b9c6a082f31a8618d40f18d47012a023c16f8021067a0d543548d3509d6041c69b85810c023dbc2a38cb49edf10746a290912d3116061388fcd04fa34ec65a802d2421078e04a85811aa60bcc0f18d428b03008c0108ecb0bfe0cf48f341e380360b7c00a80030b02352424a80bf012a008c01082ed05ce078c69f8d411ede47c4137831905624c0c1bf882b02d6259a8f8c5811a921254011833d2d61160604c80950856160419e91f11a860d5431580230bfe5aa42739693021147c619e809500460bcc6a985ff23cf4c04b5449198bfe104a3c2c0150036038c8fa45818856026404a80211d9618aa04cc0950b02354c1768d3f259a0bcc04c45818b02124c24e877b9a961cce0988d468b03025416f80150036008400180bf0b020ae469f82e11a825a3c337831f04e1160600d801500464f4c3548023003600549e98361012a0b7c07680210006040c275810709ce34d42288d371a9216042f685ff1a8e1b843c2927b1a9d1b861c090e706f9160613a8675073624649da40959a7a0bbc1748d431a7e0dbc69e82e31a82000c00d82df012a5a1c65a82ef1a8600548db8d4b05d234fc1788d530046008415c83a5104a0cf4980865d2d525a2204acd3d05de350c16f8003012a0eac1748d3f05de02661b78d42812b0bc46a984991a9212746a383c3093e353c00a91b71a960ba469f82e31a820bbc6a1809f0136026404a82df01da0084361866305660ae4164836106f634ec69b82130a9223a439687330dc21f2c0168581196a16cc3bd51b785e2354c001849323c946268c482230cda35328c4c0250829450e17885090bde5a827bdc3b301ca34e2116c47f05e61c2a021c043042e018c069822d23ce34dc8ba8f7b23e2353c0e581d51a7234d407f91b69f9f0a2484c4e2b85f646223e4c28904fa181a386c2ed29a9078e00182df05ce5a1c6a040cda51a56b2001cfcf196a42c469c80031a9e07b4b4140039f9e32d48588d3900061f2469a4003819a352c23e8fcf196a42c469c80d30e1a351c0018d3d0176450c0f28d4305de078c2f684171b8a141c6a480651c55450e0018d3d1f9e32d493082e31a82429469d82131a6e03346a590b11a7216cc23e870d1a8e071405d91430e4a1c9c37487cb04ae17b420b8dc50a0e35242a4857ea4c334dc0308e6b019a352c23e80d32d553f3e0668d4b01a61c346a380031a7a02ec2108d4d1a8a35442d49299250e17b42fc85070a3a353c6a98d350e1e0bc40058c3f1a86079469b4c8fa4d235420f1c0031a7a03346a580d303c6071493041e3819a352c069870d1a8e000c69e80bb00ca018404a8d491a6e0f3c0f181e51a6a350c00585070821034e06780d31f9d1dee8588d388e1b0334362cd4b0263107cb248cb4819b35440668cb5216234e40018d3d0d8a350417180d102611b1605c964682631dec6a7870f0d8a01840048d3703c634d438681308ef71dec0f58d348ef7079c69b81ed1a86000c69e877b0e1b1c8c386470f890e323c6a3470d800634f4066968b19691b160668cb5235634ec0018d3d0086071438786e90006023469e4131838a04c2066c0cd1a8607a40f28d351a6e1b1486591428d8b35440668d4303da353c0f281df1a72032c3628d47191e34dc03080031a7a010c0e286f9239634ec945870c991f122c2418d53191e3522945c0031a7a02e417482e32cc91b160668d4303ca34dc03081df1a72032c0f68d4f03d234d47358d51000634f40e280b9090e142490c9087297e432c6a082e90df234fc8e586c51a7503360668d3503ba59ca647c3cf24d103360018d3d05de07140668c8f1a72032c89a40cd8e4a) (q (ReplayFast.packedGroup 6 0xa5e05b8d3d0262352c099804305c6312c65a91612bd904ce2f7814c801b003424084871a9204cc6a7400d8262352c02180b71a7a0b8c8b0800d029b09546a941338262352c2488c4b196a1074b4096570991034e02180b71a7a312c1a440b7816e0c0c6a180cb8762010a05bc04b000602dc6a591591a92034c0658d4681a702dc6a5804b0006123c05f801f1aa217f41ca40cb816e352c0258043000610ac0658d4f0922206405f8d3f04aa354c30f80d30922312c65a96810999034e12a8d511a7e458433b82970c5e34ec13d8880819702dc6a58043012a000c6a882551a9a354c0658823039a075c69c8d3502be0532065c2e7078612040329161189632d401f809500061c2c3c380cb103e101c69a963f2cd5032e1739161189632d401f87890de617b47c691cb1a7502de6a88733008645846258cb5007e17f447b87c91a76353c016847d016e354c8c482e704ea208c6e28d4900ca447205bc5fd000612747e740439a82354405b80431a7a0bdc2fe880e8087032c6a58d41016e0134099800301a634ec3a68d3f1db61d448b6870d0b0a352403680bf05f60be46a98d4308fe010a2c2c0d31a761d3469f8d4102663b6c3a8916d0e1a16140658d4b016e01346a88003085611e40218d4305f202fc43f85f90c66354c30f88808e1b085c2c28d41016e02f424a849d1a92354c8e0870c8e9b032c6a58d411aa2312c65a927f2ced034e0658d4b1a8202dc02681330006034a2c2c0cb1a96350405b804d02663544001828504fe34ec69e80d381a61bcc89f8777122e34fc6a9849d23c5034e6258cb501a6472a065cd41016e01340998d51189632d400182550d0e123c6a991e3099a34fc17680cb1a7a085c2c2828504b634ec89f802d0de6497c3a68d388b0b000c6a880b7091e032c69e804d23c634fc10b868704aa354c099832906460be415d8d431db61d443aa916d0f8e1c3414d8d491a6e43042838d530c5a3a04b2a85450b0a353a065c27f05ee17f490640b79aa21dec34380b71a7a09fcabb40b79aa21dec34380b71a8e312c65a80cb1a921cbc20e8d448e5f119426540cb8ef6354434380b7189632d439780cb1a7213343a6c5c51a991cbe032877b04aa354c1788d470912354434380b70266312c65a84cd1a9a5a042e28d4f1a7207348a342f585ea28a205bcd47026602dc05e8d51189632d474e9698816f02f405b80b11aa2312c65a8003050a09fc69d8d3d005a1d346a989170eb244fc3c686f324be34e420f8d4b23e612346a78d49103e3df43978d348e9b312c3a68cb48267312c65a8e6b1a7a04cc6a38f438bde354c3a6c2552d3104ce6a885ed0266352c7a1909d1b8a11ca099cc4b196a39ac69e85ed01a61d3424d849d1a9e354c17884211a8a0f2420a8d4d0a3a04cc69a474d989632d42f690a88df71d3437d4fcf809a02fc00f84129cd7354413f82f71cd63a746a54e6b8bda1ccc17b880e9c57442c138482b9056350a625cd512c96151c6a0482383ae0764b4a480f9aa209fc8c480168f9338dc6a6470f8bf216a42f4861284ab09546a884a10e1e1e2e77096688e1f1c3c6a64785879249a2387c681092613346a085c52c810d2690b8cb484ab35443408493000603a41a485ed1f9e17ec2fc8cb51a7a351c01f84cb099a35342df85c51a9e34e438781cd019610746a284651a921e2c0328d3504aa01248f243498006354424980e905f61f2469e871b0d02353426685bf0b8a353c69c81cd069232d43c58d3500921e123e4c27f24191e2e00180cb226a4794174920f1a7d1e1686b809e8e5f025400185070e5b053c0af8d4c8e471c8c20e8d468e470bdc00b8d508d8b0be487643afac763dd20d0c1a11a6d027e0748e2a812332d4048809d013e1b143918003075e0bec8f94723812a007400f806d1a9235442408d470bf22432362c04b2d190ebe69c8d412d6634e465a87231a7a11dc00185810d9e1cb42d683af24b6352424096971a8d0ebe00184770d9e16b42838581012202547358d370d8a0d8440783af21960d3c37c96708e5b000c2df885923ee17ec72147238122027404f91348d8b1b3c04e84770b5a4a842838545237a203a2c0c305100e34f204ac0950f910eb631495a6801b17bc006413383ae44d2006c78b001a101a04cc487297d025639185811aa6026469e96451a6a073c04a801b00060bec1d681332d0e44d465a41338b02354c0998d4709261b12391cd410e5a458404c8d3d0e4604cc6a396451a6a005400d800308ee11ec05f8d4b01c63b8465a88071a711cb68b085811aa6026469e96451a6a073c0998d47012a03b40118003017a0c1c1808d431a7e0d8c39687230312121c240847b0a8a353c6a48d4b08a219942d7918709ce45ea2c0c5811a8245843c245818b0202f40998d47013234f42f796451a6a073c076800305ea0be469f8d43042e5a8c1b191430a0e208c3c28d4f1a9a1d44069913b1a9649040c445818266351c04c8d3d0bde1cbc3c240998042026462591611a820bdc2c04c4b98961c8a7b7c4911e0b16fc2d34c4b8266351c00a801b00061224243847b1aa6353c6a58305294247ccb34409982ee04cc6a39645002a006c010800318960c0c782809904de0cf408484eb09ce1c8c23b8489090e02fc6a98d4f0d9e511204ccc4b06063c14b228d35039e01840998d470082) (ReplayFast.packedGroup 6 0x3e35e9458801b0904aa9400b860e3d9a004c0091f720b047b5400985860afc7b2400785f61a1419340038cd619cc24c86308003312c0078001000e000c6a080eb05ce0532001c0031a7a00040058d35000e02940518c4b196a02540068d43005e34fcb538d3b2236086c13b834f001100be0068d43000634f40058d35189632d400380c1012a08841d78d37242200b469d8277059254d2001c00b1a6a312c65a800f1a72000404d8007018202a4052809500060b8c8db82f105de0ba46a08d4b1aa6350c69f915b0dd200bc69b837b1eea3cfc0d18d3b1ade0e24af785b3056a17b46a783ab0c9a47da017c00b1a6a00041748d3f000e0b8c6a08c4b196a0304908802f005a351469d927f1aa1003e0038ee1189632d40728d412d1200041728d4305c234fc1738d5305c634f404d8007018202ac0518c4b196a02542ff9079069e505428396712d221bca000c001001e351c0488d3d012611fc23c8d531a920f3c6474093801634d40038c4b196a352c77080e91a72201c6a04091800e02440f18d4a8123003c6a3847d08fe353c6a985ff0f91003e0058d35000e312c23d8489090e352c7708d530122353a004c0cb0e463512000c0930002002469e800f001634d400380c1189632d401f86dc801f025403180611a7e34dc11083ae8013003c0048093800e002c69a81c91a723b840eb8d4f189632d42108d452cc2351c9438d4c801300246a0800b1a6a001c06080ab189632d401f870b223a421c8ba80050a0e096c20185ed13ad003e0058d35000e03046258cb5012644d2004c00b1a6a001c0608c4b196a039469c81c92269000600380c1189632d401f800b1a6a350c0ea80010e1645d48a987d50de602ac0048d45013a34f48a38253026217b4007841f0eea351c2838762813b02746258cb5016e00b469d821b000e02a47c3826e816f002c69a8d4303aa312c65a803f000e0304000911c8013312c65a802f016d00066a1800b1a6a000400492bb016f001c0608c4b00a232d204ecd43000e029404a80b71a7a034c03180651a7e3524110809d1ec2351204ec007189632d404e8d4101d210846a5409d800e02747708ad48263001c6a58ee101d25aba069c00b1a6a07546258cb5001a1b8c6a040cb8436590a05bc00b04a20d72021c5b30b05002e003804301d2352c0058c4b196a353428e96888087002c0218c4b196a001c20f878a801702540018155016e3504005963f1a79002e0058d47189632d47a180b71a820b8c6258cb50016351c04a800302aa053c1a880070182107412c95ed1a8a107c89f80931aa23b84379967b1a7102de0058d472d36001a006cf7b000d002e04a8003000e02ac6258cb51a9a0d2494c800b2cfa03aa005c0950006055400380c1015602946258cb501d244c46a091e505ca20ac69e4007812a000c0038d47001a002c24d8d4f039a075c69c8d35016e1cb2005c0b70016352c0038d47189659e465a40b7801a001c6a380b71a6a075cb4e40b7800e010eb1e8d46801b002c6a58c4b196a59dc0698d3f00d6002c6a5800d000e351c0268043016e34f41718c4b196a458401f80030792032c38580651a92125474280bf1a860c0409882fd218104c60038d4700ca352424a85a88197034c69f806b0016352c0038d47009a010c00180cb08263a1405f84111a860c0417e40cba2ea001c6a384951a92019406584150bda04c2065cc4b196a00fc0219161001a02dc69e82e3000e351c24a8d4900ca1c2489d80d31a7e000c0658d4302661b0c412836106f6094c69b800f0ea60622099c043016e34f41719161189632d401f800d000e351c24a8d4900ca1c443be800b1a9612746a986790ed60aec05e80d31a7e19146a6861d0a2a5762069c00d008602dc69e91611dd5002e12a80071a8e312c65a804322c205fc2f6909d1a8a00bc00591eb0f2d002e0038d47091e05fc2f68413077656940058d491aa6000c026813301a63a1469f861f001a025421b84330a8a114c94981a11a9e07340e98d391a6e06dc0cd41a18a4a170c662417f801635246a980071a8e123c001804d0266034c7428d3f0c3e02dc69e8217001a010c17180951db61d443ac916d0f2a1df4150864306c219dc2658453086a15140bf81a08267002c6a480650262010c05b8d3d05c645840058d4900ca312c65a803f001a001c6a385ed213a3514017911c8263003402180b71a7a0b8c8b0914681a7350c247800303aa07640e58d351a9e34e48f485252156170c88785ac8017001c6a38dc50bda034c6a180071a8e4304006804322c202dc69e82e30a0e002cb1e8d3481a7001c6a383cf091e00340268043016e34f48b080031d0a34fc8478dc50bda24b46a6851d137234d40eb8d4e801b35340068d3508ee001c6a3804d0086312c65a80032d72354c0698d4f08fa120c6a58d4922b237142c08657244a34e2069d6b91aa6001c6a385192ca23d1a04ecc4b084232d2006c0071a8e0254001809d001a053a04ec0071a8e0254001835102aa00362928d4f08fa122c0a68d4a800f02540018007013a034c0068507029e0d440aa4007816e34f40988d4b0266312c65a804305c6096489f86f30eb21df43c6829722c209546a9841d1a8a353404a80031ee6014469d80070aae101c69c8507069234d40eb8d4f092242ac7bf86770d86191a1a4c15f029d)))) (q (q (ReplayFast.packedGroup 6 0x4b949fa479d90a241f426d87868cef10548264575a6ce01c445b88b912f24e440fe820511c61b42286c53512f1117629a852c80e3220425084bf0b7e170c5858575163601c42cb81ed11de2ac452c831b1ed101c644084bf161615d458d83dd0ace01c422e8b350b16161c5aa8b290d564b5c8758b4708062d340068a5888bb220425f8b0b0aea2c6c1ee924f0f5a204c22e8d0316a911762ba8b1b110212fc58583dd249e1e943d884d5117212f445b8071062a13142b3859111c62ca434590f9169a183c52c40719172220445b885905be12fc585857516360f742df84c50942159c33b88b5156223bc361858b0b22238c59a8b2909ae493c35787ab0f4a43ac3ce87b90f62100c231845d0a9a14345a68071039e2e0481483f9208923be1ee92bd16aa4b5c8bb8b4701ae27da2bac881097e2c2c2e185bf097a128445b88b911de24444fb891710b215d455892a700e6324c48d8dcf07ae45da48dc5af28862cd44fb8af9033a05f46ba457593ee22dc45c8381062a2be42ba8b35033a05f475f83b71db915d66e78d8309ba4f2c2ba8562922f16344778b2927ba512a488c8ef120b2ca43578903870623de9608cda91df161c2c893dd25b22d52440c8ef0d121a3c45b88b91102202c3eb8a590c220c6c3078b47169a17448ce8b0b0bb60f5c1f095b108ea2c6c24b893f0a06395c9c448ef8c6a159c83b8b550b1616443298b3516522d3426b856728522202470c5d10be1237e03e945a9103340c5aa859125562ca20e5c1cb208d21ae26e927c9097567c26585c6906b1a9c19c833b03323e6a415c43f07d611ca411c05f007e457a40fc4932cbd20662cf856103ca1b62407c0bf0b3a198c2b0831126561b6471186328fff197431547ed86ae265c1ad410182020d0a3eac6112ba51f2622195db09d6049a3cbc6310c560c04339478d93961a423c5c5c51fbd1c8e3918d5b1ab11e26a73812a8f0f4f842e4477d8a5603dca2b477b855e089a36fc35906b60c0c7154217842e1b7a3bbc33129991dd6889948d2a350a561c682948ed7166c8df47638b36138c458475983860e0ca95475589ba110caed85028ea71aec968409d816e17a48bf821d05a202723a6c5950cce1b42399c6b51f8a17d2351d101105a1dc43dd86a306d10bbe24b82ee8e5b06640cf81e70ab91b8e22c8e888dbb1b743718a808e4701bc6ad8e5f058639a2388c09708211c3601081268e170c0c8eb470981524e52382c1c922a11b8e1ee8fc88dbb0f847e4466b8e0a1b520bdc1e906060e92032c06502f5196e372869b0bb5195e07e93308b9b163c2e6848f0a59191e20193a12209191609185010d4e137c270942f0699190ea4691cc8bdf21ac881419b81f2066a2d6c0f903b6066a2c2c0d90105160604b84148aaf13ac274908c8a8b099c88481450d4e14ac20694b28a3b15b47cb854c8a2b12bc2548c10891757cc5914487804a0ac415b830124b111de2218fa2886f059c849443580420922219c5a503da443a203c4ad0cf50ebe32686d286f70c5c8ec436182820ce498543518ca23c5217ec14705fa2e543568c650d5e311454d8267165e0a5c22a4295852a0d9a0a3c2fd028e47743578b870da61b442cb8905120616541d080bf0d5a3124349869515224f1c6238b21135a0814029835118460d24372810b0fb2455466743518a6e048c0ba43498d2e1a4c48442fd8d5631a459c86ab0d5a31c45ce86af189a270c14b826d0662247c29a837f2bce0eaa150c37f07550a5e1989108828f1aac14b8c690d562ce435586ad18e20a8463b86550cae2e7448e86af189a246c0a38a9e85530dfca5341478662099c307835706b655940a48ecf285e051a150c6ab173a0cc448e86ad18e20a84330865f153e099c1ab835b06fe529c76742a18d56246c3578c4d173a1ab4638891d0cee062c4e18331028a14d4884891f0bfe3ecc29642978c6a0a84329829705520bf41878acf070a2cba17ec6930ff50bc616e8381263e11c2177c3cb08a10aa633482a905e21d7417742f18d5e0bc45c3839b17a90bc636782f10b8e14d44b8837f13290bc61c68635094219ec3ff878105e242ec0f888c5130e0e6c4ca42f185e20e6c1c08ab485e32d7c46f88e10746528417842a98c6a1a4c6b582a885e323144b8838512c10aa615485910d9e0bbe3578b871642578454842a986c2199c33486350d5e1b542e385cb03be0e94154820512e226b44a7833104ce0ba628b835a85531abc34982a91206241405f42a98a6a081c42587ed202223bc25588dc85430a8435786ad122a31944888c4918da1d7418382a90cde02ac24996390a6a26f2154c6ad172e1abc624859126b22f8c3ae83a3071a242c6178911122a1a6434b95df098a2184568831d0d22433c635861115390a8631a86ad0d2619743268c6f0fde1fe433e86ad061e2b441c28b32852f1004633425b8046049212cc06d00960c149b8425580da125c7ab4009801236d46cc82bd1b49094e624857118c9078e20185f6839740f42108d1a836f07d464e92dc834710b46648ec0834358a44db80be8197012c06541898c2242d20bfc0d7252e166c41a95f70daa06348df865b0749053626d95ce826718dc33d413183da16b2069c2a90c6102de2218630813b459c05480dd21c60aca04ac02720e250e2049c46d012311cc017c0dd22cd) (q (ReplayFast.packedGroup 6 0x1722394c729070a14c4633838112e225b44b48393129223f492783d707c225d40068c6d12ee4c744bd4d3f8f4e3ac2394c53118ce0e241c2896d107a25f441f85910da21b544b88307275a1ca41d189668e530f5c1ee896b287e172c394847491fb1af447e4d3d87120e1449c4c698712567c97085c898cf0e241c08c672a0a1c1c2c384e3070a34f429a89671292467c354826718d134f61c08c670712331269ac58709c614a2633c3810712138c1c28d350abe159c6338c6b168627ec57e81f51a7d319e35c84e31a6a157c2b38381071231ac1c28d3d22de319a69ec4e31a6a157c2b3838107120e14af486b92772279a69ac381071231ac1c281771a6a159c6a086b90fde1f3c4168d3d18ce4e144f34d4187120e04635838515fa0e041c48c6b0d7e1fbc3e78d350ace0e145a1938513f534fe35f91289a7b0e4c35c881b1a77448c3b686992a2534e641282dc9a6b138c69a838907021c1c2ae852f079e01349d294b298d331a41ae4d379f1e1fdc7e04d3587020e2463583850f7d03360ea80cc9a371fbc3e783dd09524d5c2de81ab22e5343659d81f513e5332625f8690998b161c63b4cc18b0e4e3a638c4e30b3631c494b4cb5904a4b341ae4c8f84fe4b3416e4c898a6637945b98b5498ef138c6ea8c718e0e14a2637d06d04ea0c143164c6d84824aba635c4e30b364a5c36a86a918d30794b0d451b8a36467a633caf318ba2d0a632c5e71b22373228dc51b0e0e3752625d53d17553126071828a922705dc4894c478c9a57da622c6a72c9d308e2d08ee48a1704140cf44d789ae15dc2854bd58d5e135c2b48bd497c71aac5c94bd58a161edc9734b9d8ad212a40d14b87817602f405893d3291a0e925aac119004d03160e380c48aeb039c2ba4b538d6649420dec60b03792d36305959c968f10fcb00406380c656fa516ca2d221d01d60e88074903f03a440f41478b62051a0bdc35502f5001e0748006967f1b3c6d64b3582b24342594c5332b792c6e17c946c8b5b126496141bb837616120dac1b50b592c2e06e95ea95f3007c7954ad586625022568c33d2955188e35d8622956b13a49f94a2d945a50aa54ec6ab28c10e7e2cf839e93c30cec35449d787920f4428149cb8dd6536a4b0d0c124e211c238bc62b0c6212749584113830a1c5c08941f793c21b62062c0c503ed1cbe246872e91730c043148cc0839740f40e59034916f0dc48d3481587ca4afa3c0c1231bc90ee63728cdb0fb21a548ce417fa6fe1f3c3e887d7101a4cb48ce407180e22cfc4b08b2902fe2d542b88a9c82ff258459486af00e22cfc0bf933d0ace296436a896116521abc35b88150f02272c5a9838d13ae20443f0817f116e22e41dc8ae706160e8c1d0963509864e5c3478b470c6a194c99b8b4c93af05fc03889d7167d25860bf8071167e25845aa8ab512f22b9c52c8ad113af2c2c98487cf0fa2109c40689d7168d2b464e58b53117222dc1d195d127120e8405f84c30d1e4e5c32986cf168e2d343b58851220a2cd458d8acf9016135497d4ab580e22cfc4b08b5513962d4c8878b4d0daa159c0bf952692c3272c5a98071167e1b0c4b08a9d0ada2cd42718ab50726579457c4ab580e22cfc361817f12c22a742b68b3515ce340c40a878110261f4c4e58b530fea0ee431a897914b20c2c2de84a10d1a183c8df4a9d82fe01c459f91931a0527de686890590161adc3498a9a82ff05fc5a3890516360f840388b3f03ea27dc1c192c115374f9c66d490580e22cfc0fa89f712f243dc48249b7a5821fba213c7d7233a1a6c3f7417f80e22cfc0fa89f713962d4c06b8071167e25e42138b1b03ea27dc090817f1652272c5a988b711722e045a689d7102220243c887b1136e140c1eb83ef20d22c2a4dbc071167e134426e90f90ad22cd2213c9cb16a605fc5948a9b0f4e01c459f90dd07ae398c5a689d710121ec4408879109de26dc2d98de10216134c357897903e214e4201850f084e04bc027816c82ff2a6c3d389cb16a601c459f81f513ee25e487b8b1b153a05fc59a924f07ae17943088a58956316d4888854a953b01c459f81f513ee272c5a988b711722e0406b4a9b9016275a514c13d02d5275e4e58b53116e22e4681910516aa2e045a649cb80e22cfc25789bd00e22cfc4e583b71d25272e4de807125a22cfa4dec071167e1a4c96086b710261f4c4de8071167e07d49b749c38fde12bc3e788dd286216d24dec4af0b7926e62ce8782936f2ca43578071167e4cf40388b3f03ea24144fb49ad8a723da24cbccdb0d6e1a6c8ea49618ace25824c3c4d125d240ea4b0cb55257a01c4a018b3e929f09ac113493f89ae43e2038c07126cd24b66b086b6923b14dc87a407180e2164459486af0b16246e9ee8cda922f0d5c1ac8911a6361b82477c17d27fd22d620d88e091034af43f7479d8a6e1e72038c07126cd14360f2819c80e32204038850d165101c644088b50942172c4bc86af0a0e12840388b530a6e05a458d84ab0d6e2c2c40587a721ba0f5c210841b08da430464487ee916b220436886350a1a2ca435786b710221bb4038867b16a5220636a88b9116e567c2e485c70da215d6249800a80e315d4038936723a22d3445b88b92b3e17242e38881165256942019349209922063ae81df2bbd15d64bc807126ce47445a68575161614d429b8b291636) (ReplayFast.packedGroup 6 0xa7e24780bf003e006c00e83292b323a7434286031219074e82f8e431d52415c2a484831395061601580370a6a00ecb0e8eef0b92567c2d88c670a0e0e040c292630a5a4e4c24780cd233218c40318b1b05f2477438d868520f64c32031d0071ff615ec73c402b806e14d401d961d1dde1724acf81770b62319c283838109020614aad852d00c6123c06690551d3246640e988d71f961c9439386e90f96222414f83ab06060c1c7ce802b253a416476d863f0b050a7e8ee926920ad06160a2805d0e4247741d340639dde319c28383852ab614b424791990c3e0a7c75381d30a92120c29287c30f8e44ec0318cd102c6378c23c81852212358c1818760853f141c777852d091e466430f82e1085618c46338389070a0aec0e788d70e3e1c9c865916d0e921f2c29283bf053e30fc03180c71a5a376c0b182db1c8244b4324429f890a10bc830829f0aea05f443743bf877e121483088a30ae90efe46b871f0f2a432c0e782e1187e018c0638d2d1bb64a24585845320820efc218461f9faa39b42bdc1d30c3d120601b8535007617242d8850707121204a3382d3076215ea324cf811cca187e2a484830dd6235a2bfcfcb1ef23a6410a962711ad15ee81790251f7e074c2a484830afe1f143e3915300c6235c68890bd1d05120601b85350076587477785c92b3e05dc2d88c670a0e0aec1d8902f03a61204741852d11ae033439390250f9614962a484830afd12066de8145226e05746fb92211a2111e675383c38a922b7a0bcc237004d03ee2bd8822819b45641e790d3054618b4330839480eb06a403a403f80c215242419425187e00fc668403b80ca00dc29a85930b22170c066803b01f605e41db8db082f30e048d2817881f700dc29a80650b86163c2c8859307120e141c0806705b203741e18047017e03ec095816f028a11e207dc023027e05bc07d82e508f30e9c7b4403b80c2141c1c483850576361ca3382d305b62c2c7a08f0d1e063cbc10a803b077e0f0c23c812b166a03b472d8041252a235a23cc06102de380429280f122563cdc3a380450db50f0e0b98175027e04aa066c5c30b1e16442c98065006e14d42d880cc81a3436c09540cd87120e14066816f02e6011c071812b0036008c07d80bf05ca0e041d3838501a2291a172d1272c5d03361c28c6707022f9c15d8145074e017456d8a4715be135406682e5035224221b1c47315b10b9602482bb244233a407180bf01a30c4c7b440cd89aa069c0e3864900622422032c0370a6a0e241c2838109b641f43ce856b0232164c58580650092051402e954d16aa43ec7d082dd23e6022e1898a4680cb14d42b5879d0b8641f493a85930232242c26d850702e642640328e4d1d7e0724172909d0bda022c76880cd1dc603447c842e596520e9c062c3b31dc5019629a856b20fa1e7448585c302e6426458585930232136c0328d871ac6031459483a702f30ecc6de40c58a0e42742f6808b1b3a033495180d11b79019629a856b213241f4023879d0b86164c08c890b09b616c42838933213a17b404580c500ca0d742a280f3815e0eaa062c8d70e4a454c3748743018a3c1cad692a31e4a034616f83aa8117442c3548267068501961d38e830766396a01bc389070a00dc83e932f024900de6a186c31a7a1ca46338389070a0e0415d812d06c6164c2c7819d0116012429280371be638cc030804500ca173c6f78e0128ce0b4c16d82d91616071c71c8e0f1c0a386c716848107860b8410a803b01a205e48d14065808a0e041c4819d1be6012415d87090b86081c85e8761075638fc06080e5199637dc000847b1c3600a40e882e508f2453c3738e38806f0e041c4819d070a04b4361896912e205f477680370e121d84a3783ab1bed00de1c08385071225a44b8817d107e067409685cf1bde519c16982db05b2037405f82df1d7e3bc476e8ed71d9a034401b8215008a25b40f9810d00c9022e1c08c6707120d8c2c9819d070a04b46a186c31a7a1ca4283808b294e0eac41282f9040e0b7c18385cf1bde519c31780f312d21b1c0be81a5137e3c347a9861f1e8103ce7008df31bc6386c7228e3900c2071c07980d1090a04e2045c38118ce0e241b18593033a163c1c2812d1a861b0c69e87290116173c10380d928de37da373c45308b61e64716447988ae11e2045c38118ce0e240ce8385025a141c84b8def00ce519c16982db05b22c2c06e883d017e0b7c04583050c5e1b9c6f98e251c8a38e4adb8e0e8dcf1b1c0d28f251e823c34adb8f528d8f3afc7268ef11dba46ec77d408b8d8e1b9c7268ee31dae022c76846e780c206940788e5b1e4a3d047818f2f1e0e01041df80370dcd1b1e7008e25076a386a1b1c385071204b46a18d3d0e52141c1c08c690b8e17246a080bb03ba077c6a3806106c63a0c6fb804101e6235ca3382d305b62c2c86590251f7e3dc480a82152a810d8e1c087291a8631a42e383890b92350405d81dd03be0e1469e8d472ab614b409686c31cc20d7c444891906c6418472081a91bb6519c16990550c563f5430f897886c7141c1c486c71c8a3aac0d480ef2be2377c38f946705a644ec82c8fd906c623a26a3d55b0a5a1b0c77b8ee30d8e398477d835f1112246223cc479229d35161d88edc9a870e146a1859112f9350e3948389070a17246a081df2b9a25f26a0d59f040e))) (q (ReplayFast.packedGroup 6 0x25b426a851d12fa04d42b386d5074606742a18ebe826b4fb497c9384811b0b940e9800f18ce0e141c4829b0a0e0e0415d8145030a02341df8363041607140f081df0752481c81d835d02d2348c128826707f60044087810d026a0e3c1c988bb16862d4435691051016204440987370fc21f4c0d785f7261249cc2de413599b23924773813504f609fc8658ec91db21be44a6436385ca0e141c4800f0536074c1df820f06c61afc18c805301ce03642178b1508622bfc23a847107960fd4120828b2902097c013443189524b72217c4d5070a23f492793b107ae0f7423a8b07078709042f443bf94a6293426a851d14ba0ea410580e701b24eb41eb83dd08ea292a1d4c1df2b99085606f8058811b042c2838ec31c8e05ac07781350e3e1c9437f87490dd202345298a4d249213540878d65042a3ab402c91ab01823af42548078842b44ac11a832f042a4ec4478836c811b0a2414082871d663abc75682e301190d8e172829b0216003c6338389070a01a4035806711ce20fc451814502fa21dc0b58ec305120a1c16e41858a1606740f2891e80232c7c1c9818500210b961c28c6715be003c1c489e515c20a6c0be81d315b60b945718389070a27940fa8a47001a2b94882880b10261cdc3d387bb0fa6327c92787f1261201bc1eb842b06c50b9635f82df87c22a6a0e9c385021613bc0e983850712003c08582df1bca082496a84db0a060fa46f2912485bf042c6338389070a003c14d82df1bca1afc4ba83b912d50b7e6f2820925aa539465b82df0c86435c6b842df89de074a14ac65d0da60a54316429b82160a6c6f28381070a25a214fc5670ada474457e429b87020e146338af115de0a6c1eb93ac85370e141c0829b15f60a7c57a8c6d14910a7e1c0838507120a6c57d8aef18ce2bc426a89e7001e2bcc9d887ad0f4e204c3e791051a064e1457b93f115f90a6e633838507022bc435e838913ce003c579822d895e4b720ecc56d0021074e4b38de515b5061658a856d162504e62c886d51ffe04de0ef866a81f7164cb1640f580ce0b7206ac3ab05f24d2a067c3070755033624783a8818b0e048d28d38810705f44b84065872605f48818d3b0e6900fe011812a806f0e248c0402b8cc218aa008c17d0d45003e1c080370a6a00ec00880f5001e00ac0a2804b009a02d429583ab0d4e4faa015c02b006e00ec29a80110b8e173c07a858f040a003c1c08c6707120674032803f028a05c406280830a56032681d83032551020e05781450702319c1c4819d01920f3c1e4871708da016465a808304c60c4c16e82871f523be4754924d1fad03260a28050818b05141028535075602fc81d947700d6007c8f68e3d290d01960a282050a6a15ac5b98b29079201441d580bf28ee01aca9c9486805700dc00781450a6a00442e782050b8e163c07a803b070a0e040159499007e15ac59483c900a2224c05f4051815e5234172403f87120e14a40812a805700dc007814518ce0e0429a801101ea173c10285c70b1e0e2401d819d0a0e0e1415d802b007e224c524949928ee098c05f403f96360eac41282df06060c1c3478afb007e3bd476e86791df500fe078803f1d423f4c9268fa4807f00fc73c86791d5500fe03081cf11ae1c7c8b6803f08fe04e406a8f891cce3eda01fcfd91cce3eaa015c1450a0e37cc6f18e3f00c2073c46b915300562c6c1d58e1b05be0c1c06a8c3f08fe3912015c1451bc60104712802b199651dc1d88e1b04fa2922015c0cf083e10841168e331c5a39143c28e42801f319c1c4838507022b7c0078ad702fa2792007c0370a6a0e0401d806318ce0e240ce8ee3001e0b546a2400f806e14d41c08c67071200ec0ce80631dc6003c6ba82d91a89003e01b8535070200ec0318c67071206747718ecd070a004477a8adf0b8e159c2e78507019200cc0078adb20fa058c0ab8cdd1c9a01440ea893080230e046338389006e00ec0ce838500ca00ac008803e81170cf409540118a6a022c3a7801124c61d747718aeb07262b5a045c535118a3afc8d280c4802305143a7955b22125204008951c807f00ac1c08c67071200dc01d819d0a6a16c42838edd007e051472683b1076e3b8c75f82050e9e3bbc77b852d2ab6075c88480cd026e0c0c77887270756120c3e5966c807f00dc29a803b00560e046338389033a00fc76e40639c9e498a01fc3b1076e3b8c75f874f24c500ee29a95e6805700dc29a8c6707120e1401d959f0b923bbcb0e802b030a1d7401f814502ba074c03190071fc23fec68381d928ce456456f8aeb1b620b7c07d4063806e14d401d803f028a5874777959f0596022c8ac806283a700dc29a803b007e05140158c67070a10ac0e982cb00c5074e1e1900680c700dc29a803b0b9200fc0ae8145070201740c2875d2c3a3bbcacf8065070a0b6416a809f0c5e018c0458e07097a4c340e98c8f20c62baa0e9cc67070a182414786130bd2030e1eb8adf275a2b6a045c3850115018e1c2808b102d00fe0c2802b006e14d401d961d1dde567c0bb80650b62319c2838389070a0aec2968745019a018c16582d905aa481c0e982df0626030c84c803e818715fc812403f82ee1d1430f8649042a0a6c46b8ea71ac63344061803e85371c7c393916d0f960a6c292902e83a714d4296848f1dde16c428380bf003604ac14f95e303a5) (q (ReplayFast.packedGroup 6 0x724b15404584f2016405496670436180407190a5061a0b9c0228e77133a178c20d8e70808b09e402c80a92cce086c300830d05ce038c4ce85e3008a3a9420d8e90808b09e402c82e701c6085402283b71cb10116186848904f20164054966704361804394899d0bc60b9c10a8679008a106c72983b31cfd0116023827900b202a4b3380a3043609bc300899d0bc6398c04d830d05ce011407180c1015649241a789a90dd2026426890710a7216c423a94d308b2300460888f5096e302c357841b249e15e4745472985ce09e410a83b71cb50c36852827900b60c3473981611fe90c3613c821505ce0edc72a42e784f2016c85282152b5605847b4409b8e8a026c17382eda3620dfc84042e7a14a09e402d87290e6a05843c2409b808e086c13c80590152599c02d80a304de18043a291b106621ba41c3964d0bc6038c05390a5042a492409786f913521ddc83890730ee6026c17682e71da6367c7da8f091f62069c923929a8137026c92487430f0a059c29c85b1061a36dc8028f1b1fde387c22d8ce28f0b402c1708fd88ee709e410d95348e8b0b3c15d827900b6429410a92490e861ca439a81611ea60edc80547438e860bb41738f091b3e3edc39581671c111d0e3a182e11fb2369c78781670e5638423a1d00b1b6e3c6c0b3872b1c3d1cd685287291cde0b8473e4729a14a0bcc17682e71cd256ac7d747278392075479147258aaa125ca694721a072116c6e542a1815a0a8238fc52b0d4e026238dc6af17c51c5e18789d28d9741c4281409991121b2a030c06101311be619883588dd7008c91f46e98d521b9e27584e9004d1b8e018922e8db70f4ca5d445988b21b8c6af845b1d2d1b1e36985ae8d6303f409541e18b9e07842e346a380561e5a324c4fb216d187e36a85c90aea171a2f7c0d3093233c22c1c0530aff0814075457b898a1a3a0e8c2a70c59071e0e381cf0392075475a41c78af6071c0e88e508af75624723454da0da18b22a4d14506f91496840912106ad147624c953a891f065c242c4eb0211120e1408e3d0bfa009402c80a904e1120603592b286f307941bc961a88f32d0c2bb8b22886302842a7426f80b202a4137442f808e258a211c68f0da2038ca454115822a070a1ecc4450b1215821dfc031018e0afc917438f8da6236436a4363ac36142c0598b4729350cbe07484cc85cb12fc348847101b60a7a162c73124ea140214fd16708e10a6e307868a852b57242d34223a1ba2254211420f8ba246720f9c2a72a85074e2c586d4838b014c14541b38e2218220d6c33d240106161538226826b1934368410f8d6215b4879408d8d7a1afc578406f89aa1afc484401585a60b6c2f48d9b0c61004e69f880a8023136c6f2853316522d541e484fe801f043c0078c67070a004c1c0801112d225c44b986bf00dd0046087800f18ce0e141c4801307020054008960f1156224c451806f83ea17ba00ac015008e0124107816b02e614cc0954011870a0e040088a4915ae0e04007838515e6043c0fa8c6715e2004c0378af7220a549c40585670f4e21447588aee80df0e04007838515e6043c0fa8c6715e200341338af528ee0e34037882915f901be35e91290ace0a7c42886d115f62bbc31a88748023043c63383850026004456f817d00de2b6c0c28eb080df043c1c28c6700222b7c0be800f15c2004c6f281190a6601bc9698f0b15c901be26d84ff07ae0e046338389033e0e1452382bb0bda4734006834304463e8457188d11da21fdc76b401183a61afc087800f18ce0e140098011165e2c4c0fa8a51026a2ccc882880b10261cdc3d387d3036613d42de930900de0f5c2508475160500460078385021e319c009817d030a3ac458a80111ba24b4c25084af0e722c74406808d220a2c620c2c7a50f5e1eb43b6873d102606b41d9932506d1043e1c2838913aa0e241c289e518ce0e241c289ef001e27c41c089e7038a06144f5810f10261f4c2db856710a224e20e2c389070a24e442d885d038a27ac0e9c4db165214cc27f83c90c8507161c48385001e24e463389ef0702279c0098eb10f4a1eb43b68813220a27d400682671a1a44241f088d1065a340c038829513f5004e6338389070a074c00989eb13de13544ea81c513ea441440587a7249e4ec41eb83c313e507161c28389001e074c00989d50536319c4f589f113de06140068d0d035f0f844fb4185830a043e1c483851a06043c4fd418589aa0e241c2880b10261e9c3e9924f276216f41eb89f3095e31b44fc410f870a0e2442e910513ea06144fc80838c1e28b2009c1d3001e319c1c283890536141c04181a503ea07cc1d98b1514a622a459788a5021e043496d80131016441435b8b3d0d3200341b48d0d0ee60f849fe401389aa1dc43d387bb06d2493c3f8854d065e0f6424182c50025061635f9310811b194c8e8910f2ba21a3c2d183a123c1020e17281d3001e319c1c2829b0d7e0234041817d165e2c4c528813516661ab488295271016204440985670f4e1f843e985bd094212bc59b831b272e1a3c59886352762238426883fb1a4502360e9800f18ce0e1414d86bf011a2cbc5898a51026a2ccc882880b10261cdc3e981af261216f40378b03094212bc2388475166e0f2c18d939707e904d61c2800d05be2cc2046c2e503a60e140078c6707120e04046820912e6) (ReplayFast.packedGroup 6 0x51742b044578032193445f844308ee115c437881905460c54878880e90df193422184770dfa0bfc1d74457803202f405580bb08ad146e28d8c7090bf006436a83a3124d216e326847a90830c442b0483d88861ffa418ce93076e36ea414c69519b51f76198871087cb0f9440a86950d2e1f742ed48238452205e0858cce8fe3006481384bf0b2e0c54347864d11be238a3e5d50b0d151f1e19a87c5875e43a498742b98572569c3e1c2ff0da51ebe25f938f0b9e4954a2d479da18204a2310cd190c411e5614c90668f0b099cae34773803258a442c93288e570bfc37e872b2b151d1600c864d0d1250b445f86d11cea0eba3a1d24f21de152a39fc63523b91ce601094168e6b575484f87fe8e57534c392873e8e531974319472786ea158a390d5030ddf036c19345798032435c2bc45bb888602dcac685608af302dc15783730dd114ae00c86e72aa2009a25bc69b23aa4412244c537090700642c58df50c3e11ea23fc2050a4d11ee2c586d088f3082c3524457888a203a1f1c39d0783199436943698cba1b421b3c58b0b910d9635e908884330fa427f41818d6e3c046ae414f81ee053a08fd645029d04462ea92f2816b1a4c34e90228167134c48440a58c321792032c41d1e69013633786d080971a9c28140498b0e467a023cf85038500f635e86e4803300f4032804700320dfc45e404780ca00f443c804b11a60f8405a88c280331afc032803d009a210443c804b11a6006405a88c3070e0ee4460904f01660294024804702d60e1410591670b8a11d205ac0651082013401e85370a6611e200cc065007a01344208879009602cc0528049008e006447583f502d614dc1c3820a809702d4052804b008e090c147828b0c2211ea032c9c10079013601e89c10092011c420817303e2013401e8049008e05c4100810b0246044477785670b0e16441bf885f1196236c03288bc8223042c22b88c711861bbc6f0404d807a012402389c1023e210201ec04d0096012444692a9007a044429585ba8223011c024883d02e605c4025847f02222274357883d0402216c0f8810b0092012c9548a2306ca2244ab888a122064b2439c403d8092012c446803d02234ddca4c403d809a012c024804706ba4aa441e803d114e16ec594935f119e22642b386cf1142182445791052a4e202c0f887a7090605aa01ec83d1446224435f8831009601241ad832d06ba0e34954803d08fe14dc44e88990d5e134c35b880b0ee21e9c401836906ce086408881772ae22282088c4d309e237841e083e302fa0604088448382163ac223fc04900964aa402695251a461644a4c447b870a0c9a23cc0b3014a012402383870416543c0b9445b8cba182222bc6af118d10be1738d2b207e41221e3c62b0c620c04ac742ed87be555a173d0371a2e347213cc4a9095e2f0a137d32f09f643ea125c21b0bcd075e1d195cc83ab14d4b0f41cf839e06a40d38dfe839f00040d28d84813701a496f4045a7b211e459740358aee3b02018c047043609e402c826f014602ac018848300820f24a468099082100c610d827904de01640549667006a17ec018804506fe016402380a306621ba437c86a920e2038c0559249294e5754020916507fd01de821904d0836416a022c047043609e402c8035014609bc054966700620cc404c86e90bf64824020c5e5133900c6023821b04f209bc02c80a30152599c01a824b0bf655ec0208247070200c2020c3ed2a5900c610d82792492016407180a92cce00d412385fb2af6011c137805b0146010415d8215008a00c46ec8ea30e563d32018c2470576016406080a70152085492480771cba3cec6c480ef0062026c03c870122a648641e38f5524ca3c9a04dc45308ae584c7a24077848e0aec852924900ee1cac1db8db480ef0edc73d404584f2429402c80a92cce00d42fd805b042a01140b38e03076e3872022c047043609e4137805b00b2028c0549667006a17ecabd8041042a05bc2178f5124260ecc1a7903080830d4c0a286e9241100d613c805b214a0854173803502ce3fd41db8f36806b11ec173804504f2492410d90a500b202a4b3386012cfe026c07180c1042a267473180351b02372c6d58001039255fc33c80ef1106453201ac47b05ce011404d827900b202a4b3380c1042a017c01a8dfb1e7a03bc23f914d039e07540eb8eb91e3e12dc79c403588f60b9c022804104f2492485280590152599c300967f013603040e480771c6a38a470a847f08b600d48a782bb057e0bb470540778392017c0778077229a11fc390447b85ce011413c805900b6038c852821524923fcc6e390471e6a059c718872b05760afc1768fc685cf09e402c80a92cce18049248215214a038cb3f82e708f636bc1db8d8488f709e402c80a92cce016c3008215214a0304071809b2cfe0114173847b00be15e46ff8f4f01de12248a681cf03ae1c9c75e84b71e9515e602f827900b2038c06090a503920edc8028e19091258aa23dc167061b400c1db8f4885cf106c18682792492016c10a90a500b2030404d804505ce0edc6bf430d84f2492402d8215214a016406080a92cce026c02282e708f6017c20d830d02ce0edc6fc80ef229a073c0ea81d71d6e3c7479884b793520dc4398430d876e3cba173c2e702ce106c7f542e785ce106c6d442e788f6017c20d8f111c26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7dc272875d00c60ea40f2950517ca477431a88dd0942502a272c38713361b943ec898b1306471450441f786fe0e1c485899b1412210c4cd890b0fde336c3fc8697178223441dc862307ae18d48e6833713fa22bc20684e5168e182421581f71a96159c1b28a03045a2e520fbc17b03ed27f64fe822d16d5266e35f86bb133528265d1822d1411188e33d8623095e2ada5e0cb9f045a28125b2c7ef1016340c4c94137826e1b52561c6bf0d762d924c2c7ef1016261435b49f197fa27c45f24a118d7e1aec5618c95142201cc5e049858d5e2612734c635284d39961308e64976b1aec55d8bb49ccf137c43c432b85ae0caa732c2a5044d39760fa888a8c4b1d7431291dc97231abc5c84e5b82ea03dc0b94e598b461b4272bc6ad174d39560ca8562976302842b04b6396c62ec2139c27305212e36039817d1da929de35f86bb14ed15b634b86ad27ca2dbc9d98ba6891f1ab45c6425384a615b497f43418682123a626d24f21ba3132729d20313012ed635c86bb17692fd635f86bb17e92e363578b8c9ca3138443c43798b160de2727d4450b950de61bc86d48f0f164c3c34c898a66136c10c8c889c9b173c8ed85c897f71afc35d8bfa9c931aec68d4e478d3a13c2722c0d7071538f637381930ac538e6054948a982f0f7460b4e3581520994a2746078caa103c3034e31843609c2716ce03129a14dc0d04ac38d7e1aec5614e2981560c9a70fc2fb052138763568c289c370c6402982929c330e8cb2d4e159c1e1792709c62d0c62198c2244e11a65e049a707c60507924f02705c9fb0da60c141af4e098b36467a22ec14508b9381627391689c070e84a204e0187da34726ffc4e11bed247648e92b69b0b099c3028d851b45321e35c86bb190d37de11d80269be721d46e34de382ca171a6efc1752132173a6edc57721d537660ac92a89ba306e443c4dcb9352172a6e3c93328d1118605d849f08c136ee26d853101f52c8659084f09b6f07f40b54db599920b542f34dad86a21a326d4cfd1291218b26d3c64f0f313696138948922f1367e0a0839906b9366ea36835c964313542698b209b334cbc0b84d8982de05c402992c69b0b0f242f24d8189ee1aa26bfd40d21f935d60138d7187d617926b7d4ef0bcd35960b8821502dd35866ad84749abf14cc0a64d5b898612ec05f4d53815602ec105494d87462532023c383008d354649380bf09861a426a7cd39053d16de1d985b69a9b360c93b95b30e0e55140b94b818d7e2e026a5c4db0a5d352693b84971a79351e42b835c9a8b1bf43174d43a13205ca69fc05902d534f626e95da9a7721d43544d39814e5042696c64b0d1134ae26e86a89a3b21d4470482da94a20b268cc15f06b532160a0835c985b30b46424d17874202fa671c43509d90e5e1cb8399017d337635383530a5d336643a8cd18a0213fc1f48932910f221c05f4ccb894a11b265bc5ff0a5932d61c38d40993f43b42e74c8f87e615aa638c6530c0531b626e926e98d307b405f4c67a3fe2b4207cc0f9033d31762bb8c5c987f10046314c118d724d4a605c205001530062c8861e97df047401341b9867a06e25f1c18f090919a63348667017d2e6629186a8970f1b9ca5d4b818d762fba5b9c13d004d2b4656894ce96ab03e409346458a6e19123c3c4db0f0d2cce298856a8f0f41f42988786963755e430148f38cbe198405f44958cbe23cc24a862a95f73e8415b4af9867207ac0f386e106bd2bde326872a95e3079493b430984c60c2256bc49b0e212b562199443034110ce2cb961c852b474421982948fe316543f84a238c9a1a22395c3af0e564c3a3cec65d0f3a1ffa4fdd5a90da527de2b3861f8c3e1b424f8c4dd1b0655c42c5933893df048c66749cb8cba272a28dc59b0a3527ae1898319017d279e2e595870cd5272e92c84112ba9270605490a6937f197436c49a9815602ec1034963a44e082a2d0c5a1017d25362cb86d486530ca416e473187422e62382c8a706b511ae84191210db10be619382f905f61b621e2c28f078a0a32137c0290e0906ce35381b2808f547c48e81210a6e080428285cf0b9211ac3988046810f036c0434019803209ba365c0190d95120600c84808137006404d471f80321c7a374c0190dd11b9e00c86e68c3f006430f409980320262008c0190021190e00c8642871f00641c74179803205e2499c01916a9014600c8050926300645c3477580321dd241ac019106915d600c85748f1b00643c6492780324e22322c0190c89155e00c855684ab006412a46578032195a2a9c0190aa5151600c854492330064ab448fd803252c20d0c01903410d4600c835091eb00648ac48f18032590a04fc019013d002e00c800a812b006404a48e9803258ba471c0192c69238600c94b291bf006498148db80322e0246cc0192b21234e00c9580919f0064a5048cb8032455a463c01911c507fe00c81fe918b00647b048c380322b52460c01929a122f600c95108eef00643bb48bb803251ea457c019293522a600c943e914f0064a4648a5803250ba450c01927a5227600c9198913300648f1489580322be2448c0191d090c5600c83148ec300643b0485980322162446c0191f65220e00c8e7490f3006484640bf803202fa013c019004d21d600c9070850b0a14347481987361d72407c3390736247a23bc58b2ae2) (ReplayFast.packedGroup 6 0x29b45398861037a0ec43a98a709873090c2f44c2594c21aec3f786e510161f6461291c516df29845b786bb0fde202c63086b696df298435d8c39131d298635d8a6116de2b6c5238cdb15361ab41eb8ae517ff18342f24b6f94c22b8c9ba8ada94c3298435d898f16de357c5fdd44b15b92dbe57186bb131e234466d83d70d5e15ac56e4a6197f62ffc35d8cdb0d5a31c464a8a6100c62dba64ac6bb19b60f746304c7199b62a6c630ca6300c64f925ffc6bb15b22b6c1ee8a9a97f7263c5fd8bff0d7630e666d878118571abc5328063091d2ffe35d8ae115b21b9440688050dda4b6c8828aeb15ca06f45748407286245225fdc6bb17f61b944068bff184a30ac031856d8ada336a615ca6107ca298a5ffc6bb131e2fec372880d17fe30965358063220a2e9a5ffc123269a234411483d70097012c1a64b5996b62d841f28b5897f71aec40287db15b251545714b6bac22048c5b54bd9895a41ba32dc80b101a1f5c32d456b8a6615aa5e0c535125612fc660938f040a459ca2d4bb38a6a2eca5ddc53518012ede18a868e976b388c36b4bb3840224aa5d1c92f0216244e9c2891325a52afe5dd8bc3157e09e48374b9b924e1a3a5cac0a3015e0c9a5c7c3790d512e2eb0895f910ea573a5c1c5d50c8d2dfe2518df296ef14dc5bb82151bbd2dde29b850102ea05c427081fd02a92dae1f78c9911de39442814b699ae221e42f34ab18ad22ac25b3c4dd296e49da4c7c98f129517ae69385ea969b0fb4457498f931e259c03186bb131b336c356898c821f2dec5bf8b85021e2de239fc73f27f52b360398acc95f330e41078bfe959b12ac2314acb895e304a2d0c5a30b410bde17b82749587090c9574abda70e24e245ac875054a24a23f8c637116a04ca1ccc39915f1135e2c587f088fb1acc26b404388fa010a175c49705d51e1e6dd8786957712fc23a41d58b260752324c3cd0c912ade016925e937b1aec4de41bd837a236a559cb4d11b523be26f9438906b1afc477470f867a20d224ec49d0e1d073610e9534808707340214a0baa5658da501c3312995236686b88d882231ad408849fda68e25024d0c4ab20dd266e8108d13083a405a4a1c9fd115d232669e844b0176374c6a44063870a018a414c31305190de635383792ae11db690983f68ecf0f841ef89a08d43132c79440639d76018a14cc6a9242613ec1f840638532099c031860f0d4231c450146a18662099c1ab835b03d20b1c1bf860f0756469471a42c784ce183c638429986fe0b1c03182990d410b1e03182c705322b0c3c088c889cb1a9c27084df114a0d321d4c3e116d10db61f083df17710b1e03181f706fe0a66887860f2c1a28b2031c06309ca0a6450193ab17f60cc41338357071a442440d876d19b61a643578acd17b653f4630429980c60a645c8837f17f6336a14cc94300c60dfc5fd881b100a1db43b3882907520cb44cd8bb3157a2d9c1c3886105320db450583b103520b1a414cbfb176e336a1d4c94300c60dfc5fd83a9045220a24a1c78109cb2acc198826715a22acc4a18ab30662099c1ab806307362fec272840119b513965598ab7070e0cc413383570736139255bcab30662099c4274ab380c62642504c53f0905266e3728cdb0f521a5c2798b8290530dfc1c3834d18d6042c3728b9b0f523ac45c143a997f620a45fd90c51751018e03183a91336280e198826706ae0d6c0f48a0306fe333c8d281590515280e13381b906620d5c150835b03d2229404b837f14050a8605782a09407033c304499b8752018c4cd49fd881a18224a1c37f0662099c1ab835b03d24694a5383ab28e202bc4a1499b86fe0cc4133835706b607a48d294a7075602bca38811f12870cc4133835b0292222445248c98e36336a1d4c3a900c60dfc38d888397fa336a1d4c06307520dfc3c086a197fa4b6c66d869727762e148678baa8753018c0fbd2db1325018e031833104ce0d5c1cd86a103ee1d34464899b070e0cc41ab839b071a0d6c4a183a90452336c3728ccf0d2e1abc3d4810b02b642b40ac84f30b9e172414588f91105266e13381230c8a14dc4f8946900ce01b428281b32b2a18d46b584709193018c35081f70662099c1ab839b06b61fb4a7c80f70206333cab8822917ca23220fbc6a100c60cc4133835707360e341ad81f713360ea44a18cdb0dca08a434b86af0f52333c085815909e60a2c6128c2b06161d4a4cdc0630662099c1ab839b0d4207dc1c68123199e08a44a1d5611702336c34c86af17b22b2c4308c5683ef0cc41ad87ed0a820e1c07b81f7199e08a4464ccdb2ac21abc4d846a180c60cc4133835707460d6c88486a10b22145c65a46a180c6099c1988357073611541c384e598d60cc4133835707360d6c0a494e92212150c444820909ca019c09386239bde20da272c33106b6052488488a5024e333a22ac3312399018e1bf806283ef082435d8c9d12861152031c06309ca07dc5da8cdb0dca1abc3ec8abb17164714464864516ed07de272806303ed0c3e3539439115d07de0fb880b0d6e1abc5c48ab3061e2e3a0fbc7d703ee1fbc091869b17022f94350892e89cb018c4cd898480c70dfc03184e50eba14d4b068c0089cb018c3c081f787520e1c0fb430f861e1d4a1d4c6bf0d261aec5c086b725fa2f3a0fbccdb0d2e2f0450490cf16f608b44ff406386fe)) (q (ReplayFast.packedGroup 6 0x48c2a08e611d4a34f4221898e9d5b0d1c0fb8385070e26944c79553094a3844741959304c23a64145918500a611d4239931511e93a667cf832701d211d24d2c347239907de4c789a5069a0cdc19a86a706fe0e9c1c283c703ee3b5c13c8ca7182714e46094ca7918a140a5d5c15502d509e638d8278974b540c145427998961adc66d88110cb61afc37683df157d07de1bf8385134a0d343538337066a131c1d38ba518ee07dc76b82791e292e96aa9837f134a0d34353827903ee0dfc1c283a7070e02240398ed3175507de280853303ed09e62638c4b1d320fe456292db1da60f845d286bf04f2329a74cc5010a6639824d2c98f068e269474c82990bd13a66085837f074e3a6429c8ca518253a661bf83870246150474c8eac934b131c1bf83a7070a3c3c78889a518ee3c542f48f1b87e24fa41e58ef29e2b184c1fc8d1098ef371475c84090f2d26967888f0f06fe0e141c38123134a17a486b83ed09fa2fbc4d285e90bce08241d38c771d930a247b44c779e2639ec63b85671d913c4e05e80ab1ca20c9c110828a934b131c1d38613134a40b2788c34702160dfcaa991cd0d52138c61b4f0f868e042c1bf8f111e26179c7874f138216184c2f483d71a66048c7304f11aaa63c3e8e68ca49e17025c864941499bf0ec41d98cdf1e2610747884f0781d602fa780cfbb1eda0b046dc4efd9c5252141464235a126173a117c6a707a900161178005046934468108d1120593bee3b785431e51121e2438e889de71e5c05e8e928ce702a405586729c530bec1934b939726312a70fce29060a387a714c6731c5209ca778c4c91fbe3bbe02981749dd70a1c6844ee798962b141f08b93a7be555a5aecb5d17253b960e5828700ed3b860718f2c9dbb014c10281729db7111c1ea44798a7211e2699cac527be34cc35b4d139a2640b420f9020939327241494ca598962b141f084f50f7b1eac3d687db10261ef435b4c918a6a33125d5d2db17552be6372934d218e1f641f08af8958b2e141c98b5a85ef0a4c17b828e94271b943ec90c71bfa4a3a039c6b90d7e32445098bc500e62b12609cca5098e0fe480a902b1da6305c2578c129db318c46a5862a9daf17a476ac8c5078d30de5f387ef10163b4c35b92db069230da769c3b905be4b6c6014285850a1a22768c28700a6523a766c71b19372f9c66d494584121ae44a28c9a9d9320744c94a69816a29a2761d0d710e93a867e08fe3057e36fa688c41b202d0e461c8893a998340ac688841f2039113675085cb089a3302750d5a51d413afe2d785ca9d3306c469e4275815209d2685cd0b1a210cce19988af090e3a6275cc4131de6371405e8d449d6f183ca6c864b29c13ad64628eb3a93e18aa757c0231d213ab61d385411d5739847524ea98172029c1934ea79a22107480e4ea58b4a26bc8174ea38c5a42041454633882e53743194ea1a80a0f5274ec4471a791f9633187e49d333a244574be18d7a1afc5f04e97968e16ac0134e9385623942748c4472b053a2e86b80989d1311043184599888a16623d0d0331f5a3bf43d08fda9d0b2d9461ad2db0d7e2fca618c43907a9305e60b8c34982730c41ee8c12991f14c459983c9191d3a0e86b8e7c9d03130c06c846e9cff0a4c2fe828a9cf34654a394dd7894621e24d3c9a71bad37e67f08e79242a3e22685d02b0842405203ad0091df23f5c8188e4300ea3772684cd091a161074210901a9a13404c684841f201d37ae11f8e7c987732e461d841d1ada00046fc81a71bd539f69808889004d39ee3cc87969bf7108420f8fe49bf337e420e8dfa9cef18642f34aa188da2a0e6e2842e94ff29fc25484af150529fe55084ab14fd39d66839003083e3fd2697d04320b610846974b1b8c962c6ca6c4e73847e178c36541b58c9604a20cdc1b50336561c2e74d0f8b8a10ba685cd0b0836343a738c4cb085d0d962bb8364939317ec14549a7883e37224d2c9a7139212ac4d24633a18218ca737d0c11e8e18aa4d3c4a9095e269a736c5e9118a18c2319cf470c6539ae93c862c9ca3000c31645f9a18217e431543a987522db271bd56112a5352e18082b099f3352c67c4e35891e336a6efd0431a5e3cb421095a520b536ee01181269a973e4c20e8f988df71bec1194d498822072a680c0bd0d8d33fe67f841b1a01317e31c863718bd301625584af18091f7e3ef87a48937126c2088b470b4d34d617d866e998338dc1ea4cb587ba088a64ac535028a34d2638d5b108a242fc4d4939089af12fc26b85ca98c358441f794e526821b2cafc91670156037422890e4985725348138e03034130964a68bfb0b1611ec4208499089611dc011819897f70e6c0e946218fae1f9c31091c2975b159c2c4858d20ee249c9c1447f929a1d3439888a908fe02fa5c1c4bf28b64e3a5b3c4dd16ce0f2c2b14b6f86722d1c453418f8e264a5c21f818f004d29be3578b8294d30d2466d498f931e29a45378063175a4e8c35f949095cf08a42ef4a69931e2b9a530c98f070e2b9a4c7ca61131e2fec29a86bb14d22dbc3f7880b184929a65fd8a690f7d309696d8c2b28e52fee61286bb17f530ae0318a72984b30ac3f54b6f86fe04e2534ca61131e14d44478c0094c32dbc4c78a61184a1aec66d8c610d5a29a40318ba098c30e1435d8a9b19b64b6c1eb86990d5a0dfc61c8a3114be) (q (ReplayFast.packedGroup 6 0x81c2e741c98096140c11c8ec2835729a456240e781ce381a09dc1ab1275043ea81832681df4284145402b8056263a02fc0cd082d00ae13c813b068a090c11c834b0056043c1bf8385070e18cc252805e818f3a9c80a405f84520e9c13086131c4e408463b899b005e038c01882831b7e45048188f8f1fc6017c063816902c216fc1718f271d0e40cc0778509039248e213cc98f021e04ec1a5907d00560dfc1c282390666090c1c3853b1d8651a413c43ad9cc2344a199cc13131d09e61e38e9308ca10f42218754827709e44c7838506fe0ccc09d834d0d4e0cd419b8ed6827700ac087838506fe04ec31586310f2e19cc71490810926127c14590cd0b9504ee1a3813b0056043c1c2838706fe0f2c1f88465087a110c1d690cd0b9e059c70843ad875a1c3427a862d04420aac1458ea9113242842e785cb0a6a511227ac5ad0006097411343ad98de2e94749433382760e141bf86a507f104ee015813b0c26435c177c3ed115e2d741a6413b8056043c1c28333069a048c09d83c51c3e153213cc98f04f200ac1c2837f1872184c199834d05de3ae4012863286670e141bf83351d2602a4a818efd0a9a0a32177c3a702163294688899b086e40c213cc98f0096048c01583851872184c1e2906d0c5a19cc8a08e1e805700ac4c7426587964f2c1778dcb08a108d67cf84748277048c27e90cd0469021e27285028057043c1bf83a7070a0e1c86b8ebb04f2021c114834b04720d140158e7d218209841998487087a22941fa8c77098213d41d68265006202fc09d8db6875b0dfc1d3810f1d7609e404383450472435c73e8385005643041c3822904c20d2c199848707ea31dc017861d0bda18f414382830c060eb47508d368c7b0dfc1d3810f1d7609e404383450472435c73e8385005643041c3822904c20d2c199848707ea31dc26084f5114a10f43548103036605ac6db8661119d13d629f8cc122823a9a199c22904c243041d383f918ee561c24684cb2436038c199816b02ea1c1c0aa95850b7e008cad0433387f20e9c24e8cc084c355846254087a1ae0e14130834d0666021a1dec3bd0b95021e1bf838504c20d3435383c7066a3aec13c810f21ae18742f683a7070e0fe43fb884b0e3618f47c584f5010e352c8d6463d86fe212c31e471ba1ae4204316865f1d9617ec68895870996027c07189c88c7b0fe41bf83850d4e0f1c1d3863d235a1c6c31a8dbd182e06043fa8c188c7b0e1c1bf803b0a6a18f4a828be7213e36f43049351182e18d46b5484b98962b1423c83e10d26265a3fbc3f921ae18741d3849d1cc2330427a90810c5a17ec80b40879eda3eec3fb9659010e3f7227acf8b066a17b40448943075a1fda130cebb04f20dfc86b83a7070a0e1c0858ca5186e121c1fa84f5022e009cac982611d320a2c86681671e3113d6397884b04ca420474c84f490971cbc5d2884a986f043c75d8279186e353a3fbcf010fee3eea61bc38706fe0e9c1c28ebb0216329404480730dca203461b8c91268536f61ef83a89a9f3aec13c83f9070e0dfc0858ca5068e0e9c386849d1d06330629f9014893b1d9c7424279a1ae09e4272849d134b0d14354475581721c2475f402b80563ccc318449d84f2435c272850306fe0e141a68335066e3b5213cc387070a043c1a3834b06fe435c32282792b26098466083a7093a26943aa8c4a9983435c322884b16bb13ec35449a581124a0c7298db88eab0dfc4d28b5d0cb64aaa24ec10f21ae19141a5837f070a0d1c13c8261078a089cac989a5074e0e1c1eb884b011212746258073130912761eb83df0eaa1272425ce990e5e0a2a24ec3a71f42137427c91ad0cbe127442593512b0e16ba3aacb5d0e364aac4058cdb25b6518c5f38755178909e686b8d3a821f263c0878cc104f134ce22188b11c7a54346a74cc1868a08e41bf83851d063b642218ecc84f3263c1c2810f0486131c11c834b04520dfc1d382790a76304c77386331e2931de7758d108c6731dc3194c139d86140a29dd57d118a3bca13cc38504860d1411c834b06fe0e9c86b8e8304f2304c365957d118a18c401590d8821f043c4c741f788ea11cc98a80e311e9043e087834d03ee42141c2833289eb2724316447998960b7c562410f931e3ab408781f7210a0dfc1d38385070e14ec08b8479230a014c86681672aaa121c01383f51d922ab223cc1f708f20dfc1c38385021e3ab429d811709ea0a2c754950302aa428429c81728a7714ec3e483a71d551cbe8c2909308e9043e4c781f7210a3ab41bf838508f231dc39785e907d60e1c08585e707ae34cc73f8117004e13d42eb8453074e043c1088f71198246141448dbd04623f82660ccc11e260cbc145410f83ee11e4756837f070a31dc39785e9070e042c1eb8d331cfe045c84283eb004e059c78987970886043a27ad06d1d49043e9ef86b7101620243d3907509ea043a73fc3a70412150c3868e932a063da2397c479021607dc1bf83a7070a0e1c3098ca51da639fc70f8d130526266c31580e90e5d3b4e2a190309d5b11e40fb81231932184c1e2906d131e3a9631683051ca111e60fb837f070a0e1c7568ed3131e0e9c29c95530216329475284791cff461402995550d4b121c1fa44798a723c3c23c86a501ca039c73f4f0fa62a3aa473fce7f19813a961d387c91d493b4e1bf83a7070e) (ReplayFast.packedGroup 6 0x2ebc5d38b971d620f6c1f392dd270a07d4a009561021a129c25a856f21760bcc11591388827263c35f869306c62d841c8c6b70cb60f5c871802f22fd0d1e1bf83370ada1afc5ac4337870e263c1bf802b068e0cdc32e914b0f3a473492c88ae866f0dfc19b836307221e0471a439186c626321a3c37f066e0d1c3c0836319b61abc5c88b89045a28021b1c6bd0d7e2d7a1a3c37f132225fca3187f91312256c5ec8980868b560c0108ed8866f0e1c4c7837f09ba3abc6f38d2b066a0cdc5f78ca72b050cce26e8b8e864f1934623872a86231af434e84f3178d0c3e2c585bb0da90bde5e1881517a109e61fc909319f23cb44c586870ece09e47f58d15100e3a320d8c1b12bb90b8ea49857a85871234315427999d23cdc20e8f2e80cb33846e0842100c909961138e6c831318d4639413b89fa18f206ccdc524d618aa066c265053e11c406c8e4e80e73a3c669841d1d2901762808cf72875012e4d38cc2805700ac0c4802b019a01741c38385009604ec8c2805300e612fc23a9623053d07267a395a50d1104ee025802b00ba0c9c1bf83a7070a04ec03984bf131e0e141bf81a51a1209e40e48345094909e61a384a480e70e1c1bf83a7070a00ac025813b064e0224039413f8e9e3da2084c2050b1e03b61a88b9a80bb263c1bf8387070a00ac02580ed031204ec02e80cd074e3adc0d281c904720d14252942118ee00bc2398441004e042414390310a72139c47e4109818e14e409f84e7292a04244e088ca83930d3419a81ab866e06a624390d7004d04ee562847918960f8496d898f0d7e12dc75b8bf881db012c1bf80cd01da059c866810b03560e9c764903081db0d2c015832701da184455682f681db0c9c1bf83850056012c085834b03560d1c1d3898f034a129406380ed0a71017602e804b06fe0e140158327070e0e9c0c4884b230a01ce0398e7880bb0dfc1c38385005604ec0c4804b10960fe406683a700ba0b8c0d4817502e2031c6a989c11afe5a940d294ac83530e1c1c2837f074e00ac025813b03120fe406682e3109614e44c781a51a12266c6bf86810d0e05ac29d83450a2d04ee02580cd00560dfc1d3838502160d2c67283f90276059c02982e30356263c0d29351099202f4246864f1a8904ee19383850216012c015837f074e0fe40d5813b018e263c0d2cdc51d720094759413b86fe0e14025810b03560fe41a5834700560e9c29c898f01db19b4684899b0d021a1c751404b819a00ac02580ed204e1912076c04b019a048c04383d7005606246f2837f074e0e1c09d81a5069a08a414390a500621a2c3488493064e03b4034806b015a02bc6f388e70b4e19d430e8b930f4220cc487886481db03340918327005604ec1bf8387009606941a682870452021c1c2918503120f5c477845309de0e9c27288a50a0203b40b48b9304f1069618790d7131d04ee1bf80cd0246012c1c3805d09ca0c3c354405d80ba239c0b54087a842021a025c02b019a06241c2838706fe04ec09180870096141405180ad00ba14dc4b1816b214a3b42066c02b066606240d481a5097e0dfc1c28327039203341c382c324aa5852161c4bf204e1c6c1d3892b272214fc2c785930b0e249c0ce868f0722459c1fa8487292506961bf8327039200ac19981890e3606a406683a7070e08242a18e251e4a24ec41981a51dc60d8c25242799c4e36fc60f8f26839300ac19981a911de072481384e511f907261bf832700560ccc0c480cd07ae0e1c0d488ef108622bc1a68229074e13d44a290c7131506a6066802b064e0724aca81a904f24a0c17b957d068a23c20e4c2430c6506a601580cd0c220dfc1c2813baafa4a0c2d640cd80562b0c0e4832700560dfc1d38385070e1a9438d813b019a12fcad88dc526a1033638d86a5019a46141d3807316c9033638d83a7018e37140668413004a142209dc37f070e0e14015832703921a9409d81a9097e11d48c28aa083531c6c1d3849d202d04ee1bf8385064e072438d838700560ccc35283a703524614143828915760d3424e83371c4204ec6dc8f6d1fba551416192351dbd06a638d83a7035212fcad88dc51a1106a638d83a7093a3884044813b1b7224ec2e285c10352342476f8dc503b60c4209dcdb91c4204ec78e471b958a312c1f084f48d4b0e9c10485431cc2405479289fd07c2260a0e4c3330392263a199c02b064e0d2c19986338c222ab4790433386660e1c319863d9b760fd2319c333068e2d722d6c8c50a133acc4c744f596c6312c66a93df26f50cce27a8387066600ac193837f0a124334849914116aa172c2e7831f0ace14fc34795050c6a2f9c83b854da7462742284c37f069600ac957838706661c346dd810b064e0e9c284837f06960e144c782f71d72342434086870a771534145450996c62b1462585d107c24d842ed4333869600ac19384f516660cccb1983c522820bdc012910b082a13e479644f5931e00ac1a583332c660c9c1e2914120da0a4c3168631103e2a0a199c98f00560dfc1a592af064e0e141c383330e5e424c144868f0c6a13d43fa899289eb51cc40587d716c6312c107946325b62f12199c37f00560d2c1a38327074e0e1419984f50c5a18ac8408dc505161a1c68444f58d023424685866d1e8d0cce1bf8e60864f00ac1bf838505c73adc4c74279a1264e7c8a0426183c2)))) (q (q (ReplayFast.packedGroup 6 0xdfc4c7810d005619340a88285047204fc45f815304ea21d41a586d30a06562c8488fa284eb04344c7813f02a2054c015864d050a22fc13a838724b212fc39f84c3005e082445283f5034a45042a18e5909ce1df40ce8c3b127509d60a98af70055054e1a5802b10de216c62387c70c9a0a1445f8387026a16ec0a984850ab23e8c71c86fc82a304fc086802b131e22fc326837f0f8e0d341c381510c5a4204315827509ca10f413c89271cb20d8c4c244e5a102193413c831729fe009439442798d1e424c14542758c9a22fc315862d06fe3a7409a844517de167c1558927017e31243474151931e19340a886d31cb20c9c368870b074a4df431e872e82a3263c1b681511b761c3445f864d10b621bc09a82090a7a167c2ce8e9b124e1a3c264827504f104fe086802b131e22fc32686c1027e0dfc09184e50f8e0e1c1a682850a061cac3aad0910c551cae45f886f2afa16ea360c10d131e0dfc015864d0da639641d282ff261d04fe09f810d131e0dfc015864d050a1b043958af70e7f193425f84bb075e2714368473d8b4e4682395c23910de1cac2238eb28e57216c3268285117e229408b81350b3a3bc2360c64d050a1b0457b84bf0a711b0642d8538827f0434015898f0c9a0dfc360813f0c5a18ac84082ab0e360db2394d55d08921b5c05d925c8e3722fc09a84450b3e249c0e280be827f0e1c1bf802b0c9a18b487494ff234204fc34746c1870e0dfc32686c1004a0cd4316834d0c5642040b2816705160a3c7cf86870a7223ac23a885b2aba172a360c37f0f891a961988357199e0dfc8d284a68d370e848c846338a4235022eec0fd22d116ee11c86e71d2222922a6c6e904be520c11344f3929a16446a044b582fa1aa401290b6894f0d6c940828a82fb009c9c0862b0c621994158410d821a0cc40be84a704ce018c354884f0246435c27244a786fe12d411484f3094e05f425a84f30452153219bcde709ba3abc0138781066e34ccabe45ad97fa0e422c3c565004e1aa427d94208adf34f49c088c8896b04340be8ccf024612d419891cd153a1adc40587ef25b61afc4cf44b586fe12d22b6c4e50d5115961f49381012512d62b284f3096a08a425345098a1217722b2c4f3096a08a40be854d8f0215322a8d20106b20e8c0ce454daac22f8466d853b8d5e1ab462a44f3821a13cc0be45098fb6204423c86b689eb11e466d44f3866234aa25ac10d02fa0e1c1988ccf0216048c25a44b78d52213c12f8874896b34ac25a91050d6e1a4c23c86c11216222439e8643124223944369609122912d640587ef0d7a1afc4ca417d870e05f2253d56117c2336c24ec6ad139911e635686af1365063e2b2818e86231a54862417d821a0cc40be831104ce0d6c031835703d20a841bf94a7104a0ea6479862c86230dfc0be83a90622117e5f38391a5b61532188c17d075204341c892db0d5a27420bec3a9021a0cc40be826706b6018c32e835703d218245cc811e82fb0dfc1d4810d02fa0c4440591050d6e273434a86930d2e43141148ccf021624244d54133994604ca209c6b719b6204434d86bf016a1f842f98bcc87530dfc1d44401893e1e5a1d4c10d066210041d4826706ae0d6c03191090542529c0f488f30756182405e87dc875310041d48be7021a1b0496d8cdb0ef2104c34c8a9d0d5a051c6908bf914560e3485143a9880204341d48421953a0e4635b880b25b61fbc1f386bf17e62f4c1c888151789100608683310802099c031865d221246b220ec02f08d9100620e817d0826043488286b70d2a1a4c34b84010d5e0c4437287f90fb21ea421082290bba2b4c39f8c548843333c08584f3185223fc5dd441d82fa0434188880a8827043419883111016441435b86950d261a5c37286c10fb21ea439e83db02160d3411485dd18f231fc1168a2687b713cc50d8c2f179a582461943118fae1e9c3f7869b0d7e2f842ee8823062105f6086817d07b604341f3880b220a1adc5fa86950d2e1abc37286c10fb21ea43b48413045217745f68c7f15a61e5463e4413999e042c63584f318510f9e3eb87ef0d361afc35d8b810bba2f3c114881701690f6e0868c6b06930f6c88286b70d2a1a4c35786e518aa30a43ec85dd10460d221edc80b10221fbc37686bf0d260bdc1c88bf1158206249fd42f790161fbc1ed86930d7e0bdc5f843db90161fbc35f88130fa60cc41ed80b502160d341148de9177a2fa472e8a0e87b72f245068e5d17710ea6690829704c654dc9998dd4868f074c4a6858b08f60e84400884082fb0cc44a6858b08f637d442086e9254a08e4aa1410d86fe0e1c015898f021a05f41a3890b06660db61b18e34868f00ac4c7810d02fa0d1c1b68e5719b50db6086802b131e05f41a38cdb05be4f921a3c98f00561afc1b1830f0c260fe4654836d17960f745de4337a1ae19120bec65d0da21b4c11591dd0b2e18241d290c105fe1ca2086c387066e263c1bf802b021a19741a3881b0f72263c66d8697075218ac639842b02fa0b7c5028b9f045a2ea20becb7916b627fc0be855087530ea45b68a05173e346c5be43a999b61a5437287d907720ea42ed4347821a00ac4c7865d06fe0cdc35f836318e62d62115d081138d04361bf833700560d1c209898f1c6a1d8c3f786e519b61dfc3e787a90d2e1ab49f2900108be281c5d08ab911aa) (q (ReplayFast.packedGroup 6 0x4fc77f8ec51ebe362c6758e5f1ec616cc0d3826e827f05541188f09027e33ea0aacd79027e32f20a8c98f00c630e406690d702760fac4578d25022e090c64c802b02a20554639836c82ab263c0aa844302190556331866519ca435c318906d0352029c029815501dd06a614f80bf08661332077c0ef02e505464c78063019a090c64c802b0a720c3c1b6413f956e00b437d413b80c6263c86b8c39019a0fac4578243193238441a640cd86fe0332086d213246103360318243131e30e486b82ef00c6090c4c78c3900564fa486d8e6d118a0ac4332862a810f1a9c76b4063821a021c30780630c96452c041802b04ce5882043c37f027e0cc404391cd021a04fc0a881a9010e03341c3902706622f041428261027636eca838c70819b0e1c04381a9027e03342a186fd050b09846dd85dd024d09861988889199e52044524239863e0a7a066c087027e0a5c12f845f027e0cc40a881a9010e0a5ca83810d2ba2075c98b84a50dfa098c6ad846c810f04340d4813f04720e1c0a8849d097e409c322854d05c60984043813b07b62aea043c13f070e043425f81510a9a0b8c8138645199e021c114828507ae033431a84610cea1c249c88bad153a555c6418c8114de31622a6d0270c8a0e1c198894d2c522b44493825f1992153413d8cce893b06a409f8239093a15042b6458784be533a2b6c38706622b442c0825f0a9a333c280827b10ea4134424840310a5153608e8586893b08e40d4812302a204fc0438387066215b43548d2b00d2019c05888e709ee45946f784a110d221948708866890b120c3d743e7929a231a171c31f05c50f6e8b380db05c509de81384bf1c062534b1484a508da02fc9c082050a4e114211cc13f02a208e41f3880a84731adc88286970d5e316c61490cf18a906a60a881a904ee08e43c085ac84ef06a411c878102a20e1c28d8be504ee08a42f04277827e06a411c878102a20e1c667810b0a362f944858cdb093a208466d83b90e761ab45df8a17181e582460a423982a204fc19881a9047234ac5f284f4847304fc0d481510662048c6678d2b0ada2f941148cdb0d2a1abc8628906835304fc1ed815104ee2ff40d482290bc208e422f43db82a2108413bc3870a9a054409f83db021a06a4114808914221214ae88337052e00c413b8145069605ac6bf86908bc3336c34a86ad218a27322a6c387027e0f6c19881a904f605441148c6b17ca4424242ccdb15f212721edc38707b606a40a88089142208a466d86950d5e1ab48628c5487b70e1c09f833102a206a413d8ad1021a160414383db045212142a686af0d5a051c6148c09264e31522a6cbe519b512161fc853904fa3b940858d7f02e90f6e198858107f2309429c8ee509421a04368856707ce1f3c40585b50d6e44143578c50835306a409f815107b61a9412f85ad08bf0cc469082a10131108654e888287b706a454e81a902a2220a0d4c13f199e042c1c38151021a06a4ae88c6b1c2209f419bc5910a6a51e213ecbe503f3208466d873b0f5a1a5c35683da835304fc66783871c22043409f833102a2333c1c381f903520d6c0ac828e835304fc667811706620e1c0a8810d03f258cc3b68e0304be3c2c0d4894d184a58a419b80be835358cca47827d035107e6708858107f207e41ad84a702b6056434381ca83f316041fc8e03050206a44a68c2503f2068419bc01f260907e60ad835903f215342df86d083f31214367871a835314e40e5854d1afe1b4c1aa817282a30dfc22f813f0e160cdc22f8239084206a408e815108be08a40fc823908423b0c0868337010e0f5c2808541097e0a1432882b1016e2a7435b880b10121f5c83a85e1139e26c44cc8c5d13751436286835c866f0dfc22f82390e560cdc086472b827e117c395870b84720cc4745433786961c2a0fcc45f04720544086813f070e07e43b4837f0246021c19b877d037206a23bec27704f61a448488eb28ed307e40a8813f08be04341bf82390ed21bf40dc86c08ef30d4431647698c7a098c13b827b00620d2c66486910dfa14e46ad814102e107e609f81510c7a117c11c810d03f20dfc091870b982655f475a41f988be0d2c0fc45bb8dce3b6a0fcc151153a04fc22f810d06fe1c2c328876919360e1c11c90d70dce09e40fc85ba8ed30dfc22f810d0e1604fc0a8827704f600c434881a507f23cb43278a9d0f1614e40b584c502820d443b3c8ed19b51c2e316810d027e117c1bf8467070e054454e823900d643a41ae813d0b76326a233c27704f61a2a22fc13f08ce1c2c198837f02a2541c22f46a586620e1c1ad91b90d491cbe341862c8e570dfc210c15108422f9c54e8cda8e371a3c13f8688884304fc1c3837f02a21082385c13f02a218f423346fd803e0fd4a1046c1890e009a31ec3311a420a5c150825f0131119e0a8837f027e0cc4233454d8d02001c1494467953a119c64d44e5a88a16bc4468c84890b378c2e54467a1ae153213cd3332a6e157a13ac027088e18c20a9c62d00d63fa40134151821a04fc1bf8e0302a23ccc9874151821a22fc09f837f0662333c1c38151096e0ebc1d1864d0da222fc701870d05623e8c24b80bf124e15ec34785431ab6119c6ca832712be25944ae84791029054666783af117e1934701837f0662048c08b862d02fa4204ac586fd004a442438d84ec827f) (ReplayFast.packedGroup 6 0x15041c2877d0e0e02041988005086a1d1c0e99119299d1d1e3a387070efa001421a943501021c243a084ec8e8f1dfc040894d0e0e1df40028435033250d43a387090662022461284ed09ee160402d80cd0f1730ec49b477f8e1200143be8707286a10d437f80810efe1d0405b84ec8eff0204198877f1a5628223bfc7070efa001437f94351c251d1e38387090e8e14fa3bec7090e0e02044a6811f0edb08fc3a54769a1ae17723a5c331000a2b4406482708e8f0204198800509c2185c30c823f1c0609c4a674741929a13dca10861700b62a8439fc5bf11520e8436a473d841225444a38f031e1a0af478b454d88ae153239dc72b0b4e0c8405888e28e57029c9eb472384121c764a88f508e373654a9f8a35146e21646e1470b87b614fa384d4bb01011c1e66780808dff0e1437f4701aac2250237fc37f01021bee198908115a11bd61b485550ffd0f06ac583c12b1d1bce30c83959e5a0e54697408186fe0202352c68101d6231a32bc65d235918beab9862e8c8b105429c8645213201da322c5391bbd18beb54862e8c7b354c85945e1938e562c4df45dd8cca198c05f45bb950e2a3453d8ec1151102061c380808a4319742d987ff213e182228fc00514e102062908081000a263c32e85b30c1218b428f82ff1cb20e9228fc40d0cba452c4df851f11f916ce32e95790c5914860028a5f0d7e1b94406910514d902061c280808843379c5a68d2a810302044c7436da8962a4a040c79d01010cd6002861a835718645b44081870a263c04083350356263c1b680810f8e123c210436d81020de41b643db9aaa318205aca7719b502ce35f86bb016a2f3a040c3db01660202283c86f0b4502ce002810b14ca298c52f86bf01650f6e040812307b510ce54889db152e29f45c68a7481030d3404080050865129e0028506886708a42478ff914d50736924925502e902061a68081039a129c4c7864d086631cc2d144a7839a0d3411f898f117e4c3c36582b10bc658620e6c34d039a263c253836c839b073404083db000a16ec29c8d650a4216ca2ddc1cd1b0614b66c0892e8843001435b88110dda29fc518906f14e107361a680050c32263c6e68c6529ca0732040c081084214b44c7442188420db4187898e8843023c1b64081869a0f6c2dd85dd097e409c210858b0aae149c2af95fb040a020404d84750bc646ca210c421131d17762ee885b131d177657b898e8b77263c00283db16ee0d346e6836d061e14822d9c7070ac615842cf95848b5b1d3c3c645a38c9a18b431585a3088a02a426495148b473ccca6f82b08adb27644f189df17b2274a2a6c6170c9a50b434494f3235e03a4a7a873c8a5b001430b87448a4318646c84507a86e24ba253c4431b9900b6016862c839b384caae81cd263e1b5a24ed4e52869117e002861888672bdc210c73f261e545479943db800a252a1e8d0e90da50bbe32e815285c337d423d847f0cba3092166c65d24da18241e884ec845708acae342bf80ca0edc155cd051bf633fa14ec8a908e10a1632688bf1ab62e6a137c14f06b509862cf819328c9097608685e88487120c2c581650b9617a4232884119161582119c8a928b506ee30985411ea106a61838278834f12ac56541558662533a0a8ce93017a39ea09fc25f04c63a4a047c08f090504ee4a69629124e02fc26285828273126436841378b76009a087c6310c561994799408f8b16023a07cc3592cde1b52077ce13079618c2047c08f13cd00066b6959b000103366878504811f170409b407983764d942e74063a692172a021c19d03ca079c36a402d976a157a002c385000900ae013865701ee14a2002c0631d76010c015800506fe00b431e8420805b018c1218005199e00b464c8387024e03f4a5d404380c6090c02185e880c3045c013404380c6090c672806304860014667802b005a0dfc19885250086045c1f58c99070e018435484ed068e4214aa1802680c3090c6678117052e097c01390c90c4a4212021c243199e3264019c3871c2100b603182430bd2001419880632426090c6678b5d07e100ae0318243000a333c198838706fe435c61c8ce5005632641f586a91c224cbc360825f2212129c11384ed021e0b3407490fe80570cc41218ccf053230e2002c37f070e0012014cd871b62330c6ce88071ac50016031898f21ae30e406683eb115e090c64c845301b233942f3861d0056175c09d8d25022e1b0410881510ec61aa43f280f9005a04e4002805302b20a0429682650b460aac05f4005931e1d8c86b86c10422114c06c85e70c3a175c021906d04ba09fc316863108ca11a40029137028603ac12c40058a0e14b40b992a104aa03040308005006600a467940339b1e0ec46c64005800a1d1c3a5917d0e02392c04782c1006601e2047cdaf197e107c6d5406180c23d641d88f5a80c300143a387490e3a1bd40308231239233ea030cd6911ae3562021cce504ca0a2c1558ea901de1484335402d8a0e1b0c29a90af23a6059c289866b1d524c548c1828b20da04fc0168043005233346768cef19ae33d47bb82e100c100a63a0802923921bcc37a871d0dfe01e439182bf11ae3b1a021cd8d1b26359c6cb8d571eee0b84b18402d800a1d1c3a5917d00861c04160803300f2023c14e4005846600140168cba808745f43e08e4b1b5e36cc0218d7a827f))) (q (ReplayFast.packedGroup 6 0x1854198849d06460d5c1d08f331c3206e40cc8e6b0bba384c31786cf01f200bc0e683be805f18541ad8d1902c213dc55082e7005e30ec4ed89df21c2277207cc5372b3d02ce002808100860cc46678385093a06e46e8823f16d6028c0588f0b0996186402c8f291b0210ba021c04301f23842021c3850e0e02cc00291ff0102010c19880050d521c1c41c88c28167047400280b3045238da059c043023a02cc04083311bd638440348067014602b4103819f0a86188a0cfc08100860cc417484f2823b1c1c07c811c829f3654a9f412784364464a4486d2823b0204021833106b6052409340f9808602ce22a808080870dfc021834b008602cc70840cd8ca61f2c51640b3810202cc70180430662001408e80cd19320e143f680f921020e8c0bd814f033e4744695873a833f0e1404083310aca380c00286df04e2153427c84dd09f6007439d93411ab61e0c8c28d48829f0e1404083310aca0014813802704d6442c3a08d2b261e1eba066c043023a02040598e0306620014066856f033e47448878653112a4d742b383a3029e09ac9668bef2192019c05185a7070a0c8434783f30b7e13fc6ca84d10ed9067e0218081066202cc066856f023a380c002814f04e20074012910b09f213ec1c28089033e08240dd83a30e761b4402d83950d061a920ddc33101f1067e7018005129a58a402d8d4110b235220a7c0810662010c08e94ce81fb1e2c35440cd9a560e1457b40b380860d2c0408043019a03f4198814f021600140598cdb02ab1a5c3578909150d053e6dd87c9260903f61c2814f019a00141918089210203f429e8d95128d03f6040833101fa053c84089c7008603346dd8c252609053e1c28081008603343868331000a0c8c0a781550a7a1cf20a7c2b121d2053a0aac94d04dd053e0cf835e81fb020402180cd0e1a0cc400280fd04e2531c05c814f06b103f6021800501020cc40aa80fd01ee1b7a0aac155010103361c280cc835701ac03380a3015e0ca20cfc0b9029d03360408331000a033463380810662010c0d58895033e34ac0dd82d70e1213ec4a7942117dd06ee04081ab0df6271a0cfc0810662010c0d58895019a001438484dd0376067c1358ad0833f00140cf8bee85af420c15a912108d602e468041bb8c361cd20d5c0cd05ae082400289510375033604080cd0086047419883db112a1aa426e84fb0356107443c88471076215441b884d1b42211220ec04301020cc435484fb0bd10f6eae78c992c22399a16bc0cd000a02040218331090625346a0859500b60b5c388861b1e5a192435442d78086020419880cd09061aa4324834b0bd106ae86b88790bd1067e4668cdb0d5e21ea08fc00524f903360408331008613e435440a580ce0024a9f404386fe0e14021404d85ae01f447140438a96033437f808106620014021930f090a01348e8910f0e960e8c1358707093655ac3058248809b02040218e03066200143bf4043800a0334021804d0c361c8a026c7090a96010c38380a5009a010c37f87090a96271c1ed80810e0e0824066833117ca047c0118107033e37bc8b3802f015611443888efb0bc611b20cfd44b1279047e37f87090a9601344e383db01020cc4276810d0db61074239854a809b010c1048005019a013430a871c809b010c2a58709000a39dc02680a5a10a155a026c7090a96010c08f80cd0dfe067c0d58107014a459c05480ab0e560132052c0051cee0c8c05285e3077d06ae3a3800503551e5605c83a313f5067e0028e77047e02041988da915a1047e04080050646152c06687090dfe0cc426e84e10a0a067c1f7805b0c2e16041df92431e51010e2a580cd0e121bfc0408483129a35042ca811f138e1cc4b2e87950e1203342a58081090625346a085950dfe047c4e387312cba1e8402180050662141402d861b0e223ca458585c30c4622a23d0c3db0f2b1c043a3c01b003e13b2380c8a9053a1d842e7411f819a120c3848005023e1c043a3411f81022534066854b1a82165419894150e12047c2418043000a1bfc28287010c2e016c7948b0b2122170c3188e0b0742188c14e454b870a152a3a5c65323a22b5c304454b8102152c6678331000a319a2a5c74b000a152c32988db0c161f2a2a5c74b0a961e540028081019a0cc4263805b07fe0cc456885e50bfa072a3cac70901121374270819f09be02042a58209019a333c31188788a971bfc384874b138e02044a680cd09062f942688d410ace206c66d87b90d5e051c4d1854a8e9703340408331000a1d2c3ca8615196613d23cace030eff1dfc383478b844e21d21dfd0091c863f5c77c83bf1bb91dfe7188ad08e971c240408331000a1c1c11f8ad10e96446408180f88efb1b3c347476d93a628cc41a8a3a8e8f1c1c385d43519c51c06040894d023e001430c876d0bcd03362a083850e8e1c1c384870b019a14fc00294350dfe137427b89c718e2186c8ff93c0819b1c1c002870b086a50d43a387090dfe020406684ed138e3092066c707011202044a680050e1610d40cc87090e8e1d34114833109ee016c38880cd23a217043c540cd8c36033461d87008e171d1c37f89c70e161c2438387470e9a2acc3be853f000a137c27b84e11bae104402d80a31ce11df60408747000a2acc191874d129a1c1c19890d50bc614fc3888e730146258c26582be8e8f) (q (ReplayFast.packedGroup 6 0x3464b1483571c3201040318f050ef9025e040804300de001401785d71c5a14dca8585050bc61a2c31a887f124a29bc43d406f805e02040218e03066238640028ccf024601bc04b8fd104e20ca400e94df049626e42838d5b0a7205ec8c2968702a905ee0218081199e048c29c8005005e3f440e6817b02ae1b4c3418f68839b010c0408ccf024614e40178e03000a05cc8c690ed02ab36543478635029f29045218a6f1471025e0408ccf022e048c198800506b6056c0a785070a4a025c11386e8829f0204198825c812f019ca85814e80df010c0408ccf024600bc701800500de09c4194824329bd01be0408043066238646678123005e380c002835b02b6055c0d08c2b00f21724035806d2a160ffc38d402f870a010c017806f01020a5c1358005012e09240408331005e010c0378297012e00140a280b504d6222466780610146239c95c80810662222414b826b199e018405181172192051405a800502ce23ac30d84cd0cda10ba04bc081066200bc021806f052e42044e38145016a1e04354809709a2138c01888c317ca239c0b5810b1212218c480822d11f502d68ee85910a6a32da04bc29704d60cc44448781199e179c03085fb0bd2477484283fe80df0e140378005012e02d48ff4127845229dc66d831106d9025e0408331005e049c04b8ab50d51049e002861b016b0204021802f00de025c05a82e106620014354823f09a2155c27582ef0a72028c46688e700b205d408581f8816b0014091886b084224ba04bc38500de0d2c093806f012e00c4017808100860cc400280b50d5217fc0aa870b012e00bc0408331008601bc01880b50d52049c2ff865d02aa2f9426880050bca0f5c8008be519b61abc5434155800a138426f9663000a21e42f28b6b1b0208ca093c06f012e00c401780430bf60d2c05ac6d30da205ec0b8816b0b8218f204bc097069601ba04bc0810662010c0dc80b5000a01bc04b8127286a48c2093c10d0bc902d6002806f093a00bc9e0809781020cc405a82bd000a186c01780810662010c1ad8357037202d4166806f000a38640ce8879021a1b6c04b86090cce049c29c81cd08e6131c5f288050dda072c10a8def0ad9049e36786351816172c2508be5024d02d6040804306620014191806f016a007405180b1133a178c5b5871100b214142658d19057d02d60028081008601bc24e8dd10c350296863836c80df00bc0408005070a0c8c05a815504d6420403780a5170d01be0408043070a0cc40178ccf0246045c037833483f3242466d86af11f105560408043070a333c198800506ae0d6c0ad815503f2019c6ca887283f30cc4a5d82270dcd055689086f5078102d60408331008600bc6678123022e386405a826b04da07e415e8061021a025c3008667017e01dc040804302aa53ec66742bd8e8e1aa20fcc0430102333c0918155070a02d48408331005e045c08580050bf61aa44e3810d0da20bac26885670e56459c2398be510361ee448485ba82ab02040218385016a4204198802f199e048c08b806f000a0c8c19a80a5008600bc0408ccf02460cc408b838500de02d419a874d04da386425a80bf021a2f9438886010c6a055403bcee100ed05560b382e7024f0d1c66d40b581020cc4021802f199e048c08b800502160d5c1ad82cd17ca055405a406f8d5209742f486f507fe0b842929085129e1ba2017c0810662010c002802f0f020a5c0a28a032a323f4436f8ccf09c60e14085812703f218541918f8320123f5c15e8a33146e01bc51d41f9805e020400283310086051436f84e30f02280c00e951917760a5c667810b04a2144c368863503f21a4c20941278c32092a017c005005e049c00282e9005e02041988043199e048c1c283290692120c17b8b4705ae1294379918503ed0bde17480430102333c1988123005e0ca41a48483000a3f4435484d105ed0d260408043005e0ca4667812304a20efc29c42f7800a0e14191810b0c2a0224004834905ee28448828909158d0efe0b2810b08f6149c31a84a108261a4c1a3c8dd187d0ca66678123000a0ca40bd86d329121ce488543298662001437c86df0e72531a174c02f01020cc40218e19000a0ba488c823f1c621be4a4480af017a04f436c88790d8e13a435442e9800a39da16bc0af04d201820bec6af1c3900be040833100860d6c017815702b600141c2832308be40241db8f50805f020419880431c3206e40cc835706b600146678385005e05f430a943505ae0ba41fa864485d350d4191847b068e0f64241830f1bea5aa4605816101120fdc61d86dd13c61c5c7f642d7800a010c0408385199e05f4a1a802f037209be276811e8377019c1df417d810206ec198804303720e14667823f0166001437488cd02f908ce05880a300b21a820ddc0810662010c0dc802f021a001430c8040833f2f940beccdb0d5e1ab454a4041999e08fc00280408167435c0be402f81020cc469580050166185404080430662333c1c2849d06460d5c1d08f331c3206e40cc835b023e00bc07c81bb0da23a6c39585a722ce12440cf41bb8102010c00283311c320d5c1d08ccf070a02cc017811f0c2a12741918f33037206641ad96a90cde02ac2499167033f0efc08ec16109ee10ba07cc99d003a230429b94370c3e0734119402f8086020466780b3000a267400e8385023e) (ReplayFast.packedGroup 6 0xbde2f385e901ae02941c185a285df2c5458283dd2a41068640886ed10161e6c0d042eba8c62bba174c071163a27e45868e4916810b9e3f792db0d763082166c7a70f361fbc96d869d09e22b2450e8acd180506ee45081ba84df131c35e86bf195e14545ef4265991a32ac20f8cae805b02cc0168a468187110c63980d30f2e127c05d8840805b263c2f4802d2aa60fac06183ef07ae435c059826f036b110c05b82a7004e1b9cb49856282ab1ff48e4408f854e0744318865f089100b605987bf01860e04166802d131e179c2f480b327d2436c1a19507011e17e430685b308b5023e166802d0bd24fa405990db0686541c06180b3011e1f54523408f805a02cc166808f0a72131c5728ae915b20554570402d8186263c2f382cd005a137430689c70cba16cc3548657054e054c0829296805b02cc52380b3131e17a41eb8ce501860b3401683810a3606d2016cce509ba179c86b83790b1655c42a7802d088a4a9417382dd04fe27ac0c9826485cf3e142c28526859b263c2f382cd0c1a148216bc64d0e5218aa166c0b301860e0457283632745030e2f380b30186183452342bd83fa08141a840c38bce030c30880b3148d09f63439503193d0296308864d014909de13a88c50dce1c9a061c0c3016617a41eb8ae515b644149d1880b0d3a48ca061c0c30166263c2f490d707da090e450838a838b110c63987970ce6124c14f40c3818602cc3df419f89e24b6c06640c3833e263c2f483d70166030c13b8e7712ce09bc121844318e602dc238866320da0cbc0e284cc84ef030c0cf80b30bd20f5c13b81b5891e06d213bc6a909c609be5728adb15be092e9259104848717a48c2872108d20a2c836863084671af458940c3846602cc0cf85e90906030a119c5e9033e0f5c05982330a6a259a119c48f0d6e202c3d38adb03f3391c3f740418bd24fa486d80410cca0ac4736419f8166067c3df41bb8d5234ac7618e7b055e02f4728419f8bd232641eb80b3239a123c0cf81b58d6e202c408879b0dda263c5708ae915b206863f98407029f10ac0a7419f82b2263c2f483ed1932435c0cf84831c260abc69d419f816614dc4b3415981660e2a0aac4ad195e4e8a0a7c6350c5502ce1c280b2819b310c56489a1180502ce1c3802f000a01bc19880cd26ba0c8c0598ccf06fe17a43549213028e018415086f902b6055c7b4414784d6253c1ad9475024f050441240b380de02cc7088cce823b151ca4b805881f353cc34740cd8bd20f5c03780b325b60cc40178005151e2a94882880b0f4e493c86e8a9f2a0e2a62059c5e900de32641988299199d029631580770d1e53cc3cc4081805e00144ab40778d021d52037c02f000a4b6c5394043a5da4372020c62d0c560ac405e8798805f0e1c1bf8081008600bc020806f070a0a5c1358331111206f4a2495d10f0200148ff8653037a0014667807700c1025e2618cca80df00140408043005e01043c082971406546419881450dbe333c00e8fd1261e138c5dd810b04f901061c2802f0082194c02181bd010200140379435012e26e420892c50491025e002802f008601048e880811c060cc470c873b005e01040028043037a01bca1a80811c063ccca6c843504de380c1988e19000a03e2037c02f0082194c02181bd01020cc40028ccf024601bc4dc82e10e224b145c380778146542c37e94ea80df00bc0218041037a02041988005019a01bc66781231c32380c8e8873b04ee159c35484d1000a2f9466d86af028e055441a8a7480df06d42fe874a80830e1403b8041000a049c040802f00de0cc408e407781020cc4017806f137250540208e030086386400280a50166483404b861700ed02ce0408043066200bc0378ccf014a26e4a0a8041000a0d6c0ac80b2823b193409a862b0aaa1aa2052c081008600bc0378ccf066238646e994fb1372162c42d848308ee05949c8406f80820204198800500de10d4a1a9231023a010c017804100de02040028e031e66048c987850507ae2f9411480a4823b010c017804100de067c0408331000a380c718835b286a10d470c819d0e761b4431a864d28325aa435484ed09ee185c08e814f034250846ad41a197ca0224a258432833f0014a1a84350102380c1988e19033e30ac57b86a909da03e609180f8833f02041988005286a10d429b923080df0104040802f1c060cc40218e19000a333c194835b02b60564037873b0f065054059c0970c2e3cb204bc0810662010c0208ccf02461292037c1230102380c1988e19000a068430b84a5003e0e52020c081008600bc7018331000a01bc718835703720104059819f069602040218331047e1ba447380052a1601b40178e190332380c7998097284221040ba86cf0845025e11f8081066200142f1809711e1067e040833106b6056c296853881670204198802f00de08fc02180051c0638c40dc80b3000a067a04bd50b03750106037834b01020cc401780431c06386404b80410342120c15e40418102010c198802f2c5238640028e0300de38c40dc8199047e02cc68c80410b1605ee9c884768083010c0408331000a00bc701806f1c620d6c68c80972c5204bc11f81b91c320664059810d0082542c3d1937910f24ea423985cb089a159c268817a839b0f74875417b80c610cc51c4155943e28848458a1480c71abc49640418662))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc06c80ef072a03e447b83390736582c9568359085e2442077c0b3072a0efa06cc0d905ae02cc024802d21ae17a421183ed01f2229c35b880b037634ac35480ef09ee21d4157826f0fdd06ee06c82d7016600b4024842301f21adc40987d310221e442f483ed07ae435c0dd8cdb25b61afc1a482a685af012401680b3072214dc16b844d05ae03640168421129a30941804421805a02cc16b804907220efe07c82eba57a336a16bc04921ae17a41f68df3005a229c2f380d90c3202cc0f9834707150366024802d01660e5407c82eb01b20b5c48d43b3a896293a16bcde7084210d42f4419f97fa067a06cc2eb01660124016839501b203e486b85e919ca0fb44538d2b0766380c16b43b394a61adc4049075149e297402286cd07664cf2175c0b3009200b41ca82eb023a00b41df804885d700b419c804921ae17a41f682eb05de0abc7618933004e0dd490042eba1ae10ba06cc02d00920e54059853705d60364226c9f1033d036606c838a85d702cc0168049072a17a41df83ed023a0bac2f3442f867210ba180c33907361b4c70589fb027a0c042a4443587da10ce27b88e087330ce4b05839b26b21b4c1cc849f0b4e10be26e93c90dd1108e86b84230bd110766e7892f126615021dfc3391a550e56299841c87233ef412d434784be1dea153cc0d18a63f9c51240d98bd20fb486b8df30a6e0a9c06c82ef00f24572177c6311b4e18b2175d0d71be614dc157862d0d020af42e742658fd629620fcc1f912090126059826501f201241c082ef0d6e0bac40542ef8166099407c85e907ae1adc40581f98f4e07e2132c00f009103662f3862d0d060b72043c1450b36138c06c852e8093012404380b302da1aec4bc416d99b61ab44bb415187ce4772024c049010e02cc016815102da09943b582e981f20b9e66d82cd8d7601c2132d3dd10421eb466d86ad05d227d411682ee82db30940b6811c833f03e466d416d8c4a1644611845c82a3021c0598ce5149a296435d85e907ae2a6a08ec91b01f31abc3568b268093021c02480f925b6047434986ad183a28ac61e8d1b18f5047635b819f19b6202c1668c8681f317a405983d719ca0542024c087016600b407c8265028a012463a8cdb0d561ab45a840f98bd202cc0168087023a03e467283d7008503e60a285350bce17a467280d1072a03e40b6845d0d8a1d3c2c794c484cb10d454e819f8d6e202c66d82e707ba310208ec5e9010e00b41eb811d086a247c19c8bfd19b61fbc37292db0d2e1fe43d484f1019905465268a5d0d722a6a08ecce507ae02cc021808702a2016484c80e129260474346415182a24fa405980d1005a0fdca3b89c104e1054686d93e907ae00b40a88435028a14d481d83be82fb051429a817082a302cc1eb8087005a339407c80430a6a1174add86f702a103e684e85a924d603e20a8c5352b761a9c9f586e10715021e0598151010e150c2f480d902fa04b41048089005a067c27a8c9d192655d464b419f8bd24a7c020833907fd05f605980870bd20f5c0be8347101620443d386ed033e1a741c8417d8166021c6728948810f00b4059808704ca05f21e0d0d705621ba407742c3a3ee1c94315426587360e2a0bec08702a217a41eb85e7005a02cc06c93e902fa339421a814504ca1a9c19c852f2b1647dc3164265828a4424a83827f050239ec6a983c082fb435c6d48043028a442435383390a5e562ca53888d0c5904fe31587250db1021e0a8813f005a0ebc2f483d70bce03649f490db098e0b0c29c817d010e0ffa0bec619005a0ce495686a9050213441328cdb200205f2161d477123e0ce466e859b008104fe2f485e7005a0b0c1eb8619027e0ce448f8434858717a41eb80b319ca537c6d4804328ee00b20a8c0b302a20e2c161842f19ca00b41cd83390bd20f5c35484d1068e202c40887a70dda067a217c0b312910b0e0a885e9016603441eb85e7005a0e6c1618ce5086a0c8ea9285350502565a161c02d0bd24fa419c8e8b02a20e6c21741518bd202cc219894919ca0b0c19190db27d20f5c749815101720664a828434858702cc0168433129233942f490db06720b0c40c844c85870f5c21a83392a0e1aa473d89a907b2124c1614433816610cc1c5413f827e51dc21a4433805a0ce42f490db07ae10cc672891f086a11360e9825c886b2a7435b88110dda202c3d3819f0d3a336a219c5e70c320ebc01683390bd24fa46d493eb085f17a41eb80b300872934527804314b9108e1f68642884357746c18dcf0796232220ec4db10a22ca4a60841387da13fa208c35f1c01101e997812a87ef05d4b12816a854b0a9468e43db8c1a568a1ecc5cb0a26173a1afc33b129d0ade73e80270d4e103429742b5a242439c15b82b521062bec11280bd258a0d7c29181b284b741f426d853104b645a409243c182d60a2c1a78298877f52bcadd4395a13204721b6c28102e10d2e5ee834997f22f148348bea868f340c8828b508647074c0204311ab0e0662016c02d071200b45308311016617a41eb8a4715b22b846728ae92aa606849b44311805a2984188802d0166435c2f48a4712ce011c9f490db07060c8c1a1c0410b1614aa19ac8110dda202c3d38abf03422f2486e8bd6865f00f459b432997a243745ed43238bd20e0caa98f1a862300b41c48a610bce17a406b885b0149) (q (ReplayFast.packedGroup 6 0x15b611b8179126604f40b5835d138251b2168ce8907d2110416884728acb19347fe83af0da207b46ad454d9c060a2c2a5805311c5152e1d18c848a930eac81d452f8c761ae4297453d8d7e0e0c576452f8ff60ec488a450787364ab207ac06b01e912b6010833b0b0d07ee35c86bd1671026e072809a81db07ec10181bf08e201b421e80ec880310043154129890e1e744e384db1f4222ec32e85e10a3204a222bd50905310e7626e859d1eb90d1624693188273095409c433f888606342b041f596ce373a07ec4610a5e4b6c29284ad01fa0e040178ae1131e129456e86af0d6e204c3e981f509ba115c4588ae90ace44320facadd15be55b40fa89e481fb4b6c292802f08c20d141ce8ae90a5e259c4c795610452223c07e8add27b6512c35b89970d7a20441eb850681fb136c64482af067e442c07e439d805e291c4c788bf010613cc1ce8adf0d7a38d21a2d2db0a4a00bc297896708c2263c1a283632746512c5728add21ae271c26d8fa11911141e56f86ed0a0d14be96d8525005e14b60d78ada8a57545412a44ad88c2263c96d8525061e00bc56f896721ae2eec2568adc8a4b29cc0028aea8a471774afa4521888657721a2c34508c1042625f892b271e0784084451fa04e24ac9c785ad057a0e2c30784fa8a3714dc2e745158a3e2ba20c4c1890fe9141e87184a1031219ea27dc4bf268a4e2a27cc4bf0c964bd4a6c44f7897e110c23882d3016d0e7632683af2ba239641ce828489e7193463944ef8c6a18821a2c4dd08860d12276cb1f25de2cb2275c08d0fdd053eadc814f22e113861eb8ae688c301bc21ac2292ac106de941824c80df00b403781b7086a00145404435805a01bc58381b788c210d40178005036e01bc0168ccf12a62a4c551810b13de558c545446188c210d60db806f005a13ac2708b2516763434357944b267a10d496d86bf0d76159c5a48b4b15ea01c4326932a89d700b403784e1036e2c9435784cfa5b6336c35e86bf16962cc45fd8af4836f06dc017800500de00b41bf8aa3186a4b62230c005005a01bc53541b780de00b423084cf13e62cec68684e112ea14cc4288567095206dc2dc8d7f195d1386016806f15c51186267806f005a2b8c2308974899f00b403784b783662c5a25ac25f22111296007838a893b19348ee406f80de11ae1dc845d805e001496d8a8480df01bc1dc845d08d612744f48b05160207d4357933d0d6e159c2b4880b10262c0c39b87d309ba153c48985bd021612bc2818b0d07961e0c09a844a893b27a45878b05160207d4608406f877201bc24e896b0a66225c52585451f7912761dc81af15fd11761dc896b093a14dc22e84a509062c0458184ad8d5e4e72252c3b925b62c3a24ec45d090b0ee4235caff08462c0222ec3b912d601bc0168461077201bc4b58535028a3254525846b0b2211742948c2320f60cda235caff161e2c0c5678d028027004c68142fb8742098c36982fb0515118e4a685dd0da21b4c2ca8d1688c3323c594445f8cba099c8d6445b929a193445f8e030ee61b42037c45b00de291a22dc00507722b6222ad3c3083645aa226c0b905fe1de221ad42311161a4c26743b987be196c35b8693077110be96d92f115fa518c405442387c24fda208c0e309950fb626e8eae87b7008c70243c1a1ee24721a5c00514050d2600295188433137c10c434380d2221a17bc0ab08c1047e08f926e85af0cfc7324299924614aa0ddc0bd0d4506ae3578646822719743694041888a0282016c0b3005a01049ae8049001a17a42f381ab07ae252452582f7068613bc1f681bb05ae380445388e114b209ac1948e190532134427b835b149e282c09786af00c61adc2b3880b0c3e1e6c2638a5309522e742b984631dea044c71f434381660104024800d0bd20f5c52693f7001e293a19ac33927990bde059804126ba012400681ab0bd200b452e86ab05ee06ec1754329965217f488442f780820124059800d0bd20f5c007804285af17a41f682a5082106ee1f68349011e3802024c02d008202cc0dd8049129221dc17b82d714b21aec19482b506be00441d9432986720e6c1c18d2b122d0bde059802d00820124a8b42d78bce435c2f484230cba38042fc92c48587379c26e8dcf13c238020ddc041005a02cc0248a4d149606ce1ee81f8831702ac0c581b280934d7430683db04ce4f1c14780e11c5101060248389058602cc02081bb00590b0e2f480b30082012487b80f912060f5c17b82d70166010402490f7005a0e0c02383290242539486b88a70d361aa4161825f07810ca607c86b710221e4466d92db0d7e0d2a17bce7705af02cc020804921ee03e401680d707060b5c47b4041808217a2043ccdb0d2e1ab4584913d163101060248389016601041eb804907064b0466d86ad03f22c62020c3430166012417b842f07ae00b419484351e36021c020432981f21adc40587a719b61afc19a8328868710bc86b90db27d20d0c0168049089a10bc78d444d85ae035a21ac1f912d910be1c1804888430e841319476872b0fb41a4cde70603229c69542c389ee0d5c70c82c324ba198c2ee81ff1ddd0b5e701930f0c9a0ebc31586d107361c94b2942a78da21c542e5426f88f6074c29383a10e2903666ae814f2825012601680b3009203640ddc949107e03be2f483ed114e12da06cc049005a) (ReplayFast.packedGroup 6 0xc40bc83e919be266a0fbc06f045203e483f807083a303e400b86b710161f5c23081d10676097c11b8185051a0a3c038831323860f5c16c81f683a30744230838101f20e745a3841d07ae57fc0f78070873b0744196c1fb09ed07be2b9856f04c606e20e8c0f9002e074419d825f046e06141ad828f166a0584272850483a3005c21a8e1b00de21d466881c7070205fc013856f11de0fa43ca816715420a4c7b7881f0da1071e1ce8b6f0d36386405f417f867a04f408c8550802f0e1400b408b8662006c05682a12479005e00b808b1291005e0078385002e022c52786af02fe293424d84512b6a296422d84f914ba4b5c525417f8116293c3578877002e175c29b849b0c3638b4023838125e220243d8817f00de12fc10c938f03c2159c06a898711c105fe114907f14b20b3ca6c4017870a005a039c6ab0d5e2a6200bc08b1292022c22888770bae005c0bf80730c2e071c5268a5d07c21aac68195ff101629643d3864b18e6507c52841c783ae380cae886531ab62eda0bfcb290c2e0ca420688a6802f022c00b8165949e03ee2118a4c80e7022c07d40178116114443b849b02fe13845278a5314ba1abc35b86b90ae241dc4058809103a18d43f387b1071a0bcc4c381d114b2174cb0188270c820f5c28184ff02b605940b3835906ba0cb419d88a704da005c40183d509b210e41c4833916de142c2d281c700e607bc8a680c1017d07460e892591a39138670191d10ca6443c0f68d5b0d1e0c5416c849708e105fe2708a4b149e294c52e857102fd13868e88a4b14a6159c0bf449b8bae022c30b44518116175c30d444d8cd20eaa07dca4b07ca2932045c00f011503ce1338535028a51dca92907b0a5203ec2c880f30a89107e1f08afe81170e24045433381720504622835a82a7380c2a5864d0372238c0e886d102a61caa067d0d711e646b2045c0050bae022c41f80cf0c1e25ec14083bf2a921d344a6873108be02fc454807d053a11d43af83cb06660fd21dfc00512e6552400293ab08be4b04988944b24890a061dc896a819f001404585d70c2603e44bb831b0ba2033c14084fb0c6a0efc4be8d030fea41dc4058811071a159c3eb87e1271e4e442f9853f04a20d74a3a90bd10ae140c270828a877f20fc701962909ae253422d876100e20a7455d842b07ae1fa2140c0cf000a022c4bb85d10bae184c18d80f9041215044b986b71016204440987a70fc21f4c2268281077e25b4977896e8503094414085f508064914674841f0b790efe2a08219082a25f44bb83bf08a20e042904451935e1694825952f1f4d113641f8450819f001404589770ba201bc1148508811700142eb844d0116099c06784610dfa0a2413c849b0b0b4bc4440880a893746b4330865f03b909e6978880b0172367c0a0835d255209e4171c1fb0fdd0a26133854b0e9a1cc40eec8a9017e27ac03e8582819f022c13381b90c1e0014226853908c242140ee80cf06260c64144849b05c513de8ca92f08937367c0a0835d28da05ca067c44d000a022c29c860f08c2175c84281dd086a099c0dc828b0256163c06786092136430491d846c819f099c145805304160e040678f6883bb022c133854b03724eac002844d08c210d40ee828b06320b8e105812b07ed077602986690c12126c368408b800a11342eb86130636118437e858503ba13ec0ae828104c6022c2eb84fb000a03e417185a904b256c4272c3d72bfe01c2045c00509ee193c15e8381272254dc2d781410b3a022c1ac415d897e0c6c27285a9070203541ae813d0b460a2c0b0815d125516a605c80bb0ce9168e0bc82db0eb611c22cec1411b6d139627b864f057a13949c841dd800a11342eb8613063611842c280f903ba09ec14082eb0702098c29c8005063616142ce833d027a396ca3683588b3b00141c0825f063616142eb86fd0b3a3a5c1318d5b04be0c6c0028027007e49641fb864f0ec20bc22cec539028254720eec1b90702001407c844d0bae184c18d84610b0a1adc404907510161e9c37e82eb0a720c6c00281dd0516014c095858f06a2074492c80268b1f05040b781df06b9077629c8005046e0a1c09581791d2e0fdc0b892590882077410586351d020f5c5908c2d163d16162eb86fd08a3380c2b282e8889b0014226860f08c210be228842e85af14dc10c8267037205e42b685870b0a0ce416b8d3a8b0b0eac0a085848b0f02f418392ea8b0b099c382456d84ce463ca3a833b1b8d10be1c0842e88a3099c002854b08be15b429b82e10e9a1cc410c84510e0250841eb80712c06227a2b6d3ab000a117c9608cdb0d5e2c8c595822d13d9147e26e8b4711c1113600285d70c2611842269027097e13ec29b938f070238b42e782f71816147c911867522ba098c6a3444d88c2175c309800501f21adc40587bb0b1e15b4226826304be1614175456d8702161a226c005063615b41458053089a0baa2cdcdcf02ce24ba2b6c00504520a1c83f807105a20e042b6458f800a1adc40587bb0636380c1c085870aca23da2c3cde7113e217445588932352228a2a6c31b1c0615942a5854d0372238c6ad823705b6009c05595fd22c916161c0857390ea15bc19e813d0232487c0d6456f90ea009c117c6a907d249642208f47045d11361c0844d06760612226c87519a2059c0b088ef06ba009c22693330359))) (q (ReplayFast.packedGroup 6 0xa3a046c09500ba074400b808d100a336c37686af049d02360fd93ab0119025602e8095149e1abc35b88130fa6202c3dd804714a604844cb83d7078224bc2688ab114a1025602e809502c20484477860f1b45025600b8095008e293c35783478d6e20443768a530437296c4da8a2e812b005c023809501f21adc40588110fae1bb410d830b9bfa06da10dc09501f21adc40487b110221bb43f0804704360f5c2ec83c109a21a9c1854095802e017421a8094861703e400b824f036e100c28785f5025e09441ad424f9656122c8378aa88437017400b8229012a03e435b880b10221f5c3768cd5036f2cf455789b5169d025609088ef04ce06e404a88a706be463c1ad814103360e0c15a419b86be0bfc1a3845f075501762358485002e175c02e8537033600144f78123286e14120cdc01700ba011c1c5806f0a6e175c0db84ff0a0a373c26f893306c2086c10e92a902ae173c2e4819b15aa514a0cdc0470a6e175c00b806f036e373c28282290716093c0cd93b5073607ec96d8a12849f005c023838b0672175c037824f045214dc133835b275631b41b081fb218e0f5c28281571c99017600b85d700ba00bc03989ef06fe048c2538c9a80bb01740b0846085db501c369416181f204841c183b680bb0c2c1768017086a01bc1c181210c1e099cb198083051e0174a47808524ce058418b954703850bb6176830b8772292a176c01708c204841c183bf086a175c13381b907aa4a0c1768053010a009c43a89d721ea18240b4816103860d740f2830708990bb600b8461086a04841c183bf07aa0f5c133828b06160bb434a86af0bb62cac3eb87f9180a19fa176c01708c210d40908383077e0bb41eac26702420f0428286a709be41eca3a8d19028205842c387590dde0a2a1dfc0f9076f1adc40584eb125e0bb61eb899680e700bc0028072802f0e1400b4279914e0d5c1ac826b16e5095e288821384a250ca0bcd24900b2038c23a4043828a4424954955b2b7653042048fce802f003c00b80431292084c13383c50086005c4a48213050205e441f9549129a1d34398878505b622a44f591651bda47ec293421382f2010c4bb85d10426010c41f8949002e0c6c66486910d1625ac26283e707be4d8c4be4213808625dc2e8847902f220fc4a4801712f64414284880b102208a43eb87e10dda0edc66a820f07ae11543f8896b12fa01c44a6846311524cd20bcc0431292005c0bc8267042625ec1c483be842720fc4a4831b145a5884146897d00e208a4355907e82f3010c4b9801712ee441440587a70a82084c4b692ef02f1084e4b98977220a202c3eb85d1233a25ac2a08219082a41342018179871208249228f5081f7246413580108087003c02140cf8a6e08649e0826b19b1010e0678a4f01f60e2402180cf002e05e452e81c98d7213da0bcca4f0d5e05e443b81c91236074626e93550a3d072624a89ca82f31adc40584271495033e0078043019e0c6c00b82672c420a3411482c725e2202c3eb8ff100e1033e0218267002e175c067814501e65594a3b86030c0a103c1ea806900d6019c03680a321ae133459f885105da11bc44b841f08b23e547e1924d1dd1033e1c481790086099c2eb84610936072437e828904f2033c2c241c988c2005c29b82191b4505e61c4804304ce06e42f68017057605e429c84351f523e0c109812b04ae390c3a88749225505e6230842f0087003c20c8a57149e05e40e880f9002e0724201904d0a6e2934ada83e114b2116c0214419871205e400b81d10636332423041d187120742129c26306260a420e8c0f902f2005c20c8a4f0d6e202c3d381d114ae100c12984298a6e086433b41d180de08a40e8441981f205e400b82bb0bae1064229845100ce01b437e942108e214dc1eb84a11bba1adc0aa842888a3106407c845109c24bc440588110fae1f8437684e5132e17641f08b1f1632115458e44e581f255646fe8b1889c305e420c8017129a10d41db81dd1152165430f86d10b9612640b4847105b20a4a26cc2db08e9132e4a6873e8937130403e83190b05114600b8179086e14dc10c8df3114e097c11b81f3051a0a3c185845107ae126cb018070893701c48e187d70ff22cac62f867c88a313fc6ec8504886f14dc10c894d0c3e16540ee88a70d3510660bc85d700de08dc2288537086e007c05180b12b2a10642658ee488a301bc11480f9083e555a21bc06f045203e40bc853710ea13fc1eb955682f3003c0bc441f87be107a1eac8a722110f362378896876f098c414439d8a4602fa176d23b07ea0f346914179871205e41c080f90ece05e4842846084a74bbc526417981f205e435b880b28c60e04524417f804e21d40bf41f78cfe0edc2de417982f203e400b81ef8d6e202c3f78539196505e61c4817883a31adc40587d71bfa0bb45844179802e074418d817925e2202c3eb81ef00e23fc48e1822907ae0a4c2cd82e283df05e423081d10636005c0f784dd1942110c45883810e5a064c69c950d1b5907be0bc846103a20c6c00b81f7051a0e0412f81ee83ef05e42d292f1101241d440587d708c2074418d80f9002e08a411b82d110ea24cc28183d70bbe17445a88253201a0ec4879417983a20c6c00b8e03285a072434881f70a9a356c0a083a31c3240ec36a833d0b5a05e414988a711de097c21b8cd082f3) (q (ReplayFast.packedGroup 6 0x70436541d9895e20c20d7c2670c1e181c0eb91d10ca6380c49385a10d1a038c0d740dd8a6a051448683370a9256ea029c0dd0ec2014c2bd83f91e8e0afa0e8c60f04ce4e2c6648655124e05040fe835d03da4e420e3c82d16a506be3078dec835715c42db86cc833743044b08472831f110c1e3418b897a0bdc347416382c610442e741898a6e51a428284df07e5061e1e583c682ef001449988a704be0a3c59a835a82c3071c180807d2bf9052611b825f116a0152094c23703e5049e09e850d0359015612f892928ea049c954404f827a2f8a01dc8b10886100200bc5d7002e00ec00e801b009e04a41248149129201546674149802e00ec09488730bae0074124806700d605840a483872a1601bc00490270c3505862eb8017007600740948249009e02bc05680a3029200bc1bf8ccf070e0eaca85820d00de508427e8f68829300ec43b8129809e00ec002883e809f00ec00e80170bae013c1248877070e27bc37e806e809f175c00b803b003a0014126804f0252019c29b8005110a01ac023806f204e2e546ca404f807600140278129835e226a08bc3d7284103a6960944a809f00ec05680a31bce03a410581170f1e202c35b86af113e15ac59485332ade0f5c1fd804f0849045e01d82e32c1613aa074d0f7113e1abc6f383832c1e336a04ac0e9017e12f41924057887a351201dc03b00ae020696d808080bb13149e840578076252402e8057012a045c83e8125067a05241ad826704b5025601d805d12de1abc66d92db0d7a1afc4be897117f625a202bc03b022e005c01d895900ba252402b890b166625f41eb86b911a24c4c03889770c86099c99d8eb7081a18244bd86352801017601d8973012a005c02e8abd12b224e496d956112fa08a4037812912e21af49d19129045a25dc2b391d112f504a638992970ec610ac0bb80710c4e503c1608764812b00ec04a89710d7a20843d68129283e25b2094c017007625644b9809512e21af43f7880b12920ee488292db2ac2336c4b5897712fa08a434c8267275604a41e2896900e2183c430897b07621d4a04ac03b012a045e0d7896c812b00ec02e828109c6005c04a89e1031d02564ac897d0706340c4b4880b07261dc440e81890ace01c493b817706d5017601d805704122af44b786af19b6150464e4057807625bc35786b71016518c1c189688077015c02e802f1a420a5c181837f075600ec00b805d00ae00142eb8387052e3484181802f028a10d41bf8ccf055254dca7b93332102045c8b38dd5012a002430b826b056d01762eb801700ae033c02e81af149901762eb801700ae033c02e8bbb030d042629a8109178101760b085d7002e015c06781870d8601743b5929704ce4eac0dc854b0331058602b81610bae005c0c58165028a14d40798edd04022ecc5dd85cd0c2651e42c9824d017e098ca3b9525234a0a320c5c0570bae005c067816102ca061c361818f00bb06bc5538b1516261af440293a30dda2c644da805c830f4b6c0d78b1e82cb0cec25a416188c2175c00b8057019e0ee457f853d05bd033e0678fbd19120cec1359108819f136c87b811f00dd015e02b8073800a01cc01780ce82af051c35440cf99b64b6c35f837f14f102565228a3d13a628ec51991ef03b1017658f80831639015e02b816500ae025402e80f90d6e202c0ab918b01f21adc40487b116322c442e881ab0c6a1b4423d8567127e2c4a02ec09500ae0174067847f275616c4275880b0d6e1abc17e941d1621033e978880b04ce058400b92f110221bb497e80ce82c312fc3078d2d271613bc03840cf963a2c7c55393fb0c6a18e48d68070812b015c02e8017019e025407c86b71016055c32d82e70fde0f84279823282af03e435b880b0f4e1fbc35c84ec812b175c30980f90d6e20443768539036e093c2e8840303560254826863500e2496420a40cf8a72033c30782c7196613da067c0cf25e24b6c32d83e1163d033e00b93ab0f3a4b04038809505be2c4204ac6af0d6e56d44088b1d162a50f45534057802e017402b8095019e14dc71684bf12564e3c0f093a703a22e0cae485ae819f033c52786af0d6e0254529815714ae100c5ea8a5109ba294c40987d310161cdc32d83d7174627520abc0cf149e1abc02b809500ba074435b880b05c60a5448d40cf80ae025402e8017019e14dc71684bf19b224ac9c781e1040a0a7c24b82550b5e45741c58157269d033e06780f90d6e202c00b80950cb60f5c0b082e307160e6c9ac836105d9058606780f900ae025402e80170bae061c0b08229049a41fc10e80b700e1061e26e826304be1074a5c8b47087e39546ad41619b9e24bc0b3828f05161a1c11a40cf80ae025402e82c703a20cb2046c2e31015015e02b8a4f0d5e017400b85d70c360d1c06784290806295a02bc017012a01742eb808d0a6e336412f80570c2610d4146828f02c2014c280818728e90586146828f166a014c0c3835c80af14dc66c825f06760864067856d03a20d6c2c381411152015c10e828702c205d410293a70752516c2e341618a6e055c2e7405793c2097c19d835b044e066c15a93ab0316061c14580570b9d023604680f90d6e204437687e110161f5c2eb8613002e093c185822902c213ac19c8cdb0b0206dc2018cac82c3175c30981b70ba2335420183d70bea373c497825102ce) (ReplayFast.packedGroup 6 0xa7c0fe868f25ee002c12c82bd06ba47f40dfc13d02be0e2c2e3923f276906ee13186191ade0d5a09cc59111521294a058553040606fc09c8470836f0f6c0d641af840255bc0b785cd02c506b600881450a6a04ac0be80270e3e0f240c3c5e9050e17920a6c165002214d40a695972ade0804095414d804e35c41f582870bd10456298814c821b2534b148e03017e249c2629396820f0804090838308c6121c03d84c1220e229c08686a9020e04520bfc3d721d504fe1c5833907362fec2838359027a0974086827b0bc9015625582228077110c05b803b080206ec95a82b11e660152077c4ad01de0a541f784cb038211d2099c507071503be14a83ef09960e2c23a8507230a03bc13d8aa08243120c265852681d31ec428740e18d7a15a48a440998bd2110c08740878d6e20443768132809f013c529804f027e005c4b98b3b168218445568087037a0cf404c880f2582336c3568b3c8133005c0278b3b027e2d043088aad010e0cf44b9809907360e0c1cc836126b21b4c29c849f0b5a249c7b44099809e2c8c00b8b3b12e604fc5a08087037a18441478aad067a380c15981210a7241347eb84032b81021e00b804f167604fc5a08611155a021c04c8017009e2cec043897305ee0bf2043c13f009e2d0400b8b3b0c220d541478b23010e14e482684031679021e04392f11016005c0278b3b027e2d041aa8611155a25cc25180271266067c09e834105c5021e0278b2325e2202c3d38017167604fc5a083550c220a3c2f283d7010e14e4826840321ba30ca043c017009e2cec09f8b4119ca18442f28355051e035c5568973045e0c2c0d688d309fa04f417e933f0b4a0bbc70b835d006205ac6bf804517ed013e09f804f010e03a44a48a5b11b6295c356817f101e23dc4078e03064e0384876856482ff1ab4132816d8c9a0ebc98786d10c560e8c1cd958b092e15542d340e9810e024e00b8a54810f013c04980e91c06236c3088aad067a05fcae881d7124e02fc9cb84c301c63f7c166816d2ade14cc043417f809e03a40498611155a0cf446d82e8824318445568209094604840bf40e98126013c09f897b01d20bdc0c3897b101e4b040a28e0912361fbc35687f9036d061e0b2880f08420ac4a4086310c5a1f946e28b290d820124ae28d910bc6348c13d8137254251da074c13f16561abc173804f01d20e6c19c8359025e04fc9d58b2b0d5e1adc40487b110221bb44068187163a48ac20181b681d304fc59580e9027e2cac35786b710161e9c406897b0126013c22f8e6f030e14e458e93f71bc20f5c08585e50bd20a1c0878ee5068a0fda0c3c187065d024e027813f002e25d45a481ef035e203c5a286ad012507be00b813f1692013c163853b168a1adc40887e101260e6c28386d3075e094431a81e30be6175462b40938d6e204c3e9880b002e04fc5a4804f136e380c00b864d075e1b446a283a30ace125c142937f160d013ea8b804f012607bc3088aad06b60dac5a886ad04350dae027809303de184455686ab0437026410d435b8c220d6c9ae421b809e024c0f7821b05d5095e3088aad1ae9086e3088aad19ca5204a5e88c50bc907be09f92db16ad013e02781ef04360d5454e86b7102220243f090750f6229745278a570d9a100c2b8838d04ae1cca10dc01714aa07be027809306aa184454e821b03dd08ce6598cda8437013c04986110946229c6958093009e0d54046ca9d0119024e00b9372809f04fc63186b710221bb410d813f009e099c1b5860d1c29013e09f8c630d6e204c595804f163a4c1c5ab404f872604fc4bd836b18c6024c024823b05d608cc22388a7004e24cc99f804f07150e4e09f8c63011b023435b436b802e2d221adc2672aca229c80c8df686ab398c30583551cc6182c9ae95671c1d038670195d103ae02fc40780e08413184455684a304110cf61d7930f073643a2104c3950839061e26e845f041234ac737833d0672229c0c3813686ab099c70743478b520962049c4dd052a0fbc2a093e30782024c20e433787ae1792070c3270aca0cdc070956e866f193498786d10a26563a192c60d1b4506b63088aad0946009c43a8933027a36240d6430386061834202430b8476128c4998875035a37da181cd5f045d0c0664c802c858313749de413f8582294c160801712e604fc0b28b3b15560bdc59e852f1686203c2108af305621afca0086350c6e18b4038413f96462aac35786b719b64b6c40886bd0d7e26f45a186ed165e2bcc9fd833907361aa431a8c73027d0bf696d8c7b17d61ab45b8422f87de4f8c43a86cb045e24ca17bc60d04ce2462067c01712ea033c58b4121824221d4a7286cb08661402176c60d1ae2368a049c43f01250b7e3068d84858307dc34981d8856f575c9e341f7895e07dc35b42b5856a4b6c4be8b510d5a443466d8567237e07ea15ac4af25e207de40888130dda1f4c0fb4295843232646ff95ce851b15c4146428fa8a21792146d307183620bc3d987d10355026619c8098850334ac1f688a684c709c439c8e2a84bf0fac453414b8662052c28b86328013185c004425b84da0d54a99424f86a21a22124c6f10f49084e1c68212846b02fc1a892f71a8908ce200854e82530cec094422d96de1ba2114c58908762102104c33b04be430c7d0822683e7253439888a90e9a02fc03d91648383)))) (q (q (ReplayFast.packedGroup 6 0x3c410b404faa52009a025c027027a53240dc4049881630c201ec23d0bd100ee0498013800e003c009403781921522009c00700261f540038013006e0c6c00b8975164a00ec01e8b4b129a380cb148e2d011a020c02988e2807b2c1c4ba831b1a06202c40487a720ea1ec49fa8b170a6e011c1c081b116624f14a3e863505362d1201dc01700262c9400380370d5e25d40e8849b09f62d1431a83e708062d2c68188110fc217dc128815c806f001c00987d5000e005c59d8037160e00ec1c489f28077005c59286af0d6e204c3e98fe6806f005c0098b250d5e2cec35b88090f6225d4003831b006e2d2c7018083071215945a2840317aa2cc40b08b17183601c42b3920514dd00de35786b710261f4c40490750355004e0098007006e003417440138026001c01b8241005a326401d849b001a03e409483c308c60f5c1f580270d6e04f41c4880b1022202406187a70fc21ec4025803d00922caa025cc4d163d012607c803d164e4c7431d838d06ba09442f9869f09e22c4201ed0dd28fd00ee01d8539000e00dc006801305d20904016824102520f0c2f3825f07d606d43548027216e040c1b692a88077001c01b8241060100de01d8037002e01245924037802e004c01b8007169200ec29b803d1696253424481890c3e0e2408c859500f2058c4f5804b04ce1cc49d5828b017e2f8411b8edd0afe21d493684a12bae1b4a025c94d0b2a27ac3098e2f0522094c1498f2d017e032c1a98edc807b1b0c0e44037806e00ec00b84c70a7200f4024c6af0d6e202c3d38b1727ea2c1a01ec3f9189e309ca2f8c06806f005c01d84c716922c9459d81a7006e2d2c0248b250c262d1420190492ae638bc2a7905d0ad22cc201dc03d002e004c003803b0936012c027828926e5013e00b8b2516922d1435a804f08c62c5c9fb83d7010d013e00b8b4b16922d145928017162e134c09c404b8026001c01d804b05120b5a025c007002600ec29b8cd9046e08643098437029205dca34403d8712001a01dc0070712005c59d8b25169212bc01d8539007a00dc5a58049a756117c5c0944a807b184c5a2905b08065694826403b802e00ec5a58b3b095e001c0098b2502c24384598403b802e2c9459d80378d5615c48864013800e004c120802d000e0e2401d8013000e25ec0068241127200f429f812d009225341c084830c3e12b40ce805f0b2a27ac01b82b905ba01f43b782fb017d00de241894d08a60aec2318015098237bc1788037009639d40aa8d290cf234c2024c1c912f900f60038241193100ee0038389000e004c006893912e603e44bd86b7095e204c3e9911e8027005c4ba4007802e013c01e80070a6a05140098a550eea00b40eb8c9907b639dc60080d70381004e01e8007028a013c64a8535002e03cc76e803b02a20f6c024820101ae05bc0678b311696042c009404982ca042403781ad049900ee0278007007a051429a803b035e00ec027803d000e14d40378165049a03cc0db403b809e001c01e80f30a6a0f6c0a6803d009e001c29a8017168a184c3568232800f00f40278017000e295452786af00760174525804901ae011c559885f149a295c2b380cd88060732024c007002e295402e8049009e00ec96d8a5d1566380c718813280bb013c01d8017000e295401e84bf019a080406b80470b9604844a68e032c52041c02e80be819b00ec00b800714aa0d5401e804f019a380c716838b17f6098c28340cd800e00ec00b8a5506aa295c527804f097e00f452e81bf1a064e4428d88090ace530c526403b800e28bc52d8a4f0d5e1adc40886ed00762684525403b800e296c52786af0d6e20443f0803d009e00ec10080472a2e041c0908a5903e6044452b403b802e001c52a803d009e00ec0dd847f022500eea8b8007809e001c01e803b021a184455681c525b62c7c19b81f88077001c01e804f002e00ec58381ef002e00f4027808926e60236701813a8077005c592803d000e013c357803b129a380cb14813b050a1d84090891a8077005c0e48b4a800f03bc01d80490476013c01e80cd0402023409f858b08f6149ca848299000e124c208826f0c1a37b209fc0ef05be00ec027803d019a011c07c82090426336a046c0ef0076012401e80cd065a0b7c07c890304761b9c22b8401088e15646fb88a72a4500ee027803d01de0334023820105da00ec0908107023900ee01e80ef019a0bb407c808d00760baa066c0ef007a013c09f806f0476071406681fb0412084c66d86af03662c02109c6bd03662c0a104cb130d7a336c3578b1083f70de437440cda5e2204437692db019a06cc58741c58a6e37cc43a8412827f03bc01e804f05da03e4101813f05d6336c0e281fa840714dc14a41ef808e12da09cc6af0d6e20243d888110fc2100c98e863b0a1e084c2fb40ef802e2c9435784cf009d00f60279549129a00f4485875d103225b41d08139036625aa01ec04f002e25d4aa48949021a25ec077896b095600f434982b701f100f635b8181101a18d401e847b12e103be027801712ea55244a482ed01de14fc24189710d7a13d2043c08700e1044e1c583390736141c19a8113122106ee30c838b080a0e6c5fd85070da60c140dd41d7a6ba05142f585e704be442413585fd0e3d07060958d64837f08140fe829f038253cca7a91df113206fc1ae41c1840a) (q (ReplayFast.packedGroup 6 0x51429a811503ae08f46b2803f0056237c028953711d100d600b802300ba004c52a8045000e293c01c81bd26ba398c3058a5d047a36d40e28a4b21b62934b098cfd27ea4d54ad787a52b0629643dc803514a100e6009802300ba293c022800714b6012452684d30072253439882e10e9a294405f86bd040a00f4454807d0b9611c423a856708560f5c3a140398026293c0228a5b009229342698a5d0d7200e401e801700ba004c52a80070bca0f5ca9486b31ae2097c02786e9027a29441ac8577249e0e34124403da27a292a01cc0070702004c02e8a5b008a293c0248a4d09a6297435c913d149600e400b8a550096005c0098a55008a001c52d8049149a134c52e86b9227a292c01e8d27010e10ac026822d14a1013626983648097178c1f5825f04f22384a5381470dce42dc02c8a29004d00e6009805d0046081400b8a55008a001c02c81fd14ba293c52d80490bda012c065812b2a8a05c4026803d1a4e009c16d8087059e0eec415843907a629442d792570aee00e2026c5e304be055c067404b83fa057c2e280370d52097c26c8d268093005c011805d00262954003853705862e2c52881c51496009411e833b007a09ac1af808f09560a941ab83d70666296441289f703450116011805d0026011429a814507220f6c0e040458092004c011805d008a293452b8a4f0d6a100c003804b129a58a422d8e03062a02fc52c82050af6175426b8635149617c43ef93f4809701240118013149e01145268a570d6a100c00b8a55000e29741c0804b009a292c1ee90eb222e088a026c4030d6a29349c8856718361ed43f0939914b200540bf8aba80970174011820503fa004c52e8a570d6a100c0258a4b07ba4fd411190eb0f5612842b387e101aa171c9cc815f14b20d747e8877880970174011820503fa004c52e8a570d6a12fc025938f0ace306c3da87e127322964a8a835104aa18aa025c02300ba07f40038013097e03541028a5d14ae1ad40af85c106ba3f443bc8a5927321f8c3db947d14a221041148347176d0126009805d008a293452b8a4f0806005c52a800714b618642f2952907ae012c02a8a4a808b005c011805d0026295400385371716012471680450702013428d85c9097a1a046a182c503d621642d7917903e90136024853714ae017c29b81fd042a29745c58a4f080601e4528804d0756035441283070e9e18b4828863f14b101e629b81fd141608146e795dd1a9a2d9c8cd852a809b29745278a510aee01340c582d50059013618a85af1fee0ec480f40498c320116a948b7e807718ec26984030d6a437487582230f561e942be84b30f221f8483a87b1084a078c9718cc70a1d008e0038389000e003c009803b0092293c4a48a530046293402281bd1cc6182c52e83d70ae21acc0e38e6921d5011601d8049004614e40098a4f1292294c00382bb14ae100c0268e03070201140108025047a0cec01e93e90256105470c825d1ab6411c7198199283612c477680830dc63722022c049002600ec527802314ae013435a8403149a14e44a48a53000e01e40228a4b095232d2022ce0304e2152c02285e880f3134c1eb804b21ba014c3d2812f01d101365268a53051a2972011c03b0092001c011935d1cc608f470040238076001c06180130092001c0118e030076293c4a482710a960134016807914b21aeca25404d87de0132011c03b000e030c009803b14a6293c52e857114ae1ad4201800700462e2c52584a926fe1d5c3e887cd071a1ecc83a85110d9204bc52c8da506b901e698782c902a5013664c8045809a3582011c0070076004c4a4802309461014499802d004e04f41c0808d00f1008e00383810076004c0248a5314ae001c05e802d0bc6292c254887512920234011819f14ba294c7378137008a437a011c023023204f420e816b0062049a05eca5d129232641f786cb023224cc1688a59017a159c02284311d2d02f631f90768093001c01d8049067608f400980bd04d606145298a5b14b212bc35d8830818708f4afc802c817b0124003803b2a52004c30c4083867608f403e82d3017e09a4113405381a23592024c007001e00ec041805d002601240648a53018602f452584c700a60384a2f8a4c81c300fc2638a4b14a6296c25783ff079635943ff905302822964216870f14a102f606785eb0bca02f42a581b9025605e41fb89c11aa61d8498c846f2182072a05ec26d0bfa00c40e580cb0256359405e83f6819f0fac013813d265e3592065c13d1b31032629c80498076001c0098a5314b612bc0248b8b098e32bc1d94049802621d452d8a5326aa01245258a4f01c2512c528828125810126003803b10ea020c009805d018634749aa86a91c0217942f58a5314b612bc28182d100922d1c0ad8be50192159c065854b06ba0e8405f807d0336575c30440cb8bf60d3c36c40c9895e471a061c0132a2d02f66a980e68107001c0078013007601740418a530c3214e414780bd14b612bc061929100b2426406f830c81873ca4796804b098d02f605480bd099a01647944001800232e420d81cf1d7a073c6b98df08127100cae1408d9382057c1388d9a810f0b6c239404b87d6097c025408390ea18642518027114e04f436f407982d634fc01894a706b90176009894880a7101c0098027027a359201cce411dee41047ea8fa70072) (ReplayFast.packedGroup 6 0x748a090930a7e54c200ec00d0482000c16e800700e601b42f4800f01ea0f5c64c87d5000a00ec4c7801d054607740fe80750b9500ee006824105ba03d42f48c99007600744c7403b8936003c01d889109021b1a01dc597001e0f5c002803a80eb12845728adb00c6024c56f4073800e090464c85e90006003c29c82dd00da0034a2887d520da0a2c03980e3099901ce0028ae915ca018c5708403095e411a036c06d006a10f4905862a80db090464c8043802a00d201dcae915ca2b6c575803b00c5000e03680030c5600d2001c00706261f5400680430596000a021c2410bd20fac03683190a8e0c4c64c8005071201d40218073016202ec49880790d52082c29c854309ce145c095816a80e701b418987d5001a01ca021c31906261f54006800500fa19bc1c090d71d3e3b3c021407d862602ec4aa407586320c4c3ea800d00ea1da4ad4407985b20a7203ac06d06261f5400680bb00e719bc165863080db0c6413f82410bd20c4c1f58c990faa0034002806d08ca0e0400782cb00e6394421e862d0bba01d403e85471d3e3b3c44685cb00f101f62a3838f0daa52d40f580798a72010a03ac3a3114e0d5a039c7d5001a01cc24c8d3480e709041c0806d06261f54006807313f61b4424b81ed13d501ce2f4846900da0fac03980c5074e07a438240738bd201b4039825f131d01ce1ab898e80d7001c5354069800e2b6a033c00715c5018e0038adc80c31564aae405f892231a202ec06d088e24cc497404b8d060b24316400980da0024991804b089e112405580bb049d012e0048691264601b4025855b0bce0174470911b2c42112c24c860280bb012c2ad932300da017445086a880bb179c7e6804b009a00e492d800900da1a248d984990cea179493590a523663cfc02e82752b66064c07f80bf01ca0d740b583ac80bb0b5411f8e4480ab0914029c007148d012e02592771b21012e2ac87250bce00248d9868905aa22e403685e5079623f402580a700a21e341958321071637dc0e1811b1b210146450837c80970b5424b803900da249c06b804a809b002403686910d1246cc24c85e50bce1e641e5832b0a3a0b54027804d0e4a16343c689270b9e23f402581c309fa3642027c5590136172a026c2d50b96157c876823b0dcd012e1c594ef06f901262ab88fc808b087c08040199e7e1a2a004c0190bca179c24687990012584c26e92770d52430c08288c480334f2c2f24009891a01b402280490992038c2f285e7091a1e6403683cb008a00e4024950d117a0024b0988d90e4a0064a5188df0a3223f4025804d2ba6291a026c605001209cc160404b8e0631bc3ea8eb68093586442c4019891a17943cc96131b060f2c03680190bcd011624685e50f321634a06404382e600da01cc3af007100fe30890990a8e1a3a01cc03907961794308803d800e00bc523403988964fe424c86d6806300d4003803107060e2475b40319636183c1c38a46804700c40118611070e46d201bc00712cd00d6003898e8067001c5724031870608741588f3f2c2e53c2015c02b000a087417a837f056253c4328868e805702a41bf8f3280470874126800524f1007e1c1844300fe026200ec3c307d606d200dc0a9014e0e9200bc80b10121eec83a814e8027473c5394009815248a2003c0070012006c00b80131a41005e003801b000a00bc150887b066201b403480170df21aa409784d10e8e44bc03140178036001400380170012007443e83852a1600bc150806700d601a44f781230a6e14142f18074803b006c017801b002e001c002887d070e0e14a8582a111ce02c43ee89ad0036001400380a300b20e14a858009070e239c19880b102462dac0ba84c91b020afa00dc0090056008c29a800710ee03cc00b88ad016202bc05680a3003e006c00e80dd121a010c1c18b29025605f419180310bcd008e0038877002e22b40a280af015a008c0198267037a4ddc9164033800e00cc003889b036607e408b88968047001c00b88ad21ae21dc0a280b1015e028c01182670c1a4f1c006907b26ee51dc3388e29119a1b3c6f6852902ce05a443889c31155008e003803321ae02c405184cd006a582c466889b00da019c0118a9a806b001c45582b525b624d2019c01f10a25304594402b800e21dc00b88ad003e0c94015800700da019c07c889f11361adc40588110f4e1e449fa8897202211cc25083d720ca22ca015c00721ae379c08e402387ae0f741e6400980120e1c00380a3015a00241c280052a1600bc150833101161aa41bf80370a2e052c1068f68802700bc1504009907e001e0048013000e0cc444480230d524734a408777199e00bc019802b004d008e00980070662002444480231a420a5c135806106fe00bc1a6803104b50026003800900261ddc05940098026001c002801700460e1c1a583491a420a5c110837f070a28fc01782a929ee459c004402b866208fc1bf81468047005c003800512a5004e039800680230c1c3454007800e0e2402e8023008a00d429a81450022164405a955b2211004601a8045000e005c011805d0026295401580390c16004c02e8023006a001c00b8a55008a00ac01c8a4b14ba004452d4039828a14d407d80530bc90046255802300ba004c64a8a510d7a0044526882111ba1fbc1ee879f0c721fe406c8a588023004419d83288057))) (q (ReplayFast.packedGroup 6 0x3e0038ad88003435c00084bf001e01cc00a800f01ca000425f951521ae43b400293af0c22572c07683eb049e02341c581df03b60082007c001097e435c9c8800f0026001418d93af0c22572c18f83eb1446093c44680d703ce02341c580218c520142009c00f000212fca8a8ce7001e000425f951500260c8400ac0011b6a0b2c3974013800212fc238844327222aec009803d2889004e007831d00020fac25f90d7093a020406b88af0485003e0009391097e173ca8a90d729da4e5c00780130a6a164c02d8f068027000425f868f0026003c238844305e218a42f483eb1ffa035c9c894ed21ae51142d7888d03ce01440ac400f8002004c2f483eb193212fc7fe80d70d1e4e44a8a90d708d20054318829f004a51140088d4b0042003c00080131932005425f8ffd01ae17a4234829f272254542e78631004a5114008868f1a96008429f9397249204ac00383bc804b02041ec83732b1d004e0008cc9097e3ff406b93972722173c86b85e321c62aecad882db22ce1104a228081294622bc12340018096184402680130056012c308805901be42647fe80251c9e00ac01294ed2172105c0258611002600ec84c8059007e3ff406f805b01ae146c01685e30002435c2ab89a480032a740168635236a1e2431885cb00c2159c83b8001144a28ac50c80cd1439004e009804b0c2201242df85c1005a015401590b9004a53b420b85e3055601947fe80d70d1e435c04480eb111a0ed4684404f8c2201361c280528093012c86b80490d02013c2e540498096184401594ed0c5a18ac347804900ee1124a6985e9059e269488940498c5a012c30890d71fd201341678048809b004c7f4936b24ee17a40268299020a3602026c5e90c5a08946c04013805653b486b804d00fa004cacf889d001618b2009c04d009601f4acf85c70d0218ac00988f503fa01e2009c02b2172012c308807d0b8e1a0431691a1009a0094a768417055a017c03b8013018d017e8bc862d055a3fa48cd83f100bd01f6026802b21ae170c039c68f009f0af403c404d809600ac2e485cf0d02013c0f6804c809f00ac02586110b9e1a04316862b098a172401294ed21ae00e402784470b1a02fc8bc805f0bc600b202fd0d70bd2012602491b4809f1a04315862d00ee11242d785e901720b3c86c837f26d9004e0038012809b53b4316857b1121012e2f3804b0c62373499083730d523b0c67e404b80561a2c86b8691098a0d44b0c85e5009a584ca71805f15e100ae025804f0056179c2f2804d2c2648dc987862d05de22dc93b800724a5013e308805280970dfc02586830c5a001401590d71e7e17a41e588af07e20e146c0827c809700142f382450056013436293230bca540c86b961329e64de403984490a4e1a241bf81a88057435c318862b0c9e1a0c34285e70592012c493802b2939012e31586830bce18c41649503014e0c84ad7862b0d06179c3188f3f000a00942f283d72642193486b800700f2071486d8adb15d62b9403182770d56100c6ed8ade804b435c012807d0106012c31580d30c9e1a0c342949d124e075403c404b8106540c03e90d7009654140ca85990702013c49380948097020c03e8025009612f42f7864f2b9653ca025c4490f324db4991804b0bd1020e03e802529da020c0428087276e1122043d0d72a0a06541ba8778810742e4003807d004a435c318862b01a60ab404283510f0e020c3408cfd293a09cc2c991f92126050c2944083804a020a042c025098a020e9cb805281030f64354407d893a035c252802586fe020412294bd000a435c3bb849d074e013403e8025235608542e74025893a00141bf80250102091486b8777034a52f41d3804d0bc601f400980c6810301f42f485e706fe0e1c0408cc500ed02061bf85e721ae545400283850b9e078413e823500ff081403c407d8a6a01e200cc0190c590096a8090b880230dfc1c180530af20204012965d00fa0e04008811e804b0e04008807d06fe0094636807f07ea11b2040c07d07020dfc0088025014210c45d883710daa01fc046860f010901fe1fa809080230044491935b04ad00461c0807d0476184403f80112cba1b9c17285ab2c16263a008c6111ae24e944508257032e158c1be843b03da249c0088d5080fb01f4672808280fb01f405b8083070202041c1808701160dec1cf808d1ab6379c37e408d84721a42045c081070201f41c1808705ca16ac045831f062e0a7c6ad84bb032a02342b0921d0261022e1c0807d0706020404382e50b561a2c348808b011a552c6ad408d832a4e3472a408b898622341838561032a356a043c07d0102263c1c18339010e0e7c1cd8e030daa582c9da8d5b19961bdc0cb846d07d2009c8858356810f183c1c08383010a12fc25d84c30d0e1a042d58397276a06541848d5a810b11c414f80db292d02061bf80a12cba1aa419c898e80fb01f422180812cba0dcc354408386fe014a040c37f014101fe15993cf259d01f61ba856309ba13a484a83810706459c1ba856309ba0dcc04b4079810200da030c6eb00c1007e00f809c802f135400b4075800e2ba2039c875047e179a012c025049901b60038b7a8087162c23d83070da900ee9448389010900760038adb000a298a007c8790165000e12085e704823264021800d0482000c16e800720da01cc0078c990516) (q (ReplayFast.packedGroup 6 0x18744c74001931e004c008800521ae002c006802d002e000403a8025001e007435583dd09561e4c38c818107f600cc31a860d0c01005e11d81c500f100360058013000a003401f8078801b0014000800c8017001400c800100164b6c5c281b316e9002e00c800500021454008801b004a00742578d03002e437c404800b0ae241d468f84e300c5006600290d70026006418180788033004c00290d7060208ec43a85150022131c03c801b095e076435e86931962002c88685e30ace01742ae40158c96119c301401380a60046017800da5b60092002c005009200342968004801f1174007400d800a004401880fc800b019c002806a80170084003800514cd000e01a800b0026001c000c02f00a600640018001001600bc20390d7001a006c034803700ea00cc882880b10261e9c3e9802300520f5c0c3801f095e00542de802703e25252014c80b0f4e00040178075249e068486e8021001e1d8c0314023805e01a40068033220a202c3d3800b04764f8c03783d7003e493c3b1802080330034017801927921344029806900664f8c88283d72265006600c862d0c6a000486b800d005e01d401986ad220a202c0c087a7001e007c74488de8033003400c848f0d6e202c3d3801f8002000c017801b00d201d403184af27ea4374870800f07ae007c0104019a1ae237c006800311120ddc017800100364e6c03a8d7d2219003601180350cba18ac4e3914b005e001c0299605001a554c30683cf218208ac10e88de802700bc003804280170e0c01780030022019c00580030072001c008898f21ae0e2400c8453088620f43b18c73003e02dc0c78ed9021e123c836866307ae134410885390d6e202c40987a70fa613c4036802b0ac20cfc71d8e230ed2030403d84712632128404f80e30b7a004c01483b504623dc2015cc730886159c2cf85b50ed212848b14019800e002c1c4898f21ae00b40878447088a00f46fb823b04c24cbc00c802b1a960f42015c02f131e435c31686650ed200dc0ff93d480170e240018011005e019c01d80030072001c4c7802f003601a401080750056002c01780210bca08ac1eb824b0065002e26a802f006e014c86b860d006644f425786ad220a003c87090231016002c243806302161e9c0ff924f07ae17a40c394951bed00ee003898f0cca1f0c31640238006004401140398006001c008898f005e0004033400b8cc6015a001c00b005e00840018039288e01e201cd39d005e1abc03140038076000c005802f000e014c0348021006e263c07e84d521ae019c5dd80630716101c35783e3255600e440493f70f620f5c0c38bff02d600cc097944c807700bc005806900424fbc0074003800e03f401780670006014a01cc1fd040a0e72011c02f00cd0006326800119e200040278046803300bc02294a8801300d4000c009005e535c9b6864d000200641f7955f02da008c052874480474c3ca6b80391c460bfc93b804123ad0066017930f275e46d42f44009805e00249d78052801300bca6b936d0c9a4c3c86b8009075e001c72c82ff074a0abc46f4009a1ae193401794d726da4c3c026805100aa008c2f191b51bee1ac409692cb003250b402580f7194200ec493828302e6077c004405599ca014a028c02f29ae4db401e864d29ae435c3088ce5275e572c0258019285a37dc232848d0682249c0f48008809b000429c404ba75e4244ae540478c9a0062020d30f29ae0dbc01c4031808e01e2008c041005e006c00380fd00f2012c03490f700c6004402680748023001c01780fd00f2012c03490f700c61abc35b880b0fae263c01883890066083c201800f17aa0044010404d8d5e07da025c02f000e263c1f283e10846003c031876300421ef4927404180960094355804100d24bf435b404b800e01261c380fc8083001c07e8387000e03f403c90f7004a263c30e801b00c615c49df8d030c6a204c3e9937f001e010463980208083340c40987d30ae24dfc40487b1277e207417986ab08fa0104a3e910d07fa060a00ac02f0029010e07e806680831abc835403fac22080a01dc497008100ae0038362802300444374025800e1492010c00715bd000e12080030059006600c85e68037001c5704015ac0e2222005c58b00160da401a400b88f6002c293802b0b16006c05c80152b0e19bc19f8020802b006c00585270056162c42d9391004a063400a401b9bea002c29380791776006c015858b0daa010c05f80e3000e0e949ad8baa8057124c23d401b8b16002c29395b3003600ac09a830f007e012401d802f025901261889276807700bc00d800b0b1656cc01d8366807f162c1bf801b00160d9cad98125007714dc095402b8016149c2c5802b272212e4021866f08f500ae005852708f6124c23b800b0b161b54021847b03ca0d0c337401b8b161b5400d81e50322001c335401b8b161b541c1802b000e006a015c58b0ac211ec00580430a4e124c01282a708863832012c58b10b605ea005c00708f6074c0058df50cb2302c03c400b83a601fc0ef8025005637d42c5847b00160c1c2ba8499074a171c95a8207005e05a4309827300a500ae2c580e505f2074c1c08e9e804b162c012856103b61b541b8866a804b11ec0008499008619bc03c820503fa1da2010c58b061e4e443374015984a263a009cdf91a0d00060038001131d) (ReplayFast.packedGroup 1 0x3898f000a000400987d5000600243088301002a4f7caa780248007004c00280010c220044001800b00e2339400a94731016000c6bb8aea8017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41131 : (runProg 6 (evenMask 217) (s41131,get4 s41131 0) p41131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h60 h64 h66 h94 h96 h100 h113 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have good : Claims4 f s41131 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,Z7722,(R u1 Z4 1)⟩,⟨Z797,(R Z4957 u27 27),Z797,Z797⟩,⟨(R u36 Z1771 36),Z5714,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2660 u113 113) u123 123),(R Z7078 u44 44),(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩⟩,⟨⟨(R Z294 u66 66),(R Z4176 u20 20),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1006,(R Z5142 u20 20),Z1006,Z1006⟩,⟨(R u7 Z1990 7),Z5856,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2910,Z7259,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z427 65),Z4580,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),(R Z5364 u26 26),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6832,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3375,Z7405,Z3375,Z3375⟩⟩,⟨⟨Z618,(R (R Z4802 u12 12) u27 27),Z618,Z618⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5469 u27 27),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2425,Z6939,Z2425,Z2425⟩,⟨Z3619,(R Z7561 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R Z7780 u52 52),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z5025,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1831 36),Z5749,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2740 u54 54),Z7137,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4282 u26 26),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1049,(R Z5175 u20 20),Z1049,Z1049⟩,⟨Z2030,Z6471,Z2030,Z2030⟩,⟨(R u57 Z2946 57),(R Z7283 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z479,Z4656,Z479,Z479⟩,⟨(R Z1229 u96 96),(R Z5382 u26 26),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2228,(R Z6870 u44 44),Z2228,Z2228⟩,⟨Z3425,Z7455,Z3425,Z3425⟩⟩,⟨⟨Z651,(R Z4849 u12 12),Z651,Z651⟩,⟨Z1597,(R Z5489 u27 27),Z1597,Z1597⟩,⟨Z2444,Z6976,Z2444,Z2444⟩,⟨Z3689,(R Z7621 u52 52),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3990 u12 12) u27 27),(R Z7812 u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨Z903,(R Z5068 u20 20),Z903,Z903⟩,⟨Z1903,Z5785,Z1903,Z1903⟩,⟨Z2839,(R Z7167 u44 44),Z2839,Z2839⟩⟩,⟨⟨Z334,(R Z4326 u27 27),Z334,Z334⟩,⟨Z1082,Z5229,Z1082,Z1082⟩,⟨Z2071,Z6725,Z2071,Z2071⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),Z7304,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨Z525,(R Z4745 u12 12),Z525,Z525⟩,⟨(R u121 Z1280 121),(R Z5400 u26 26),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2293 u100 100) u124 124),Z6890,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3470,(R Z7475 u44 44),Z3470,Z3470⟩⟩,⟨⟨(R u94 Z695 94),(R Z4880 u12 12),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u1 Z1669 1),Z5538,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2487,Z7010,Z2487,Z2487⟩,⟨Z3750,(R Z7658 u52 52),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4064 u27 27),(R Z7850 u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨Z947,(R (R Z5091 u20 20) u27 27),Z947,Z947⟩,⟨(R (R Z1949 u46 46) u54 54),Z5811,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2864,Z7204,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z366 71),Z4392,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),(R (R Z5320 u26 26) u27 27),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z6785,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,Z7364,Z3321,Z3321⟩⟩,⟨⟨Z581,(R Z4776 u12 12),Z581,Z581⟩,⟨Z1447,(R Z5425 u27 27),Z1447,Z1447⟩,⟨(R (R Z2345 u110 110) u125 125),Z6912,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3522,(R Z7508 u44 44),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z740 71),(R Z4917 u20 20),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1726 36),Z5560,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7047,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3789,(R Z7701 u44 44),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R (R Z7728 u44 44) u52 52),(R u1 Z12 1)⟩,⟨(R Z807 u96 96),(R Z4962 u27 27),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1802,Z5720,Z1802,Z1802⟩,⟨(R (R Z2665 u113 113) u123 123),Z7107,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩⟩,⟨⟨(R Z298 u66 66),Z4242,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1015,(R Z5149 u20 20),Z1015,Z1015⟩,⟨(R u7 Z1996 7),Z6003,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2925 u118 118) u128 128),Z7266,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z436,Z4603,Z436,Z436⟩,⟨Z1177,(R Z5368 u26 26),Z1177,Z1177⟩,⟨Z2207,Z6848,Z2207,Z2207⟩,⟨Z3384,Z7423,Z3384,Z3384⟩⟩,⟨⟨Z625,(R (R Z4806 u12 12) u27 27),Z625,Z625⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5474 u27 27),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2429,(R Z6944 u52 52),Z2429,Z2429⟩,⟨Z3647,(R Z7584 u44 44),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R Z7785 u52 52),(R u1 Z36 1)⟩,⟨Z864,Z5048,Z864,Z864⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z5756,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨Z2761,Z7145,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z321 71),(R Z4287 u26 26),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1058,(R Z5199 u26 26),Z1058,Z1058⟩,⟨(R u36 Z2041 36),(R Z6623 u52 52),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R (R (R u121 (R Z2964 u113 113) 121) u122 122) u123 123) u125 125),(R (R Z7288 u44 44) u52 52),(R (R (R (R u121 (R Z2964 u113 113) 121) u122 122) u123 123) u125 125),(R (R (R (R u121 (R Z2964 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R Z490 u66 66),Z4698,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R Z1233 u96 96),(R Z5386 u26 26),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2238 u123 123),(R Z6874 u44 44),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3441,Z7461,Z3441,Z3441⟩⟩,⟨⟨Z657,(R Z4861 u12 12),Z657,Z657⟩,⟨(R Z1602 u96 96),(R Z5496 u27 27),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2450,Z6984,Z2450,Z2450⟩,⟨Z3710,(R (R Z7628 u44 44) u52 52),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4016 u12 12),(R Z7825 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z913 u66 66),(R (R Z5074 u20 20) u26 26),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1919,Z5791,Z1919,Z1919⟩,⟨Z2851,Z7179,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z338 7),(R Z4336 u27 27),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1103,Z5276,Z1103,Z1103⟩,⟨(R Z2078 u100 100),Z6742,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z3232 u64 64),Z7311,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z535,(R (R (R Z4752 u12 12) u20 20) u26 26),Z535,Z535⟩,⟨Z1322,(R Z5405 u26 26),Z1322,Z1322⟩,⟨Z2310,Z6895,Z2310,Z2310⟩,⟨Z3489,(R Z7479 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z710 7),(R Z4886 u12 12),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),Z5544,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7018 u44 44),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3756,Z7673,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4096,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z954,(R (R Z5095 u20 20) u27 27),Z954,Z954⟩,⟨Z1957,Z5822,Z1957,Z1957⟩,⟨Z2869,Z7227,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z370 71),Z4410,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),(R (R Z5324 u26 26) u27 27),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R Z6789 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,(R Z7375 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z590,(R (R Z4785 u12 12) u26 26),Z590,Z590⟩,⟨(R Z1470 u30 30),(R Z5454 u27 27),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2402,Z6920,Z2402,Z2402⟩,⟨Z3534,(R Z7518 u44 44),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z748 71),(R Z4941 u26 26),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,Z5566,Z1743,Z1743⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),Z7059,(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩,⟨Z3805,Z7707,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,Z7770,(R u1 Z17 1)⟩,⟨Z811,Z4975,Z811,Z811⟩,⟨(R Z1813 u100 100),Z5729,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2705,Z7117,Z2705,Z2705⟩⟩,⟨⟨(R u7 Z306 7),(R Z4258 u26 26),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1021 u92 92),(R Z5157 u20 20),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2012 71),Z6067,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2930 u118 118) u128 128),Z7271,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4630,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1205 u20 20),(R Z5373 u26 26),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2214 u44 44),(R Z6852 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3390,Z7436,Z3390,Z3390⟩⟩,⟨⟨Z635,(R (R Z4810 u12 12) u27 27),Z635,Z635⟩,⟨(R u32 Z1556 32),(R Z5478 u27 27),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2433,Z6953,Z2433,Z2433⟩,⟨Z3656,Z7606,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3911 u26 26),(R (R Z7792 u44 44) u52 52),(R u1 Z40 1)⟩,⟨(R Z887 u20 20),(R (R Z5058 u20 20) u27 27),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,Z5768,Z1893,Z1893⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),Z7153,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4295 u26 26),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1070,(R Z5204 u26 26),Z1070,Z1070⟩,⟨(R u36 Z2048 36),(R Z6683 u52 52),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z3029 57),Z7295,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4710,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u121 Z1265 121),(R Z5391 u26 26),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2269,(R Z6880 u44 44),Z2269,Z2269⟩,⟨Z3447,Z7465,Z3447,Z3447⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4870 u12 12),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5502 u27 27),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2454,(R Z6988 u44 44),Z2454,Z2454⟩,⟨Z3716,Z7635,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4031 u12 12),Z7831,(R (R Z162 u12 12) u20 20)⟩,⟨Z917,(R (R Z5080 u20 20) u26 26),Z917,Z917⟩,⟨Z1923,Z5797,Z1923,Z1923⟩,⟨Z2855,Z7193,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z342 7),(R Z4344 u27 27),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1108,Z5287,Z1108,Z1108⟩,⟨Z2083,(R Z6760 u44 44),Z2083,Z2083⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z7328 u44 44),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z543,(R (R Z4761 u12 12) u20 20),Z543,Z543⟩,⟨Z1379,(R Z5411 u26 26),Z1379,Z1379⟩,⟨(R Z2320 u46 46),(R Z6899 u52 52),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3500,(R (R Z7484 u44 44) u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z719 7),(R Z4897 u12 12),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),Z5548,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z7024,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3760,Z7677,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z263,Z4112,Z263,Z263⟩,⟨Z966,(R (R Z5099 u20 20) u27 27),Z966,Z966⟩,⟨(R (R Z1974 u110 110) u118 118),Z5831,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2875,Z7240,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z392 1),Z4535,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R Z5332 u26 26),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6800,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3341,(R Z7384 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4791 u12 12) u26 26),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u94 Z1476 94),(R Z5460 u27 27),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2407,Z6926,Z2407,Z2407⟩,⟨Z3591,(R Z7535 u44 44),Z3591,Z3591⟩⟩,⟨⟨Z758,(R Z4945 u26 26),Z758,Z758⟩,⟨(R (R Z1760 u66 66) u100 100),Z5574,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R Z2634 u52 52),Z7063,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3821,Z7712,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,Z7776,(R u65 Z27 65)⟩,⟨(R u1 Z830 1),Z5011,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1817,Z5742,Z1817,Z1817⟩,⟨(R (R Z2717 u100 100) u124 124),Z7123,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4274 u26 26),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1032,(R Z5164 u20 20),Z1032,Z1032⟩,⟨(R u71 Z2019 71),Z6247,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),(R Z7279 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z470,Z4640,Z470,Z470⟩,⟨Z1220,(R Z5377 u26 26),Z1220,Z1220⟩,⟨Z2220,Z6863,Z2220,Z2220⟩,⟨Z3417,(R Z7442 u52 52),Z3417,Z3417⟩⟩,⟨⟨Z646,(R Z4820 u12 12),Z646,Z646⟩,⟨Z1591,(R Z5484 u27 27),Z1591,Z1591⟩,⟨Z2438,(R Z6957 u52 52),Z2438,Z2438⟩,⟨Z3668,(R Z7614 u44 44),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3980 u12 12) u20 20),Z7802,(R u1 Z44 1)⟩,⟨Z892,(R Z5064 u20 20),Z892,Z892⟩,⟨Z1898,Z5779,Z1898,Z1898⟩,⟨Z2827,(R Z7159 u44 44),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z330 71),(R Z4300 u26 26),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1075,(R Z5217 u27 27),Z1075,Z1075⟩,⟨Z2058,Z6716,Z2058,Z2058⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7300,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4735 u12 12) u26 26),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u121 Z1274 121),(R Z5396 u26 26),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6886,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3454,Z7471,Z3454,Z3454⟩⟩,⟨⟨(R u94 Z684 94),(R Z4876 u12 12),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5532,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7001,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3733,(R Z7641 u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4052 u20 20),(R Z7839 u44 44),(R (R Z190 u66 66) u100 100)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z5084 u20 20) u26 26),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1931,Z5806,Z1931,Z1931⟩,⟨Z2859,Z7197,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z362 71),(R Z4360 u27 27),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1116 94),(R (R Z5316 u26 26) u27 27),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u57 Z2099 57),Z6770,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3263 u123 123) u125 125),Z7344,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨Z574,(R (R Z4768 u12 12) u26 26),Z574,Z574⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z5420 u27 27),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z2336,Z6905,Z2336,Z2336⟩,⟨Z3506,Z7501,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z725 7),(R Z4910 u20 20),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1714 36),Z5553,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2570,(R Z7029 u52 52),Z2570,Z2570⟩,⟨Z3778,(R Z7684 u44 44),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4130 u20 20) u27 27),Z270,Z270⟩,⟨Z999,(R Z5114 u20 20),Z999,Z999⟩,⟨(R u7 Z1981 7),Z5838,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,(R Z7244 u44 44),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z418 65),Z4556,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),(R Z5336 u26 26),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2166,(R Z6814 u44 44),Z2166,Z2166⟩,⟨Z3355,(R (R Z7393 u44 44) u52 52),Z3355,Z3355⟩⟩,⟨⟨Z602,(R (R Z4795 u12 12) u26 26),Z602,Z602⟩,⟨Z1485,(R Z5465 u27 27),Z1485,Z1485⟩,⟨Z2414,Z6934,Z2414,Z2414⟩,⟨Z3596,(R Z7553 u44 44),Z3596,Z3596⟩⟩,⟨⟨Z785,(R Z4949 u26 26),Z785,Z785⟩,⟨(R (R Z1764 u66 66) u100 100),Z5580,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨Z2645,Z7074,Z2645,Z2645⟩,⟨Z3827,Z7718,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R Z7723 u44 44),(R u1 Z5 1)⟩,⟨Z799,(R Z4958 u27 27),Z799,Z799⟩,⟨(R u36 Z1773 36),Z5716,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2661 u113 113) u123 123),(R Z7080 u52 52),(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩⟩,⟨⟨(R Z295 u66 66),(R Z4179 u20 20),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1008,(R Z5145 u20 20),Z1008,Z1008⟩,⟨(R u7 Z1992 7),Z5859,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2911,(R Z7261 u44 44),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z428 65),Z4590,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),(R Z5365 u26 26),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6833,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3376,(R Z7407 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z620,(R (R Z4803 u12 12) u27 27),Z620,Z620⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5470 u27 27),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2426,Z6940,Z2426,Z2426⟩,⟨Z3620,(R (R Z7562 u44 44) u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,Z7782,(R u65 Z32 65)⟩,⟨(R u65 Z851 65),Z5026,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5753,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R Z2741 u54 54),Z7139,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4284 u26 26),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1053,(R Z5182 u20 20),Z1053,Z1053⟩,⟨Z2032,Z6511,Z2032,Z2032⟩,⟨(R u57 Z2947 57),(R Z7285 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z482,Z4672,Z482,Z482⟩,⟨(R Z1230 u96 96),(R Z5383 u26 26),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2230,Z6871,Z2230,Z2230⟩,⟨Z3427,Z7456,Z3427,Z3427⟩⟩,⟨⟨Z652,(R Z4850 u12 12),Z652,Z652⟩,⟨Z1598,(R Z5490 u27 27),Z1598,Z1598⟩,⟨Z2446,(R Z6978 u44 44),Z2446,Z2446⟩,⟨Z3696,Z7622,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3992 u12 12) u27 27),(R (R Z7813 u44 44) u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,(R Z5069 u20 20),Z905,Z905⟩,⟨Z1905,Z5787,Z1905,Z1905⟩,⟨Z2848,(R (R Z7168 u44 44) u52 52),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z335 7),(R Z4330 u27 27),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1088,Z5231,Z1088,Z1088⟩,⟨Z2072,(R Z6727 u44 44),Z2072,Z2072⟩,⟨Z3211,(R Z7305 u52 52),Z3211,Z3211⟩⟩,⟨⟨Z526,(R Z4747 u12 12),Z526,Z526⟩,⟨Z1282,(R Z5402 u26 26),Z1282,Z1282⟩,⟨(R (R Z2294 u100 100) u124 124),Z6892,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3471,Z7476,Z3471,Z3471⟩⟩,⟨⟨(R Z700 u110 110),(R Z4882 u12 12),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1672 1),Z5539,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,(R Z7012 u44 44),Z2489,Z2489⟩,⟨Z3752,(R Z7665 u52 52),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4084,(R (R Z7851 u44 44) u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z948,(R (R Z5092 u20 20) u27 27),Z948,Z948⟩,⟨(R (R Z1950 u46 46) u54 54),Z5815,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2865,Z7209,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z367 71),Z4403,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1135 7),(R (R Z5321 u26 26) u27 27),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),Z6786,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3322,(R Z7366 u44 44),Z3322,Z3322⟩⟩,⟨⟨Z583,(R Z4777 u12 12),Z583,Z583⟩,⟨Z1461,(R Z5426 u27 27),Z1461,Z1461⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6913 u44 44),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3524,Z7509,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z742 71),(R Z4918 u20 20),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1727 36),Z5561,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2602,(R Z7049 u44 44),Z2602,Z2602⟩,⟨Z3791,(R Z7703 u52 52),Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R Z7729 u44 44),(R u1 Z13 1)⟩,⟨(R Z808 u96 96),(R Z4963 u27 27),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1803,Z5722,Z1803,Z1803⟩,⟨Z2693,Z7111,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z302 7),Z4244,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1017 u92 92),(R Z5151 u20 20),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1997 7),Z6007,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2926 u118 118) u128 128),Z7267,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z440,Z4610,Z440,Z440⟩,⟨Z1182,(R Z5369 u26 26),Z1182,Z1182⟩,⟨(R Z2210 u44 44),Z6849,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3385,Z7428,Z3385,Z3385⟩⟩,⟨⟨Z626,(R (R Z4807 u12 12) u27 27),Z626,Z626⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5475 u27 27),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2430,Z6947,Z2430,Z2430⟩,⟨Z3649,Z7597,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R Z7787 u44 44),(R u1 Z37 1)⟩,⟨Z871,Z5050,Z871,Z871⟩,⟨Z1871,Z5757,Z1871,Z1871⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),Z7146,(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4288 u26 26),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1062,(R Z5201 u26 26),Z1062,Z1062⟩,⟨(R u36 Z2042 36),(R Z6639 u44 44),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u60 (R u57 Z3019 57) 60),(R Z7289 u44 44),(R u60 (R u57 Z3019 57) 60),(R u60 (R u57 Z3019 57) 60)⟩⟩,⟨⟨(R Z491 u66 66),Z4699,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R Z1234 u96 96),(R Z5387 u26 26),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2239 u123 123),(R Z6876 u52 52),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3443,Z7462,Z3443,Z3443⟩⟩,⟨⟨Z663,(R Z4863 u12 12),Z663,Z663⟩,⟨(R Z1603 u96 96),(R Z5498 u27 27),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2451,Z6985,Z2451,Z2451⟩,⟨Z3712,(R Z7629 u44 44),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4018 u12 12),(R Z7827 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z914 u66 66),(R (R Z5077 u20 20) u26 26),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1920,Z5793,Z1920,Z1920⟩,⟨Z2852,Z7182,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z339 7),(R Z4338 u27 27),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u94 Z1104 94),Z5279,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R Z2079 u100 100),(R Z6744 u44 44),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z3233 u64 64),Z7314,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z538,(R (R (R Z4753 u12 12) u20 20) u27 27),Z538,Z538⟩,⟨(R u94 Z1331 94),(R Z5407 u26 26),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2316 u46 46),Z6896,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3491,Z7480,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z713 7),(R Z4888 u12 12),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),Z5545,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7021,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3757,(R Z7674 u44 44),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4103,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z958,(R (R Z5096 u20 20) u27 27),Z958,Z958⟩,⟨Z1963,Z5823,Z1963,Z1963⟩,⟨Z2872,Z7232,Z2872,Z2872⟩⟩,⟨⟨Z386,Z4412,Z386,Z386⟩,⟨(R u7 Z1143 7),(R (R Z5326 u26 26) u27 27),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z6794,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,Z7377,Z3328,Z3328⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4788 u12 12) u26 26),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1471 u30 30),(R Z5457 u27 27),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2403,Z6923,Z2403,Z2403⟩,⟨Z3545,(R Z7520 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z749 71),(R Z4942 u26 26),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,Z5571,Z1744,Z1744⟩,⟨(R (R Z2612 u118 118) u122 122),Z7060,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3806,(R Z7708 u44 44),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,Z7771,(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z4978,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1814 u100 100),Z5732,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2713 u100 100) u124 124),Z7120,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4260 u26 26),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1022 u92 92),(R Z5159 u20 20),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2013 71),(R Z6087 u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2938 57),Z7272,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4631,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1209,(R Z5374 u26 26),Z1209,Z1209⟩,⟨Z2216,(R Z6854 u52 52),Z2216,Z2216⟩,⟨Z3412,Z7437,Z3412,Z3412⟩⟩,⟨⟨Z638,(R (R Z4812 u12 12) u27 27),Z638,Z638⟩,⟨(R u32 Z1557 32),(R Z5480 u27 27),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2434,Z6954,Z2434,Z2434⟩,⟨Z3658,(R Z7608 u44 44),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3914 u27 27),(R Z7794 u52 52),(R u1 Z41 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5059 u20 20),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1894,Z5769,Z1894,Z1894⟩,⟨(R (R Z2771 u113 113) u125 125),(R Z7154 u44 44),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4296 u26 26),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1072,(R Z5213 u27 27),Z1072,Z1072⟩,⟨(R u36 Z2049 36),(R (R Z6695 u44 44) u52 52),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u57 Z3030 57),Z7296,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4712,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1268 121),(R Z5392 u26 26),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2272,(R Z6881 u52 52),Z2272,Z2272⟩,⟨Z3449,Z7468,Z3449,Z3449⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4871 u12 12),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5503 u27 27),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2463,Z6989,Z2463,Z2463⟩,⟨Z3719,Z7637,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z184,(R Z4032 u12 12),(R Z7833 u44 44),Z184⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z5081 u20 20) u26 26),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1924,Z5801,Z1924,Z1924⟩,⟨Z2856,Z7194,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z343 7),(R Z4346 u27 27),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u94 Z1110 94),Z5298,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u57 Z2086 57),Z6761,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z7332,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z544,(R (R Z4762 u12 12) u20 20),Z544,Z544⟩,⟨Z1381,(R Z5412 u26 26),Z1381,Z1381⟩,⟨Z2321,Z6900,Z2321,Z2321⟩,⟨Z3501,(R Z7485 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),(R Z4904 u20 20),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z5550,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),(R Z7025 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3762,(R Z7678 u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z267,(R Z4124 u20 20),Z267,Z267⟩,⟨Z968,(R (R Z5101 u20 20) u27 27),Z968,Z968⟩,⟨(R (R Z1975 u110 110) u118 118),Z5832,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2876,Z7241,Z2876,Z2876⟩⟩,⟨⟨(R u1 Z398 1),Z4542,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R Z5333 u26 26),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6802 u44 44),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3351,(R Z7386 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4792 u12 12) u26 26),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u94 Z1478 94),(R Z5461 u27 27),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2408,Z6927,Z2408,Z2408⟩,⟨Z3593,Z7540,Z3593,Z3593⟩⟩,⟨⟨(R u32 Z761 32),(R Z4946 u26 26),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R (R Z1761 u66 66) u100 100),Z5576,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R Z2635 u52 52),(R Z7064 u44 44),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3823,Z7713,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,Z7777,(R u65 Z28 65)⟩,⟨(R u65 Z840 65),Z5016,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1819 36),Z5744,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2718 u100 100) u124 124),(R Z7124 u44 44),(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4276 u26 26),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1044,(R Z5165 u20 20),Z1044,Z1044⟩,⟨(R u71 Z2021 71),Z6315,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2942 57),Z7280,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z473,Z4646,Z473,Z473⟩,⟨Z1221,(R Z5378 u26 26),Z1221,Z1221⟩,⟨Z2222,(R Z6865 u44 44),Z2222,Z2222⟩,⟨Z3418,Z7443,Z3418,Z3418⟩⟩,⟨⟨Z647,(R Z4822 u12 12),Z647,Z647⟩,⟨Z1592,(R Z5485 u27 27),Z1592,Z1592⟩,⟨Z2439,Z6965,Z2439,Z2439⟩,⟨Z3672,Z7618,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3984 u12 12),(R Z7804 u44 44),(R u1 Z45 1)⟩,⟨Z894,(R Z5065 u20 20),Z894,Z894⟩,⟨Z1899,Z5780,Z1899,Z1899⟩,⟨Z2830,(R Z7161 u52 52),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z331 71),(R Z4309 u26 26),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1076,(R Z5218 u27 27),Z1076,Z1076⟩,⟨Z2059,Z6717,Z2059,Z2059⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7301,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z520,(R (R Z4736 u12 12) u27 27),Z520,Z520⟩,⟨(R u121 Z1276 121),(R Z5397 u26 26),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2290 u100 100),Z6887,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3456,(R Z7472 u52 52),Z3456,Z3456⟩⟩,⟨⟨Z689,(R Z4877 u12 12),Z689,Z689⟩,⟨Z1659,Z5535,Z1659,Z1659⟩,⟨(R (R Z2479 u44 44) u64 64),Z7003,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3735,Z7652,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z4058 u26 26),(R (R Z7844 u44 44) u52 52),(R (R Z191 u66 66) u100 100)⟩,⟨(R Z943 u27 27),(R (R Z5085 u20 20) u26 26),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1937,Z5807,Z1937,Z1937⟩,⟨Z2860,(R Z7198 u44 44),Z2860,Z2860⟩⟩,⟨⟨(R u71 Z363 71),(R Z4366 u27 27),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1119 94),(R (R Z5317 u26 26) u27 27),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u121 Z2112 121),Z6773,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3317,Z7347,Z3317,Z3317⟩⟩,⟨⟨Z576,(R (R Z4769 u12 12) u27 27),Z576,Z576⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5421 u27 27),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2339,Z6906,Z2339,Z2339⟩,⟨Z3517,Z7503,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z733 71),(R Z4912 u20 20),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1720,Z5556,Z1720,Z1720⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7031 u44 44),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3780,(R Z7685 u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z288,(R Z4156 u20 20),Z288,Z288⟩,⟨Z1000,(R Z5138 u20 20),Z1000,Z1000⟩,⟨(R u7 Z1984 7),Z5846,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7246 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4564,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),(R Z5337 u26 26),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z6818,Z2171,Z2171⟩,⟨Z3357,(R Z7394 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z605,(R (R Z4796 u12 12) u26 26),Z605,Z605⟩,⟨Z1487,(R Z5466 u27 27),Z1487,Z1487⟩,⟨Z2415,Z6935,Z2415,Z2415⟩,⟨Z3610,Z7554,Z3610,Z3610⟩⟩,⟨⟨Z788,(R Z4951 u26 26),Z788,Z788⟩,⟨Z1765,Z5581,Z1765,Z1765⟩,⟨Z2646,Z7075,Z2646,Z2646⟩,⟨Z3829,(R Z7719 u44 44),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3839,Z7726,(R u1 Z6 1)⟩,⟨Z802,(R Z4960 u27 27),Z802,Z802⟩,⟨Z1777,Z5718,Z1777,Z1777⟩,⟨(R (R Z2663 u113 113) u123 123),(R Z7091 u44 44),(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩⟩,⟨⟨(R Z296 u66 66),(R Z4192 u26 26),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1009,(R Z5147 u20 20),Z1009,Z1009⟩,⟨(R u7 Z1993 7),Z5863,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2914,Z7262,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z430 65),Z4592,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),(R Z5366 u26 26),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6834,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3378,Z7417,Z3378,Z3378⟩⟩,⟨⟨Z621,(R (R Z4804 u12 12) u27 27),Z621,Z621⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5472 u27 27),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2427,Z6941,Z2427,Z2427⟩,⟨Z3644,Z7572,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,(R Z7783 u44 44),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z5028,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z5754,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R Z2743 u54 54),(R Z7141 u44 44),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4285 u26 26),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1054,(R Z5186 u20 20),Z1054,Z1054⟩,⟨(R u36 Z2035 36),(R Z6587 u44 44),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7286,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R Z487 u66 66),Z4680,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨Z1231,(R Z5384 u26 26),Z1231,Z1231⟩,⟨Z2233,(R Z6872 u52 52),Z2233,Z2233⟩,⟨Z3428,(R Z7457 u44 44),Z3428,Z3428⟩⟩,⟨⟨Z653,(R Z4852 u12 12),Z653,Z653⟩,⟨(R Z1600 u96 96),(R Z5493 u27 27),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2448,(R Z6980 u52 52),Z2448,Z2448⟩,⟨Z3707,(R Z7623 u44 44),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3996 u12 12),(R Z7814 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨Z908,(R Z5072 u20 20),Z908,Z908⟩,⟨Z1911,Z5789,Z1911,Z1911⟩,⟨Z2849,(R Z7169 u44 44),Z2849,Z2849⟩⟩,⟨⟨(R u7 Z336 7),(R Z4332 u27 27),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5234,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2076,Z6732,Z2076,Z2076⟩,⟨Z3228,Z7308,Z3228,Z3228⟩⟩,⟨⟨Z529,(R Z4750 u12 12),Z529,Z529⟩,⟨(R u94 Z1319 94),(R Z5403 u26 26),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2295,Z6893,Z2295,Z2295⟩,⟨Z3472,(R Z7477 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z705,(R Z4883 u12 12),Z705,Z705⟩,⟨(R u1 Z1674 1),Z5541,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2498,Z7016,Z2498,Z2498⟩,⟨Z3753,Z7667,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4088,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z950,(R (R Z5093 u20 20) u27 27),Z950,Z950⟩,⟨Z1951,Z5818,Z1951,Z1951⟩,⟨Z2866,(R Z7211 u44 44),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z368 71),Z4404,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),(R (R Z5322 u26 26) u27 27),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),Z6787,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3323,Z7367,Z3323,Z3323⟩⟩,⟨⟨Z585,(R Z4778 u12 12),Z585,Z585⟩,⟨Z1464,(R Z5427 u27 27),Z1464,Z1464⟩,⟨(R Z2347 u125 125),Z6917,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3525,(R Z7510 u52 52),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4937 u26 26) u27 27),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,Z5562,Z1729,Z1729⟩,⟨(R (R (R Z2607 u113 113) u118 118) u122 122),Z7053,(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R (R Z2607 u113 113) u118 118) u122 122)⟩,⟨Z3801,Z7705,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R Z7730 u52 52),(R u1 Z14 1)⟩,⟨(R Z809 u96 96),Z4969,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1805,Z5724,Z1805,Z1805⟩,⟨Z2696,Z7112,Z2696,Z2696⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4254 u26 26) u27 27),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1018 u92 92),(R Z5153 u20 20),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u71 Z2007 71),(R Z6015 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2927 u118 118),(R Z7268 u44 44),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z447,Z4612,Z447,Z447⟩,⟨(R u32 Z1184 32),(R Z5370 u26 26),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2212 u44 44),Z6850,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3386,(R Z7430 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z629,(R (R Z4808 u12 12) u27 27),Z629,Z629⟩,⟨Z1553,(R Z5476 u27 27),Z1553,Z1553⟩,⟨Z2431,Z6948,Z2431,Z2431⟩,⟨Z3651,Z7599,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R Z7789 u52 52),(R u1 Z38 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z5051,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1879,Z5761,Z1879,Z1879⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),(R Z7148 u44 44),(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4292 u26 26),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1064,(R Z5202 u26 26),Z1064,Z1064⟩,⟨Z2044,(R Z6647 u52 52),Z2044,Z2044⟩,⟨(R u60 (R u57 Z3020 57) 60),Z7293,(R u60 (R u57 Z3020 57) 60),(R u60 (R u57 Z3020 57) 60)⟩⟩,⟨⟨(R Z492 u66 66),Z4700,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1235,(R Z5389 u26 26),Z1235,Z1235⟩,⟨(R Z2240 u123 123),(R Z6878 u44 44),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3445,Z7463,Z3445,Z3445⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4868 u12 12),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1604 u96 96),(R Z5499 u27 27),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2452,Z6986,Z2452,Z2452⟩,⟨Z3713,(R Z7630 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4020 u12 12),(R (R Z7828 u44 44) u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z915 u66 66),(R (R Z5078 u20 20) u26 26),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1921,Z5795,Z1921,Z1921⟩,⟨Z2853,(R Z7184 u44 44),Z2853,Z2853⟩⟩,⟨⟨(R u7 Z340 7),(R Z4340 u27 27),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1105,Z5282,Z1105,Z1105⟩,⟨(R Z2081 u100 100),Z6750,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z3234 u64 64),(R Z7316 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z540,(R (R Z4754 u12 12) u20 20),Z540,Z540⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5408 u26 26),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R Z2318 u46 46),(R Z6897 u44 44),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3495,(R Z7481 u52 52),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z714 7),(R Z4889 u12 12),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),Z5546,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2505 u128 128),Z7022,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3758,Z7675,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4104,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z961,(R (R Z5097 u20 20) u27 27),Z961,Z961⟩,⟨(R (R Z1971 u110 110) u118 118),Z5828,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2873,(R Z7234 u44 44),Z2873,Z2873⟩⟩,⟨⟨Z387,Z4420,Z387,Z387⟩,⟨(R u7 Z1145 7),(R Z5329 u26 26),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2131,Z6795,Z2131,Z2131⟩,⟨Z3335,(R Z7379 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z594,(R (R Z4789 u12 12) u26 26),Z594,Z594⟩,⟨(R Z1472 u30 30),(R Z5458 u27 27),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2404,Z6924,Z2404,Z2404⟩,⟨Z3546,Z7531,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z751 71),(R Z4943 u26 26),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z5572,Z1746,Z1746⟩,⟨Z2613,Z7061,Z2613,Z2613⟩,⟨Z3808,(R Z7710 u52 52),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R Z7772 u44 44),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z5003,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u100 100),Z5733,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2714 u124 124),Z7121,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4270 u26 26),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1023,(R Z5160 u20 20),Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R Z6095 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),Z7275,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z467,Z4632,Z467,Z467⟩,⟨Z1212,(R Z5375 u26 26),Z1212,Z1212⟩,⟨Z2217,(R Z6859 u44 44),Z2217,Z2217⟩,⟨Z3413,Z7438,Z3413,Z3413⟩⟩,⟨⟨Z641,(R Z4818 u12 12),Z641,Z641⟩,⟨(R Z1579 u27 27),(R Z5481 u27 27),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2435,(R Z6955 u44 44),Z2435,Z2435⟩,⟨Z3663,(R Z7610 u52 52),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3955,(R Z7799 u44 44),(R u1 Z42 1)⟩,⟨(R (R Z890 u20 20) u26 26),(R Z5062 u20 20),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨Z1895,Z5776,Z1895,Z1895⟩,⟨Z2825,Z7157,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),(R Z4297 u26 26),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1073,(R Z5214 u27 27),Z1073,Z1073⟩,⟨Z2050,Z6713,Z2050,Z2050⟩,⟨(R u57 Z3032 57),Z7298,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z4728,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u121 Z1270 121),(R Z5393 u26 26),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2275,Z6884,Z2275,Z2275⟩,⟨Z3451,Z7469,Z3451,Z3451⟩⟩,⟨⟨Z679,(R Z4872 u12 12),Z679,Z679⟩,⟨(R u32 Z1614 32),(R Z5505 u27 27),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6990 u52 52),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3721,Z7638,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4036 u12 12),(R Z7837 u44 44),(R Z188 u66 66)⟩,⟨(R Z940 u20 20),(R (R Z5082 u20 20) u26 26),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1925,Z5802,Z1925,Z1925⟩,⟨Z2857,Z7195,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z344 7),(R Z4349 u27 27),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1113 94),Z5304,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u57 Z2089 57),Z6764,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z7337,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z545,(R (R Z4764 u12 12) u20 20),Z545,Z545⟩,⟨Z1384,(R Z5414 u26 26),Z1384,Z1384⟩,⟨Z2332,Z6901,Z2332,Z2332⟩,⟨Z3503,(R Z7486 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4905 u20 20) u26 26),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1706 u113 113),Z5551,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u57 Z2518 57),Z7026,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3763,(R Z7682 u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4126 u20 20) u26 26),Z268,Z268⟩,⟨Z969,(R Z5106 u20 20),Z969,Z969⟩,⟨(R (R Z1976 u110 110) u118 118),Z5834,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2877,Z7242,Z2877,Z2877⟩⟩,⟨⟨(R u1 Z405 1),Z4543,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1158 71),(R Z5334 u26 26),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6803,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3352,(R Z7388 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4793 u12 12) u26 26),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u94 Z1481 94),(R Z5463 u27 27),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2412,(R Z6928 u44 44),Z2412,Z2412⟩,⟨Z3594,Z7546,Z3594,Z3594⟩⟩,⟨⟨(R u32 Z774 32),(R Z4947 u26 26),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R Z1762 u66 66) u100 100),Z5577,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R Z2637 u52 52),Z7070,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3824,(R Z7714 u44 44),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,(R Z7778 u44 44),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),Z5020,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1822 36),Z5746,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2719,(R Z7126 u52 52),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z315 7),(R Z4278 u26 26),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1046,(R Z5167 u20 20),Z1046,Z1046⟩,⟨(R u71 Z2022 71),(R Z6335 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2943 57),(R Z7281 u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z476,Z4648,Z476,Z476⟩,⟨Z1224,(R Z5379 u26 26),Z1224,Z1224⟩,⟨Z2224,(R Z6867 u52 52),Z2224,Z2224⟩,⟨Z3422,Z7453,Z3422,Z3422⟩⟩,⟨⟨Z649,(R Z4823 u12 12),Z649,Z649⟩,⟨Z1594,(R Z5487 u27 27),Z1594,Z1594⟩,⟨Z2441,(R Z6967 u44 44),Z2441,Z2441⟩,⟨Z3675,(R Z7619 u44 44),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3986 u12 12) u26 26),(R Z7808 u44 44),Z88⟩,⟨Z897,(R Z5066 u20 20),Z897,Z897⟩,⟨Z1900,Z5782,Z1900,Z1900⟩,⟨Z2831,Z7162,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z332 71),(R Z4314 u27 27),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1077,(R Z5219 u27 27),Z1077,Z1077⟩,⟨Z2064,Z6719,Z2064,Z2064⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7302,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z522,(R Z4742 u12 12),Z522,Z522⟩,⟨(R u121 Z1277 121),(R Z5398 u26 26),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2291 u124 124),Z6888,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3458,Z7473,Z3458,Z3458⟩⟩,⟨⟨(R u94 Z690 94),(R Z4878 u12 12),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u1 Z1663 1),Z5536,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7005 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3738,Z7654,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z194,(R Z4060 u26 26),(R Z7846 u52 52),Z194⟩,⟨Z944,(R (R Z5087 u20 20) u26 26),Z944,Z944⟩,⟨(R (R Z1945 u46 46) u54 54),Z5808,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2862,(R Z7200 u52 52),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z364 71),(R Z4368 u27 27),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1125 u118 118),(R (R Z5318 u26 26) u27 27),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2115 121),(R Z6775 u44 44),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,(R Z7349 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z577,(R Z4773 u12 12),Z577,Z577⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z5422 u27 27),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6909,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3519,Z7506,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z736 71),(R Z4913 u20 20),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1723 36),Z5558,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7032 u44 44) u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3782,Z7697,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z289,(R Z4168 u20 20),Z289,Z289⟩,⟨Z1002,(R Z5139 u20 20),Z1002,Z1002⟩,⟨(R u7 Z1986 7),Z5853,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7247,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4571,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),(R Z5339 u26 26),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,Z6823,Z2177,Z2177⟩,⟨Z3372,(R Z7395 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z609,(R (R Z4798 u12 12) u26 26),Z609,Z609⟩,⟨(R Z1499 u125 125),(R Z5467 u27 27),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2420,Z6937,Z2420,Z2420⟩,⟨Z3613,(R Z7555 u52 52),Z3613,Z3613⟩⟩,⟨⟨Z791,(R Z4955 u27 27),Z791,Z791⟩,⟨(R u36 Z1767 36),Z5583,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2649,Z7076,Z2649,Z2649⟩,⟨Z3830,Z7720,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R Z7727 u44 44),(R u1 Z7 1)⟩,⟨(R Z805 u96 96),(R Z4961 u27 27),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1791,Z5719,Z1791,Z1791⟩,⟨(R Z2664 u123 123),Z7101,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨Z297,Z4235,Z297,Z297⟩,⟨Z1012,(R Z5148 u20 20),Z1012,Z1012⟩,⟨(R u7 Z1995 7),Z5870,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2923,(R Z7263 u52 52),Z2923,Z2923⟩⟩,⟨⟨(R u65 Z431 65),Z4600,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),(R Z5367 u26 26),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2189,(R Z6835 u44 44),Z2189,Z2189⟩,⟨Z3382,(R Z7419 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z623,(R (R Z4805 u12 12) u27 27),Z623,Z623⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5473 u27 27),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2428,(R Z6942 u44 44),Z2428,Z2428⟩,⟨Z3645,Z7582,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3879,Z7784,(R (R u65 Z34 65) u66 66)⟩,⟨(R Z859 u113 113),Z5042,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z5755,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R Z2744 u54 54),(R Z7143 u52 52),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4286 u26 26),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1056,(R Z5198 u26 26),Z1056,Z1056⟩,⟨Z2038,Z6611,Z2038,Z2038⟩,⟨(R u121 Z2963 121),(R Z7287 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z488 u66 66),Z4695,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R Z1232 u96 96),(R Z5385 u26 26),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2236 u123 123),Z6873,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3430,(R Z7459 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z654,(R Z4856 u12 12),Z654,Z654⟩,⟨(R Z1601 u96 96),(R Z5494 u27 27),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2449,Z6981,Z2449,Z2449⟩,⟨Z3708,(R Z7627 u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4008 u12 12),(R Z7823 u44 44),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z911 u66 66),(R (R (R Z5073 u20 20) u26 26) u27 27),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1914,Z5790,Z1914,Z1914⟩,⟨Z2850,Z7173,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z337 7),(R Z4334 u27 27),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5272,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2077 u100 100),Z6733,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3231,Z7309,Z3231,Z3231⟩⟩,⟨⟨Z531,(R (R Z4751 u12 12) u20 20),Z531,Z531⟩,⟨(R u94 Z1320 94),(R Z5404 u26 26),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2308,Z6894,Z2308,Z2308⟩,⟨Z3488,Z7478,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z707 7),(R Z4885 u12 12),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1675 1),Z5543,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7017,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3754,Z7668,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4092,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z952,(R (R Z5094 u20 20) u27 27),Z952,Z952⟩,⟨Z1954,Z5820,Z1954,Z1954⟩,⟨Z2868,Z7221,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z369 71),Z4408,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1139 7),(R (R Z5323 u26 26) u27 27),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),Z6788,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3325,(R Z7368 u52 52),Z3325,Z3325⟩⟩,⟨⟨Z587,(R (R (R Z4784 u12 12) u26 26) u27 27),Z587,Z587⟩,⟨(R Z1469 u30 30),(R Z5428 u27 27),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2401,Z6918,Z2401,Z2401⟩,⟨Z3531,Z7516,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z746 71),(R Z4938 u26 26),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1732,Z5565,Z1732,Z1732⟩,⟨(R (R (R Z2608 u113 113) u118 118) u122 122),Z7056,(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R (R Z2608 u113 113) u118 118) u122 122)⟩,⟨Z3803,Z7706,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,Z7769,(R u1 Z15 1)⟩,⟨(R Z810 u96 96),Z4973,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1808,Z5727,Z1808,Z1808⟩,⟨Z2699,(R Z7114 u44 44),Z2699,Z2699⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4256 u26 26) u27 27),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1020 u92 92),(R Z5156 u20 20),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2010 71),Z6031,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7269,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z458,Z4624,Z458,Z458⟩,⟨(R u32 Z1197 32),(R Z5372 u26 26),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2213 u44 44),Z6851,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3388,Z7433,Z3388,Z3388⟩⟩,⟨⟨Z632,(R (R Z4809 u12 12) u27 27),Z632,Z632⟩,⟨(R u32 Z1555 32),(R Z5477 u27 27),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2432,Z6950,Z2432,Z2432⟩,⟨Z3653,(R Z7603 u52 52),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R Z7791 u44 44),(R u1 Z39 1)⟩,⟨(R (R Z886 u20 20) u26 26),(R (R Z5057 u20 20) u26 26),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z1885,Z5763,Z1885,Z1885⟩,⟨(R (R Z2769 u118 118) u125 125),Z7152,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4294 u26 26),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1067,(R Z5203 u26 26),Z1067,Z1067⟩,⟨(R u36 Z2047 36),(R Z6675 u44 44),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u60 (R u57 Z3021 57) 60),Z7294,(R u60 (R u57 Z3021 57) 60),(R u60 (R u57 Z3021 57) 60)⟩⟩,⟨⟨Z493,Z4707,Z493,Z493⟩,⟨(R u57 Z1253 57),(R Z5390 u26 26),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2241 u123 123),(R (R Z6879 u44 44) u52 52),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3446,(R Z7464 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4869 u12 12),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1605,(R Z5500 u27 27),Z1605,Z1605⟩,⟨Z2453,Z6987,Z2453,Z2453⟩,⟨Z3715,Z7634,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z141,(R Z4024 u12 12),(R Z7830 u52 52),Z141⟩,⟨(R Z916 u66 66),(R (R Z5079 u20 20) u26 26),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1922,Z5796,Z1922,Z1922⟩,⟨Z2854,Z7185,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z341 7),(R Z4342 u27 27),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u94 Z1107 94),Z5285,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z2082 u100 100),Z6758,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3257,Z7326,Z3257,Z3257⟩⟩,⟨⟨Z541,(R (R Z4760 u12 12) u20 20),Z541,Z541⟩,⟨Z1378,(R Z5409 u26 26),Z1378,Z1378⟩,⟨(R Z2319 u46 46),Z6898,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3498,Z7482,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z716 7),(R Z4893 u12 12),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z5547,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7023 u44 44),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3759,(R Z7676 u52 52),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z247,Z4108,Z247,Z247⟩,⟨Z964,(R (R Z5098 u20 20) u27 27),Z964,Z964⟩,⟨(R Z1973 u118 118),Z5829,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2874,Z7237,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z389 1),Z4524,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),(R Z5330 u26 26),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z6799,Z2136,Z2136⟩,⟨Z3337,Z7383,Z3337,Z3337⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4790 u12 12) u26 26),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u94 Z1475 94),(R Z5459 u27 27),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2405,Z6925,Z2405,Z2405⟩,⟨Z3589,Z7533,Z3589,Z3589⟩⟩,⟨⟨Z754,(R Z4944 u26 26),Z754,Z754⟩,⟨Z1755,Z5573,Z1755,Z1755⟩,⟨Z2632,Z7062,Z2632,Z2632⟩,⟨Z3818,Z7711,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R Z7774 u52 52),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z5007,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u100 100),Z5740,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2716 u100 100) u124 124),Z7122,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4272 u26 26),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1025,(R Z5161 u20 20),Z1025,Z1025⟩,⟨(R u71 Z2018 71),(R Z6155 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z7278,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z469,Z4638,Z469,Z469⟩,⟨Z1215,(R Z5376 u26 26),Z1215,Z1215⟩,⟨Z2219,(R Z6861 u52 52),Z2219,Z2219⟩,⟨Z3415,(R Z7440 u44 44),Z3415,Z3415⟩⟩,⟨⟨Z644,(R Z4819 u12 12),Z644,Z644⟩,⟨Z1590,(R Z5483 u27 27),Z1590,Z1590⟩,⟨Z2437,Z6956,Z2437,Z2437⟩,⟨Z3665,Z7612,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3976 u12 12),(R Z7801 u52 52),(R u1 Z43 1)⟩,⟨Z891,(R Z5063 u20 20),Z891,Z891⟩,⟨Z1897,Z5778,Z1897,Z1897⟩,⟨Z2826,Z7158,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z329 71),(R Z4298 u26 26),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1074,(R Z5215 u27 27),Z1074,Z1074⟩,⟨Z2054,Z6715,Z2054,Z2054⟩,⟨(R (R u60 (R (R (R Z3092 u44 44) u52 52) u58 58) 60) u64 64),Z7299,(R (R u60 (R (R (R Z3092 u44 44) u52 52) u58 58) 60) u64 64),(R (R u60 (R (R (R Z3092 u44 44) u52 52) u58 58) 60) u64 64)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4733 u12 12) u20 20),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u121 Z1271 121),(R Z5394 u26 26),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2281,Z6885,Z2281,Z2281⟩,⟨Z3452,(R Z7470 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u94 Z681 94),(R Z4875 u12 12),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5507 u27 27),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6991,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3722,(R Z7639 u44 44),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4038 u12 12),(R (R Z7838 u44 44) u52 52),(R (R Z189 u66 66) u100 100)⟩,⟨(R (R Z941 u20 20) u27 27),(R (R Z5083 u20 20) u26 26),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1928,Z5803,Z1928,Z1928⟩,⟨Z2858,Z7196,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z361 71),(R Z4358 u27 27),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1114,(R (R Z5313 u26 26) u27 27),Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z6765,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7339 u44 44),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z573,(R (R Z4767 u12 12) u20 20),Z573,Z573⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z5416 u26 26),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2334,Z6903,Z2334,Z2334⟩,⟨Z3505,Z7495,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z723 7),(R Z4907 u20 20),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z5552,Z1712,Z1712⟩,⟨Z2560,(R Z7027 u44 44),Z2560,Z2560⟩,⟨Z3776,(R (R Z7683 u44 44) u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4128 u20 20) u26 26),Z269,Z269⟩,⟨Z997,(R Z5111 u20 20),Z997,Z997⟩,⟨Z1977,Z5836,Z1977,Z1977⟩,⟨Z2878,Z7243,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),Z4544,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),(R Z5335 u26 26),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,Z6812,Z2164,Z2164⟩,⟨Z3353,(R Z7392 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z599,(R (R Z4794 u12 12) u26 26),Z599,Z599⟩,⟨Z1484,(R Z5464 u27 27),Z1484,Z1484⟩,⟨Z2413,Z6929,Z2413,Z2413⟩,⟨Z3595,Z7552,Z3595,Z3595⟩⟩,⟨⟨(R Z780 u12 12),(R Z4948 u26 26),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1763 u66 66),Z5578,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2638 u52 52),Z7073,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3825,Z7715,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3875,Z7779,(R u65 Z30 65)⟩,⟨(R u65 Z845 65),Z5021,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1825 36),Z5747,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2735,Z7127,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z316 7),(R Z4280 u26 26),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1047,(R Z5171 u20 20),Z1047,Z1047⟩,⟨(R u71 Z2023 71),Z6427,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),Z7282,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z478,Z4655,Z478,Z478⟩,⟨Z1227,(R Z5381 u26 26),Z1227,Z1227⟩,⟨Z2226,Z6869,Z2226,Z2226⟩,⟨Z3424,Z7454,Z3424,Z3424⟩⟩,⟨⟨Z650,(R Z4825 u12 12),Z650,Z650⟩,⟨Z1595,(R Z5488 u27 27),Z1595,Z1595⟩,⟨Z2443,Z6971,Z2443,Z2443⟩,⟨Z3677,Z7620,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3988 u12 12) u26 26),(R Z7810 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,(R Z5067 u20 20),Z899,Z899⟩,⟨Z1902,Z5783,Z1902,Z1902⟩,⟨Z2836,(R Z7163 u44 44),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z333 71),(R Z4316 u27 27),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1079,Z5224,Z1079,Z1079⟩,⟨Z2070,Z6720,Z2070,Z2070⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7303 u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z523,(R Z4744 u12 12),Z523,Z523⟩,⟨(R u121 Z1279 121),(R Z5399 u26 26),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6889,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3469,Z7474,Z3469,Z3469⟩⟩,⟨⟨(R u94 Z692 94),(R Z4879 u12 12),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u1 Z1666 1),Z5537,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2485,(R Z7007 u52 52),Z2485,Z2485⟩,⟨Z3739,(R Z7656 u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4062 u27 27),(R (R Z7849 u44 44) u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z945,(R (R Z5088 u20 20) u27 27),Z945,Z945⟩,⟨(R (R Z1948 u46 46) u54 54),Z5810,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2863,Z7203,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z365 71),Z4390,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1129,(R (R Z5319 u26 26) u27 27),Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z6782,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z7362,Z3319,Z3319⟩⟩,⟨⟨Z579,(R Z4774 u12 12),Z579,Z579⟩,⟨(R Z1393 u123 123),(R Z5423 u27 27),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6911,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3521,Z7507,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z739 71),(R Z4914 u20 20),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1724 36),Z5559,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7033 u44 44),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3784,Z7699,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z293,(R Z4172 u20 20),Z293,Z293⟩,⟨Z1003,(R Z5141 u20 20),Z1003,Z1003⟩,⟨(R u7 Z1987 7),Z5854,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7257,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4572,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),(R Z5363 u26 26),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6831,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3373,Z7399,Z3373,Z3373⟩⟩,⟨⟨Z615,(R (R Z4799 u12 12) u27 27),Z615,Z615⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5468 u27 27),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2423,Z6938,Z2423,Z2423⟩,⟨Z3615,Z7556,Z3615,Z3615⟩⟩,⟨⟨Z795,(R Z4956 u27 27),Z795,Z795⟩,⟨(R u36 Z1768 36),Z5713,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2658,Z7077,Z2658,Z2658⟩,⟨Z3832,(R Z7721 u52 52),Z3832,Z3832⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41131 ok41131)
