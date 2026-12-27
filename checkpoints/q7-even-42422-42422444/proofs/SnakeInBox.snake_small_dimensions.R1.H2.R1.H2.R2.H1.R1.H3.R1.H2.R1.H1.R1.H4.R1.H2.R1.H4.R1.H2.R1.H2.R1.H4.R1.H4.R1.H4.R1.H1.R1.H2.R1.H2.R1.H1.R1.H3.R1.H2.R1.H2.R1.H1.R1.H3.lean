import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s29761 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 116560312827956) (lf 155659) (lf 155659)) (node (lf 58827831877675) (lf 6493947550754970746902) (lf 58827831877675) (lf 58827831877675)) (lf 1080987069898670284) (lf 1007707)) (node (node (lf 11879456909) (lf 128657088397396) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 8191210149419573297200) (lf 132503030833297) (lf 132503030833297)) (lf 999919527894007962) (lf 3506485)) (node (node (lf 32437673631771) (lf 127556100464702) (lf 32437673631771) (lf 32437673631771)) (lf 1532061) (lf 128108474425509) (lf 3252619)) (node (node (lf 2885984291) (lf 6272559594774731063308) (lf 2885984291) (lf 2885984291)) (lf 58829979623499) (lf 132507192090799) (lf 116558702215196))) (node (node (node (lf 188423) (lf 7896161326730020814902) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 6494019610548032061466) (lf 26941055082509) (lf 26941055082509)) (lf 5704933445) (lf 3318163)) (node (node (lf 46732801187861) (lf 139652607492186) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 8191246185913173721150) (lf 1482805) (lf 1482805)) (lf 123710025195679) (lf 3391821)) (node (node (lf 18143888187405) (lf 5682263782215928414216) (lf 18143888187405) (lf 18143888187405)) (lf 140200551866543) (lf 128108608413863) (lf 3506559)) (node (node (lf 15369314469) (lf 7231817308207136849932) (lf 15369314469) (lf 15369314469)) (lf 1495239061920104516) (lf 9372026984762365821102) (lf 100066832859176))) (node (node (node (lf 9887797112474236461066) (lf 8412670162993851039802) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 4228243499) (lf 7674737335355692335136) (lf 4228243499) (lf 4228243499)) (lf 122609976631447) (lf 3227925)) (node (node (lf 84023517546408279781031942) (lf 139653681234026) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 1044957173300052048) (lf 34638307581975) (lf 34638307581975)) (lf 9371954918371161129118) (lf 3318163)) (node (node (lf 4228112407) (lf 6493992579054663139336) (lf 4228112407) (lf 4228112407)) (lf 1613893) (lf 128108541542568) (lf 94568200896536)) (node (node (lf 100067236446375) (lf 7305703363693911605260) (lf 100067236446375) (lf 100067236446375)) (lf 5302214727) (lf 132507124760752) (lf 139649252048936))) (node (node (node (lf 1433759) (lf 117661435084876) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 8781442903887011250214) (lf 1450033) (lf 1450033)) (lf 696345) (lf 3211559)) (node (node (lf 204823) (lf 765694407877148694) (lf 204823) (lf 204823)) (lf 1531963) (lf 6913040483) (lf 3391851)) (node (node (lf 6509830173) (lf 7674701293364533772296) (lf 6509830173) (lf 6509830173)) (lf 14362984647) (lf 129207784521898) (lf 8264898035527627112476)) (node (node (lf 10920688686960707141640) (lf 8191048004439824875540) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1712209) (lf 111830139851395718072385586) (lf 8634085127377715462188)))) (node (node (node (node (lf 1155209) (lf 8634103146174271488052) (lf 1155209) (lf 1155209)) (node (lf 129204361732267) (lf 7453232285785140805654) (lf 129204361732267) (lf 129204361732267)) (lf 1080987069898670224) (lf 69826438225983)) (node (node (lf 14026940553) (lf 123159664394326) (lf 14026940553) (lf 14026940553)) (node (lf 8855234388183685070992) (lf 7674728336952530599984) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 69825498701915) (lf 3440955)) (node (node (lf 120407194837147) (lf 127557308424272) (lf 120407194837147) (lf 120407194837147)) (lf 102266662387868) (lf 127558718603428) (lf 3375485)) (node (node (lf 55528894275619) (lf 7305577262904345001996) (lf 55528894275619) (lf 55528894275619)) (lf 129206509478091) (lf 140203907735759) (lf 8634085118581622439964))) (node (node (node (lf 11342585993) (lf 116560447045686) (lf 11342585993) (lf 11342585993)) (node (lf 1351106279510409228) (lf 1044942876024799258) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 14295908548) (lf 3211529)) (node (node (lf 12147957909) (lf 9371999954911015813216) (lf 12147957909) (lf 12147957909)) (node (lf 11363716796102272647188) (lf 8781587032269226901566) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 140202833862863) (lf 3227987)) (node (node (lf 1279039888305586188) (lf 5903633718300100444168) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 860289795624386718) (lf 131407143297191) (lf 12080021511)) (node (node (lf 1026919682631073957) (lf 6493974566855176880140) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 114912724082885) (lf 62129856716849) (lf 9371783751342576058408))) (node (node (node (lf 112710479126669) (lf 119859250413626) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449600047) (lf 7305658340891777351716) (lf 7449600047) (lf 7449600047)) (lf 122060220809366) (lf 3293463)) (node (node (lf 118209782210711) (lf 720652914447876108) (lf 118209782210711) (lf 118209782210711)) (lf 105015642742935) (lf 6510338129) (lf 3514795)) (node (node (lf 10805829783) (lf 7231871349203642138632) (lf 10805829783) (lf 10805829783)) (lf 6778626117) (lf 61030076801099) (lf 7822338305145354944536)) (node (node (lf 126456052433063) (lf 1044939576550342668) (lf 126456052433063) (lf 126456052433063)) (lf 7449731143) (lf 958547) (lf 6863008545114027376684))) (node (node (node (lf 1187857) (lf 125358016593996) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 8781505954281794551846) (lf 62125695672361) (lf 62125695672361)) (lf 52232909840411) (lf 3326247)) (node (node (lf 270361) (lf 792723702625468452) (lf 270361) (lf 270361)) (lf 11585104751532957843482) (lf 7181492323) (lf 3285391)) (node (node (lf 123705863954589) (lf 7453367386077380771848) (lf 123705863954589) (lf 123705863954589)) (lf 126458200178887) (lf 69826572574827) (lf 8412490002516081475612)) (node (node (lf 128104984289447) (lf 6493974571253223391252) (lf 128104984289447) (lf 128104984289447)) (lf 7583965261) (lf 15168323762) (lf 126455380754476)))) (node (node (node (node (lf 1220749) (lf 128654940913716) (lf 1220749) (lf 1220749)) (node (lf 128654538801323) (lf 8191210135125922136086) (lf 128654538801323) (lf 128654538801323)) (lf 6107603027) (lf 14093884496544365527102)) (node (node (lf 7674638256168252833928) (lf 131955757547606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1466419) (lf 1044949474571059248) (lf 1466419) (lf 1466419)) (lf 69825498701855) (lf 3350935)) (node (node (lf 119857371906203) (lf 5460866824533992112136) (lf 119857371906203) (lf 119857371906203)) (lf 4228341791) (lf 61029808136231) (lf 3473789)) (node (node (lf 55528894341157) (lf 1044916486805815308) (lf 55528894341157) (lf 55528894341157)) (lf 128656686547147) (lf 131407411994799) (lf 128653330300956))) (node (node (node (lf 106507) (lf 8634103147273783115830) (lf 106507) (lf 106507)) (node (lf 11879686309) (lf 6272640670563140157472) (lf 11879686309) (lf 11879686309)) (lf 14295793812) (lf 3178765)) (node (node (lf 117110136348821) (lf 128658162139236) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148056213) (lf 1044943978355015748) (lf 12148056213) (lf 12148056213)) (lf 122610245099679) (lf 3424599)) (node (node (lf 720662262378037388) (lf 7010456377123196321800) (lf 720662262378037388) (lf 720662262378037388)) (lf 516145) (lf 1071984270166769830) (lf 14227767303)) (node (node (lf 88859811084653856798556166) (lf 7674566187574735667212) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 114362968260748) (lf 202317723467824) (lf 8486466136592473571368))) (node (node (node (lf 112711552966797) (lf 126456320278586) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 7305703376888051138596) (lf 16040468655) (lf 16040468655)) (lf 6510272597) (lf 3473693)) (node (node (lf 963870386419859607) (lf 855760903269236748) (lf 963870386419859607) (lf 963870386419859607)) (lf 104465886920854) (lf 1585320401457250336) (lf 3457381)) (node (node (lf 12819095707) (lf 6494019600652427411464) (lf 12819095707) (lf 12819095707)) (lf 14295867589) (lf 13355992209000575352874) (lf 119856968712216)) (node (node (lf 22542605918217) (lf 1044943974596919308) (lf 22542605918217) (lf 22542605918217)) (lf 14966989007) (lf 974931) (lf 9371765739143089799212))) (node (node (node (lf 5435957261) (lf 131955086458956) (lf 5435957261) (lf 5435957261)) (node (lf 7583703081) (lf 1044931881982099498) (lf 7583703081) (lf 7583703081)) (lf 12765696388194831515674) (lf 3391789)) (node (node (lf 88520954929289) (lf 1071950177655177258) (lf 88520954929289) (lf 88520954929289)) (lf 12819325083) (lf 128658297356515) (lf 3408241)) (node (node (lf 123705863938193) (lf 7674737322161552801800) (lf 123705863938193) (lf 123705863938193)) (lf 663623) (lf 62129856897071) (lf 8633886960198017777692)) (node (node (lf 128104984289417) (lf 1044931880505704468) (lf 128104984289417) (lf 128104984289417)) (lf 62128917192721) (lf 8523800679) (lf 100067638165556)))) (node (node (node (node (lf 1613973) (lf 102266795671606) (lf 1613973) (lf 1613973)) (node (lf 1417261) (lf 7010483408616565243930) (lf 1417261) (lf 1417261)) (lf 14430150867) (lf 17114579134)) (node (node (lf 1220629) (lf 126458467762266) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 7674728344649111994430) (lf 12282405043) (lf 12282405043)) (lf 105785658223678075989245982) (lf 3547567)) (node (node (lf 1286173) (lf 6272523563778688778248) (lf 1286173) (lf 1286173)) (lf 69823216705591) (lf 128108608643271) (lf 3383707)) (node (node (lf 11611218085) (lf 6493929530858903093260) (lf 11611218085) (lf 11611218085)) (lf 1679437) (lf 140203773452463) (lf 7822194198753371848744))) (node (node (node (lf 1155085) (lf 131953610063926) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 8191210140623480274976) (lf 3288719403) (lf 3288719403)) (lf 5839052823) (lf 3211535)) (node (node (lf 47832447000599) (lf 128658296356966) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309031) (lf 8781560015069509140550) (lf 4228309031) (lf 4228309031)) (lf 140202699579551) (lf 3473755)) (node (node (lf 4228128799) (lf 7305631303900850290696) (lf 4228128799) (lf 4228128799)) (lf 175926021586976) (lf 132506789404841) (lf 8412417942723020161048)) (node (node (lf 100617059377319) (lf 7305658327697637818380) (lf 100617059377319) (lf 100617059377319)) (lf 5436465227) (lf 132506789224625) (lf 125355600674856))) (node (node (node (lf 81605370723245044590002182) (lf 9372026955618059157562) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 7010555472807673069606) (lf 12819226791) (lf 12819226791)) (lf 6510272537) (lf 3178789)) (node (node (lf 18143619768329) (lf 999876090942701580) (lf 18143619768329) (lf 18143619768329)) (lf 450585) (lf 123709957996704) (lf 3408231)) (node (node (lf 14966841503) (lf 7674638242969750470664) (lf 14966841503) (lf 14966841503)) (lf 1630279) (lf 131407411765419) (lf 126454038577176)) (node (node (lf 3288670245) (lf 6125012668180596998164) (lf 3288670245) (lf 3288670245)) (lf 16040714443) (lf 1007667) (lf 8412670155297269645356))) (node (node (node (lf 3288604689) (lf 123159530176596) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 8781505956480817807402) (lf 132503030849709) (lf 132503030849709)) (lf 122060489244874) (lf 3178801)) (node (node (lf 84122707067016) (lf 936845487771353136) (lf 84122707067016) (lf 84122707067016)) (lf 105015911211163) (lf 1603345245797105700) (lf 3359091)) (node (node (lf 1008894837821505680) (lf 5682263784414951669772) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 5436383241) (lf 110621361578709332299202606) (lf 100066027552796)) (node (node (lf 1044928033423917192) (lf 1044942875622146068) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 132506252353741) (lf 7986798647) (lf 8855355988668131672116))))) (node (node (node (node (node (lf 286731) (lf 117659824472116) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 7010483406417541988374) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1008921229322190992) (lf 1007675)) (node (node (lf 14026940557) (lf 131955623329876) (lf 14026940557) (lf 14026940557)) (node (lf 132503030800529) (lf 1044939578966261808) (lf 132503030800529) (lf 132503030800529)) (lf 1826911) (lf 3522869)) (node (node (lf 32437539397651) (lf 1071961172771455038) (lf 32437539397651) (lf 32437539397651)) (lf 1482925) (lf 125909316706469) (lf 3449251)) (node (node (lf 2886000675) (lf 6493920523659648335884) (lf 2886000675) (lf 2886000675)) (lf 99740291179273090748661770) (lf 140203907735783) (lf 117658213859356))) (node (node (node (lf 319495) (lf 8265096208204882935862) (lf 319495) (lf 319495)) (node (lf 1351106279510458404) (lf 1044931880908357658) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 46734814781461) (lf 3482023)) (node (node (lf 10182836931263069331474) (lf 125359358771296) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3557187621) (lf 1044943977952362558) (lf 3557187621) (lf 3557187621)) (lf 123710025162959) (lf 3440973)) (node (node (lf 1279039888305635348) (lf 5903624711100845686792) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 140200551866527) (lf 131407143526599) (lf 3539327)) (node (node (lf 125906229502117) (lf 7305604284502109274124) (lf 125906229502117) (lf 125906229502117)) (lf 1495239061920104460) (lf 9372026984762097385646) (lf 9371765736944066543656))) (node (node (node (lf 9887797121270329483274) (lf 116560715481146) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7449468971) (lf 1044949473497317408) (lf 7449468971) (lf 7449468971)) (lf 118211661586583) (lf 3162391)) (node (node (lf 100615985504407) (lf 139654083887216) (lf 100615985504407) (lf 100615985504407)) (lf 105015642841255) (lf 9371954918370892693662) (lf 3342687)) (node (node (lf 6375596055) (lf 7231862342004387381256) (lf 6375596055) (lf 6375596055)) (lf 6778560579) (lf 131957033582760) (lf 98966247473176)) (node (node (lf 126455515512999) (lf 1044931879968833548) (lf 126455515512999) (lf 126455515512999)) (lf 6375989323) (lf 132506722107568) (lf 8412526040109193527340))) (node (node (node (lf 1695903) (lf 119860458373196) (lf 1695903) (lf 1695903)) (node (lf 62125695688749) (lf 7231979452087373643814) (lf 62125695688749) (lf 62125695688749)) (lf 794649) (lf 3227943)) (node (node (lf 1677893641) (lf 792721503199559712) (lf 1677893641) (lf 1677893641)) (lf 34638576050203) (lf 7181475939) (lf 3441003)) (node (node (lf 6509830169) (lf 1044939576281907208) (lf 6509830169) (lf 6509830169)) (lf 15436726471) (lf 1071985919098699946) (lf 92369446043676)) (node (node (lf 97318121824421) (lf 6051252713483388846100) (lf 97318121824421) (lf 97318121824421)) (lf 7583965263) (lf 1859795) (lf 123156845821996)))) (node (node (node (node (lf 1220745) (lf 125356405981236) (lf 1220745) (lf 1220745)) (node (lf 129205167038635) (lf 6494019608349008805910) (lf 129205167038635) (lf 129205167038635)) (lf 1080987069898653840) (lf 14093884496544902529118)) (node (node (lf 11879587985) (lf 125358687682646) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 1044942877501194288) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 53332690034719) (lf 3473723)) (node (node (lf 120409073885339) (lf 127557308473424) (lf 120409073885339) (lf 120409073885339)) (lf 1564735) (lf 125909249589412) (lf 3391869)) (node (node (lf 29140078370853) (lf 7453151215494289850380) (lf 29140078370853) (lf 29140078370853)) (lf 129207314784459) (lf 140203907735727) (lf 123155772080156))) (node (node (node (lf 11342651529) (lf 117659958689846) (lf 11342651529) (lf 11342651529)) (node (lf 97318390292645) (lf 1044943975536443418) (lf 97318390292645) (lf 97318390292645)) (lf 14295908500) (lf 3227913)) (node (node (lf 14295441557) (lf 131956428636256) (lf 14295441557) (lf 14295441557)) (node (lf 12148170917) (lf 1044957172092092478) (lf 12148170917) (lf 12148170917)) (lf 140202833862815) (lf 3424597)) (node (node (lf 88521223397525) (lf 7010438362724686807048) (lf 88521223397525) (lf 88521223397525)) (lf 1144019321196298414) (lf 1071984270166999238) (lf 12080021515)) (node (node (lf 1368103) (lf 7010483400919983849484) (lf 1368103) (lf 1368103)) (lf 114912724082829) (lf 202317723713616) (lf 112161460944936))) (node (node (node (lf 112711552868493) (lf 9371927876426256826426) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 1044926384021225508) (lf 11879702699) (lf 11879702699)) (lf 118211594469526) (lf 3326231)) (node (node (lf 100066162573463) (lf 738667312957390860) (lf 100066162573463) (lf 100066162573463)) (lf 104465887019174) (lf 6510338081) (lf 3375461)) (node (node (lf 12819112095) (lf 7305658325498614562824) (lf 12819112095) (lf 12819112095)) (lf 6778691653) (lf 61030076604459) (lf 112160387203096)) (node (node (lf 1384489) (lf 8781505939988143390732) (lf 1384489) (lf 1384489)) (lf 7449862223) (lf 958515) (lf 8412535047308448284716))) (node (node (node (lf 1140957193) (lf 8855473095452583051340) (lf 1140957193) (lf 1140957193)) (node (lf 3288702993) (lf 7305793449980110340134) (lf 3288702993) (lf 3288702993)) (lf 12765696389844703002698) (lf 3408169)) (node (node (lf 204809) (lf 936838890298933284) (lf 204809) (lf 204809)) (lf 11585104749883086422042) (lf 15504023779) (lf 3309935)) (node (node (lf 123705863954585) (lf 7674728314962298044424) (lf 123705863954585) (lf 123705863954585)) (lf 5436399685) (lf 62129856929871) (lf 94568469331996)) (node (node (lf 128104447402121) (lf 7010483405318030360596) (lf 128104447402121) (lf 128104447402121)) (lf 62128917192781) (lf 958565) (lf 128654404042796)))) (node (node (node (node (lf 1351821) (lf 9371999930721760002100) (lf 1351821) (lf 1351821)) (node (lf 1053944579064430763) (lf 6051252716781923729434) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6107619411) (lf 140203773386943)) (node (node (lf 1543675923) (lf 139652339056726) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 1044957171152568368) (lf 3691421747) (lf 3691421747)) (lf 69825364451415) (lf 3375425)) (node (node (lf 981886983952629915) (lf 5682227753418909384712) (lf 981886983952629915) (lf 981886983952629915)) (lf 8523341883) (lf 13208400242012121219142) (lf 3506557)) (node (node (lf 10773132750418941878306) (lf 8781316788803793485836) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1053962173398221003) (lf 140203773485263) (lf 131951865233436))) (node (node (node (lf 221195) (lf 125356540198966) (lf 221195) (lf 221195)) (node (lf 11879686285) (lf 8191147090228696973344) (lf 11879686285) (lf 11879686285)) (lf 1761367) (lf 3195149)) (node (node (lf 14295670933) (lf 9371999957110039068772) (lf 14295670933) (lf 14295670933)) (node (lf 99517749035156) (lf 1044946177378304068) (lf 99517749035156) (lf 99517749035156)) (lf 140202699612367) (lf 3359067)) (node (node (lf 1302559) (lf 6051252706886319079432) (lf 1302559) (lf 1302559)) (lf 516129) (lf 1071983720075411622) (lf 14227767307)) (node (node (lf 88859811120682653817520134) (lf 7305649320498383061004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 112713499443340) (lf 132507192074449) (lf 117659019165736))) (node (node (node (lf 918828892453732493) (lf 128655343566906) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11745452199) (lf 1044931881579446308) (lf 11745452199) (lf 11745452199)) (lf 712789) (lf 3490077)) (node (node (lf 117659959279767) (lf 891789700288266252) (lf 117659959279767) (lf 117659959279767)) (lf 855784546461073558) (lf 123710025113761) (lf 3506533)) (node (node (lf 14966579355) (lf 7231889363602151653384) (lf 14966579355) (lf 14966579355)) (lf 15369609413) (lf 13355992207350703931434) (lf 8412724187497681911832)) (node (node (lf 3288670247) (lf 5903633724897170210836) (lf 3288670247) (lf 3288670247)) (lf 16040730831) (lf 974899) (lf 102266124582956))) (node (node (node (lf 2214731785) (lf 139651667968076) (lf 2214731785) (lf 2214731785)) (node (lf 7583703057) (lf 7231979454286396899370) (lf 7583703057) (lf 7583703057)) (lf 122610245066955) (lf 3440941)) (node (node (lf 720660063086346376) (lf 855780694075883568) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550824107) (lf 1876069) (lf 3441009)) (node (node (lf 123705863905425) (lf 1044943974328483848) (lf 123705863905425) (lf 123705863905425)) (lf 5436399625) (lf 69826438324327) (lf 98966515908636)) (node (node (lf 792726454291169416) (lf 7231979442191768993812) (lf 792726454291169416) (lf 792726454291169416)) (lf 123709085573325) (lf 8523800663) (lf 102266661453876)))) (node (node (node (node (lf 1613989) (lf 8412634131997808754742) (lf 1613989) (lf 1613989)) (node (lf 26941055131685) (lf 7231844337501482516506) (lf 26941055131685) (lf 26941055131685)) (lf 14698586323) (lf 140203706269886)) (node (node (lf 29139004497941) (lf 128657491050586) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550840499) (lf 1044942878440718398) (lf 12550840499) (lf 12550840499)) (lf 123710025195735) (lf 3260743)) (node (node (lf 18143888236565) (lf 6493884492663606050824) (lf 18143888236565) (lf 18143888236565)) (lf 105015911309487) (lf 128108608643239) (lf 3408255)) (node (node (lf 125905692598437) (lf 6051225687487578062860) (lf 125905692598437) (lf 125905692598437)) (lf 44535388921925) (lf 9372026984762366017742) (lf 94569274638376))) (node (node (node (lf 24740957921293) (lf 139650191573046) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719399) (lf 7305793446681575456800) (lf 3288719399) (lf 3288719399)) (lf 52232641372183) (lf 3244303)) (node (node (lf 84022336846697872777953286) (lf 131956831289446) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228309015) (lf 1044949476047454278) (lf 4228309015) (lf 4228309015)) (lf 9371954918371161194702) (lf 3490139)) (node (node (lf 2080595991) (lf 7674566185375712411656) (lf 2080595991) (lf 2080595991)) (lf 4765294659) (lf 132506789388457) (lf 85772107743256)) (node (node (lf 127005338443943) (lf 7453232280287582666764) (lf 127005338443943) (lf 127005338443943)) (lf 5436465223) (lf 132507124957392) (lf 126455112319016))) (node (node (node (lf 1302673) (lf 139650460008506) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 7305703377987562766374) (lf 16040452263) (lf 16040452263)) (lf 712729) (lf 3195173)) (node (node (lf 2214797335) (lf 127552745070604) (lf 2214797335) (lf 2214797335)) (lf 434217) (lf 123709957996704) (lf 3424615)) (node (node (lf 1318945) (lf 1044931879700398088) (lf 1318945) (lf 1318945)) (lf 6912925767) (lf 130857656139978) (lf 128653061865496)) (node (node (lf 26940786647049) (lf 7010456383720266088468) (lf 26940786647049) (lf 26940786647049)) (lf 14966972615) (lf 811091) (lf 116559775957036))) (node (node (node (lf 5436088337) (lf 125358553464916) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849705) (lf 1044942877098541098) (lf 132503030849705) (lf 132503030849705)) (lf 122060489244826) (lf 3211569)) (node (node (lf 87971199107208) (lf 999895882152001584) (lf 87971199107208) (lf 87971199107208)) (lf 855786745484361882) (lf 13134604253569890156580) (lf 3424627)) (node (node (lf 1008894837821472912) (lf 5903624713299868942348) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 565257) (lf 132507192090855) (lf 102265050841116)) (node (node (lf 1044931881915957384) (lf 1044943975133790228) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 123709085556881) (lf 7986667575) (lf 112162266251316))))) (node (node (node (node (node (lf 286739) (lf 119858847760436) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 6272631657866327261206) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1080978823360118928) (lf 25502367860)) (node (node (lf 10805715081) (lf 139652204838996) (lf 10805715081) (lf 10805715081)) (node (lf 797232803100295312) (lf 8781505959779352690736) (lf 797232803100295312) (lf 797232803100295312)) (lf 53332690034775) (lf 3359035)) (node (node (lf 50031738724379) (lf 127556503167044) (lf 50031738724379) (lf 50031738724379)) (lf 1482909) (lf 128108474179749) (lf 3187075)) (node (node (lf 1351717) (lf 7010429357724455305228) (lf 1351717) (lf 1351717)) (lf 99740291233317385855918090) (lf 132507192058063) (lf 119857237147676))) (node (node (node (lf 581639) (lf 8486457137089800208438) (lf 581639) (lf 581639)) (node (lf 1351106279510458380) (lf 7231979445490303877146) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 5704818709) (lf 3383707)) (node (node (lf 10537345173) (lf 126458870415456) (lf 10537345173) (lf 10537345173)) (node (lf 3557187605) (lf 8781541996272953114686) (lf 3557187605) (lf 3557187605)) (lf 140202833862871) (lf 3457357)) (node (node (lf 1279039888305635340) (lf 7010429355525432049672) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 140200551833775) (lf 131407143526567) (lf 11274616843)) (node (node (lf 15369347237) (lf 6051252709085342334988) (lf 15369347237) (lf 15369347237)) (lf 1495237412451287052) (lf 9372022478413690945710) (lf 8633913988392851816488))) (node (node (node (lf 13758505101) (lf 117660227125306) (lf 13758505101) (lf 13758505101)) (node (lf 4228243495) (lf 1044957170078826528) (lf 4228243495) (lf 4228243495)) (lf 122609976533143) (lf 3227927)) (node (node (lf 118208171548823) (lf 666609718516678668) (lf 118208171548823) (lf 118208171548823)) (lf 105015642841239) (lf 9371950412022486253726) (lf 3408225)) (node (node (lf 6375858207) (lf 7305649318299359805448) (lf 6375858207) (lf 6375858207)) (lf 55531042021443) (lf 131957033566376) (lf 100065759117336)) (node (node (lf 126456052383911) (lf 7231979437793722482700) (lf 126456052383911) (lf 126456052383911)) (lf 7449731147) (lf 974965) (lf 8633886968994110799916))) (node (node (node (lf 1695919) (lf 8634085144969901506636) (lf 1695919) (lf 1695919)) (node (lf 7583703087) (lf 7453340380972290916390) (lf 7583703087) (lf 7583703087)) (lf 1794139) (lf 3260711)) (node (node (lf 204821) (lf 792721503602212896) (lf 204821) (lf 204821)) (lf 11585104751532957909034) (lf 6778806339) (lf 3457387)) (node (node (lf 87046200935750735069642768) (lf 8781505937789120135176) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 15436792007) (lf 1957999) (lf 7527046286976412385308)) (node (node (lf 128104447402149) (lf 6125039689778361270292) (lf 128104447402149) (lf 128104447402149)) (lf 62128917192783) (lf 1859763) (lf 125355869110316)))) (node (node (node (node (lf 1351817) (lf 8634112153373526245428) (lf 1351817) (lf 1351817)) (node (lf 129205167055019) (lf 7305766419586253045782) (lf 129205167055019) (lf 129205167055019)) (lf 1728595) (lf 14093884496544902529086)) (node (node (lf 14027071633) (lf 126458199326806) (lf 14027071633) (lf 14027071633)) (node (lf 1080961229026295952) (lf 7674737344151785357360) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 69825498701911) (lf 3506491)) (node (node (lf 120409073901723) (lf 127558247948382) (lf 120409073901723) (lf 120409073901723)) (lf 4228341815) (lf 127558718357668) (lf 3416479)) (node (node (lf 55528357437477) (lf 7674512144379207122956) (lf 55528357437477) (lf 55528357437477)) (lf 129207314800843) (lf 140203773485287) (lf 125354795368476))) (node (node (node (lf 92919001391241) (lf 119858981978166) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686315) (lf 6125057710773940551712) (lf 11879686315) (lf 11879686315)) (lf 117112082825364) (lf 3260681)) (node (node (lf 117110136316053) (lf 139653010145376) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170901) (lf 1071984267414585406) (lf 12148170901) (lf 12148170901)) (lf 122610245099727) (lf 3490133)) (node (node (lf 10805813389) (lf 5903651732698609958920) (lf 10805813389) (lf 10805813389)) (lf 1144019321196298398) (lf 1071984270166999206) (lf 12214255623)) (node (node (lf 56628540153895) (lf 7231844329804901122060) (lf 56628540153895) (lf 56628540153895)) (lf 114362968260804) (lf 202317723713584) (lf 8265096200508301541416))) (node (node (node (lf 13758603405) (lf 123157785346106) (lf 13758603405) (lf 13758603405)) (node (lf 11879702695) (lf 1044928583044513828) (lf 11879702695) (lf 11879702695)) (lf 122060220711062) (lf 3375389)) (node (node (lf 117658348617879) (lf 792710508083281932) (lf 117658348617879) (lf 117658348617879)) (lf 104465887019158) (lf 53332689952801) (lf 3391845)) (node (node (lf 14966595743) (lf 7674593206973476683784) (lf 14966595743) (lf 14966595743)) (lf 55531042086981) (lf 13355992209000575549514) (lf 116558433779736)) (node (node (lf 26940786663461) (lf 1044942875085275148) (lf 26940786663461) (lf 26940786663461)) (lf 14027448523) (lf 1007735) (lf 8633895976193365557292))) (node (node (node (lf 2214731789) (lf 126457528238156) (lf 2214731789) (lf 2214731789)) (node (lf 7583703085) (lf 7674728331454972461094) (lf 7583703085) (lf 7583703085)) (lf 12765696389844703002650) (lf 3195179)) (node (node (lf 88520954929301) (lf 127554355683364) (lf 88520954929301) (lf 88520954929301)) (lf 12819325107) (lf 15772459235) (lf 3342703)) (node (node (lf 88521223381137) (lf 1044942874816839688) (lf 88521223381137) (lf 88521223381137)) (lf 581701) (lf 62129856929839) (lf 7527082315773431414812)) (node (node (lf 128104984289445) (lf 7231844334202947633172) (lf 128104984289445) (lf 128104984289445)) (lf 7584096337) (lf 958549) (lf 131952938975276)))) (node (node (node (node (lf 1613965) (lf 131953475846196) (lf 1613965) (lf 1613965)) (node (lf 128655344107691) (lf 6125039693076896153626) (lf 128655344107691) (lf 128655344107691)) (lf 5839151123) (lf 17114710238)) (node (node (lf 1812111379) (lf 123159932829786) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 1071984266475061296) (lf 3959857203) (lf 3959857203)) (lf 105784551419033653416149022) (lf 3408193)) (node (node (lf 119859250954395) (lf 5903588682303826657288) (lf 119859250954395) (lf 119859250954395)) (lf 8523341879) (lf 13208400242012121219110) (lf 3539325)) (node (node (lf 10773348923201055662114) (lf 6051207673089068548108) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 128657491853515) (lf 140203773485231) (lf 9372026939125384740892))) (node (node (node (lf 352267) (lf 126456051843126) (lf 352267) (lf 352267)) (node (lf 792728653582860428) (lf 1044931881311010848) (lf 792728653582860428) (lf 792728653582860428)) (lf 6376054855) (lf 3244301)) (node (node (lf 954862087519273109) (lf 131956697071716) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1499191) (lf 1044949475913236548) (lf 1499191) (lf 1499191)) (lf 140202699612319) (lf 3391835)) (node (node (lf 2214846491) (lf 7010483398720960593928) (lf 2214846491) (lf 2214846491)) (lf 4228259873) (lf 132506789404901) (lf 16107044871)) (node (node (lf 88859811120685952419553286) (lf 1044925282898968588) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 114362968211596) (lf 132507192074417) (lf 119858042454056))) (node (node (node (lf 139275) (lf 9371999934020294885434) (lf 139275) (lf 139275)) (node (lf 12819226795) (lf 7231979450987862016036) (lf 12819226795) (lf 12819226795)) (lf 5839167513) (lf 3522845)) (node (node (lf 1253401) (lf 936825696159399948) (lf 1253401) (lf 1253401)) (lf 450613) (lf 15101313232) (lf 3539301)) (node (node (lf 12819095703) (lf 7231916385199915925512) (lf 12819095703) (lf 12819095703)) (lf 15369674949) (lf 131407411962059) (lf 123155503644696)) (node (node (lf 26940786663433) (lf 7010438369321756573716) (lf 26940786663433) (lf 26940786663433)) (lf 13893198023) (lf 1007715) (lf 9371783753541599313964))) (node (node (node (lf 3288473609) (lf 117661971955796) (lf 3288473609) (lf 3288473609)) (node (lf 91882494582086001678942224) (lf 7674701312056231444522) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 122610245066907) (lf 3457325)) (node (node (lf 720660063086346376) (lf 909823889604427824) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550758555) (lf 55531981545509) (lf 3457393)) (node (node (lf 725166411895472272) (lf 1044949471886704648) (lf 725166411895472272) (lf 725166411895472272)) (lf 581641) (lf 69826438324303) (lf 7527091322972686172188)) (node (node (lf 1044931881915957412) (lf 1044939577087213588) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 132505178595533) (lf 8523800631) (lf 8412634130898297126964)))) (node (node (node (node (lf 882795696851353736) (lf 8633995060882726027318) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 26941055131661) (lf 7305631313796454940698) (lf 26941055131661) (lf 26941055131661)) (lf 14698602707) (lf 140203706269886)) (node (node (lf 46731190542357) (lf 131956025983066) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550856883) (lf 8781532989073698357310) (lf 12550856883) (lf 12550856883)) (lf 123710025195727) (lf 3195211)) (node (node (lf 18143888236557) (lf 7305541231908302716936) (lf 18143888236557) (lf 18143888236557)) (lf 105015911309471) (lf 131407277777095) (lf 3441023)) (node (node (lf 12148088997) (lf 6125012663782550487052) (lf 12148088997) (lf 12148088997)) (lf 42336231399437) (lf 9372026984762366017710) (lf 98967321215016))) (node (node (node (lf 42334217805837) (lf 112162668904506) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 7674728328156437577760) (lf 7449485359) (lf 7449485359)) (lf 103367511432038389123694614) (lf 3260687)) (node (node (lf 84023517438318590189256710) (lf 139653412798566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7986470967) (lf 8781650087062056714310) (lf 7986470967) (lf 7986470967)) (lf 8265145767599913156766) (lf 3539291)) (node (node (lf 4228112411) (lf 6125057697579801018376) (lf 4228112411) (lf 4228112411)) (lf 5570601027) (lf 131957033582820) (lf 8264898033328603856920)) (node (node (lf 127005875314855) (lf 7305676342096147333132) (lf 127005875314855) (lf 127005875314855)) (lf 6376005711) (lf 132507124957360) (lf 128654135607336))) (node (node (node (lf 1433745) (lf 8634031101774372962380) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 7453277330577507614758) (lf 16040583343) (lf 16040583343)) (lf 794709) (lf 3227941)) (node (node (lf 1677910025) (lf 1071933684980760588) (lf 1677910025) (lf 1677910025)) (lf 434201) (lf 15101198496) (lf 3457383)) (node (node (lf 2214830105) (lf 7231979435594699227144) (lf 2214830105) (lf 2214830105)) (lf 98531217821735768159698950) (lf 130857656139946) (lf 131951596797976)) (node (node (lf 2751766537) (lf 7231817312605183361044) (lf 2751766537) (lf 2751766537)) (lf 16040714439) (lf 811059) (lf 117659287601196))) (node (node (node (lf 5436219409) (lf 8634112170965712289876) (lf 5436219409) (lf 5436219409)) (node (lf 97318390276241) (lf 8781587021274110623786) (lf 97318390276241) (lf 97318390276241)) (lf 122060489179290) (lf 3244337)) (node (node (lf 87971199090824) (lf 127555160940592) (lf 87971199090824) (lf 87971199090824)) (lf 1532085) (lf 1603345245796859940) (lf 3473779)) (node (node (lf 1008894837687255184) (lf 6051198665889813790732) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 663561) (lf 140203907735787) (lf 9371783744745506291740)) (node (node (lf 1044931881915941000) (lf 8191291198819703324692) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 132505178579089) (lf 1040507) (lf 8265096207105371308084))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123157382692916) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 90068884532267569981440010) (lf 6493992586751244533782) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 8855446076609906966672) (lf 2089087)) (node (node (lf 11879456905) (lf 119861129461846) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026328744) (lf 7305793455477668479024) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 53332690034767) (lf 3391803)) (node (node (lf 50031738740763) (lf 936859781019861066) (lf 50031738740763) (lf 50031738740763)) (lf 1417373) (lf 127558718603460) (lf 3219847)) (node (node (lf 55528088969251) (lf 7231790286609372577804) (lf 55528088969251) (lf 55528088969251)) (lf 120410416455883) (lf 132507192058031) (lf 8412724189696705167388))) (node (node (node (lf 9740061028098951421958) (lf 8634031089679745056822) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1351104630041640972) (lf 1044939577489866778) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 12544308434414017740820) (lf 3178761)) (node (node (lf 117108525703317) (lf 128657893703776) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557072917) (lf 1044949475510583358) (lf 3557072917) (lf 3557072917)) (lf 123710025162911) (lf 3490125)) (node (node (lf 1279038238836817932) (lf 1044916486537379848) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 140200551833759) (lf 127008828350631) (lf 1144006672784883723)) (node (node (lf 15369412773) (lf 6125039685380314759180) (lf 15369412773) (lf 15369412773)) (lf 1495239061920055308) (lf 1974385) (lf 102265856147496))) (node (node (node (lf 95118293082253) (lf 8634058113476532584506) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 6494001601647080685604) (lf 7449468967) (lf 7449468967)) (lf 122060220809414) (lf 3277079)) (node (node (lf 118209782161559) (lf 666609718919331852) (lf 118209782161559) (lf 118209782161559)) (lf 100617327796375) (lf 1843297) (lf 3490145)) (node (node (lf 10805829787) (lf 6494001586253917896712) (lf 10805829787) (lf 10805829787)) (lf 5704884293) (lf 1925227) (lf 102264782405656)) (node (node (lf 1035927981531660455) (lf 7674701295563557027852) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 6375989319) (lf 958563) (lf 98967589650476))) (node (node (node (lf 113261375897744) (lf 123158993305676) (lf 113261375897744) (lf 113261375897744)) (node (lf 3288703017) (lf 1044939578295173158) (lf 3288703017) (lf 3288703017)) (lf 52232909905947) (lf 3309863)) (node (node (lf 2214797321) (lf 127554087198752) (lf 2214797321) (lf 2214797321)) (lf 11585104751532957909018) (lf 6778806307) (lf 3539307)) (node (node (lf 88521357631641) (lf 7305793433487435923464) (lf 88521357631641) (lf 88521357631641)) (lf 126458200178887) (lf 62129856929895) (lf 7822194192156302082076)) (node (node (lf 97318121824393) (lf 6272613642368306118676) (lf 97318121824393) (lf 97318121824393)) (lf 6510223437) (lf 1728691) (lf 8634112148975479734316)))) (node (node (node (node (lf 1613961) (lf 126455917625396) (lf 1613961) (lf 1613961)) (node (lf 102266259734699) (lf 7453340372176197894166) (lf 102266259734699) (lf 102266259734699)) (lf 5839167571) (lf 14093884496544902398014)) (node (node (lf 14027202705) (lf 128657222615126) (lf 14027202705) (lf 14027202705)) (node (lf 1080961228892078224) (lf 8191246178216592326704) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 69825498701903) (lf 3522875)) (node (node (lf 102265185861787) (lf 130857453920366) (lf 102265185861787) (lf 102265185861787)) (lf 4228341807) (lf 1892455) (lf 3441021)) (node (node (lf 55528894308389) (lf 8191020978444014092300) (lf 55528894308389) (lf 55528894308389)) (lf 119860593524939) (lf 131407411994831) (lf 126454307012636))) (node (node (node (lf 92369178460297) (lf 123157516910646) (lf 92369178460297) (lf 92369178460297)) (node (lf 97318390292621) (lf 8781388857392947822624) (lf 97318390292621) (lf 97318390292621)) (lf 117112082825364) (lf 3293449)) (node (node (lf 14295474325) (lf 126459138850916) (lf 14295474325) (lf 14295474325)) (node (lf 99517816152213) (lf 7674737355146901635140) (lf 99517816152213) (lf 99517816152213)) (lf 140202699612375) (lf 3359063)) (node (node (lf 10537312397) (lf 6493947543058389352456) (lf 10537312397) (lf 10537312397)) (lf 1144019321196232862) (lf 1044962122311188646) (lf 12214255627)) (node (node (lf 88858040197222780681601030) (lf 7305631306099873546252) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 936861435992506508) (lf 1657386792661942320) (lf 116559507521576))) (node (node (node (lf 13758734477) (lf 125356808634426) (lf 13758734477) (lf 13758734477)) (node (lf 12819243183) (lf 7231916400593078714404) (lf 12819243183) (lf 12819243183)) (lf 999917328870719638) (lf 3440925)) (node (node (lf 117659959230615) (lf 792710508485935116) (lf 117659959230615) (lf 117659959230615)) (lf 100617260679318) (lf 6510223393) (lf 3424613)) (node (node (lf 10671579287) (lf 1044926382142177288) (lf 10671579287) (lf 10671579287)) (lf 125908377247941) (lf 13355992209000575549482) (lf 117657945423896)) (node (node (lf 2751782949) (lf 8191246158425383026700) (lf 2751782949) (lf 2751782949)) (lf 14027448519) (lf 974947) (lf 100067101294636))) (node (node (node (lf 3288473613) (lf 128656551526476) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672337) (lf 7674737338654227218470) (lf 62125695672337) (lf 62125695672337)) (lf 12765696389844702937114) (lf 3375405)) (node (node (lf 84122774184073) (lf 855777395541000234) (lf 84122774184073) (lf 84122774184073)) (lf 12819325099) (lf 15772475619) (lf 3375473)) (node (node (lf 123705863938201) (lf 8781532959386884407304) (lf 123705863938201) (lf 123705863938201)) (lf 4765294601) (lf 69826572574823) (lf 8412526031313100505116)) (node (node (lf 128104447385737) (lf 7305631310497920057364) (lf 128104447385737) (lf 128104447385737)) (lf 7583965201) (lf 958517) (lf 139649520484396)))) (node (node (node (node (lf 1351829) (lf 139650057355316) (lf 1351829) (lf 1351829)) (node (lf 128655344124075) (lf 6493974574551758274586) (lf 128655344124075) (lf 128655344124075)) (lf 102157552558725185994768402) (lf 17114710206)) (node (node (lf 1812127763) (lf 125358956118106) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 7305793463174249873470) (lf 3959873587) (lf 3959873587)) (lf 105785658228184424395685918) (lf 3522881)) (node (node (lf 119859250970779) (lf 6051162634893771505672) (lf 119859250970779) (lf 119859250970779)) (lf 8523341871) (lf 13208400238163494748198) (lf 3359103)) (node (node (lf 10773348927599102173218) (lf 6272568601973985820684) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 128657491869899) (lf 140203773452495) (lf 139648446742556))) (node (node (node (lf 614411) (lf 128655075131446) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 7231979448788838760480) (lf 1433647) (lf 1433647)) (lf 6376054807) (lf 3162383)) (node (node (lf 1237015) (lf 139653278580836) (lf 1237015) (lf 1237015)) (node (lf 4228309043) (lf 1071984267817238596) (lf 4228309043) (lf 4228309043)) (lf 140202699579599) (lf 3440987)) (node (node (lf 2214846487) (lf 7231844327605877866504) (lf 2214846487) (lf 2214846487)) (lf 401441) (lf 128108608659625) (lf 6198808653873847435288)) (node (node (lf 88859811120685952352403462) (lf 6494001588452941152268) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1695823) (lf 132507191877809) (lf 123156577386536))) (node (node (node (lf 385035) (lf 131953878499386) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 8781505953182282924068) (lf 16040452267) (lf 16040452267)) (lf 794711) (lf 3211553)) (node (node (lf 1677910037) (lf 936825696562053132) (lf 1677910037) (lf 1677910037)) (lf 450601) (lf 15101313184) (lf 3359079)) (node (node (lf 14966579351) (lf 7305703361494888349704) (lf 14966579351) (lf 14966579351)) (lf 125358554316997) (lf 131407411962027) (lf 125354526933016)) (node (node (lf 2751782921) (lf 6051225691885624573972) (lf 2751782921) (lf 2751782921)) (lf 14966972619) (lf 1007699) (lf 112161729380396))) (node (node (node (lf 5435957257) (lf 119860995244116) (lf 5435957257) (lf 5435957257)) (node (lf 97318524526761) (lf 1044939578563608618) (lf 97318524526761) (lf 97318524526761)) (lf 122610245001371) (lf 3522861)) (node (node (lf 87971199107220) (lf 936845487368699952) (lf 87971199107220) (lf 87971199107220)) (lf 105015911276699) (lf 1603345245797105732) (lf 3482023)) (node (node (lf 1008894837821505688) (lf 5534689831825006821388) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 663621) (lf 110620845065368920025317422) (lf 8633895967397272535068)) (node (node (lf 8560081976655523119240) (lf 8781505944386189901844) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 132506252353743) (lf 7986798679) (lf 8633995059783214399540)))) (node (node (node (node (lf 73735) (lf 112162400469046) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 6494001596149522546714) (lf 24741897609229) (lf 24741897609229)) (lf 119861130461395) (lf 3195139)) (node (node (lf 46732801155093) (lf 9372026973210245202010) (lf 46732801155093) (lf 46732801155093)) (node (lf 102266796671155) (lf 7674737351848366751806) (lf 102266796671155) (lf 102266796671155)) (lf 140202833862875) (lf 3375437)) (node (node (lf 15944730714125) (lf 5534689829625983565832) (lf 15944730714125) (lf 15944730714125)) (lf 140200551866551) (lf 131407277777063) (lf 3473791)) (node (node (lf 125906229469349) (lf 7010456379322219577356) (lf 125906229469349) (lf 125906229469349)) (lf 44535388872717) (lf 8855513644349823500462) (lf 6863008542915004121128))) (node (node (node (lf 9887652997286160605194) (lf 9371864826031473524794) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3154468903) (lf 1044942876427452448) (lf 3154468903) (lf 3154468903)) (lf 122609976631495) (lf 3293455)) (node (node (lf 84023517546408279848181766) (lf 131957099724906) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691307031) (lf 1071984267951456326) (lf 3691307031) (lf 3691307031)) (lf 9371954918371161194654) (lf 3277151)) (node (node (lf 6375596059) (lf 6272631650169745866760) (lf 6375596059) (lf 6375596059)) (lf 5033746499) (lf 1080992019110461608) (lf 92369177608216)) (node (node (lf 127005875364007) (lf 1044928581433901068) (lf 127005875364007) (lf 127005875364007)) (lf 7449747535) (lf 1085498367650955440) (lf 131952670539816))) (node (node (node (lf 1695889) (lf 116561923440716) (lf 1695889) (lf 1695889)) (node (lf 8781505959783715651750) (lf 1044931881713664038) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6510256153) (lf 3162407)) (node (node (lf 1677910025) (lf 127553281941524) (lf 1677910025) (lf 1677910025)) (lf 335897) (lf 1859683) (lf 3359083)) (node (node (lf 53328528777241) (lf 7305766411889671651336) (lf 53328528777241) (lf 53328528777241)) (lf 127008023109831) (lf 130857655943338) (lf 139648178307096)) (node (node (lf 3288670217) (lf 7305604288900155785236) (lf 3288670217) (lf 3288670217)) (lf 16040845519) (lf 679987) (lf 119858310889516))) (node (node (node (lf 10805715085) (lf 126458065109076) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833321) (lf 7231979457584931782704) (lf 132503030833321) (lf 132503030833321)) (lf 120410617757850) (lf 3424565)) (node (node (lf 1269787) (lf 127555160989744) (lf 1269787) (lf 1269787)) (lf 1532077) (lf 128108474425541) (lf 3539315)) (node (node (lf 2617548835) (lf 6124985642184786214924) (lf 2617548835) (lf 2617548835)) (lf 1663051) (lf 132507192090831) (lf 112160655638556)) (node (node (lf 1400875) (lf 1044957169273520148) (lf 1400875) (lf 1400875)) (lf 132506252353681) (lf 1007723) (lf 8412670159695316156468))))))
set_option maxRecDepth 524288 in
private def p29761 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19062768560814700fc05186410c692eae222836696eb0f6c1b04b2f8c262cba5b7c2bf16a52d8614a82e4873f0e7c0204b498cf61bfa597c25d0b452c4619587198652097430a47158d2e181213ac23904ea0812389cb0909f51c4607180268e1f129430a470d8e2e182a384c08d08051c1e353870a88cf119c571463181b22d4a2bcc3cb0af100c601886308e07008c5a441b5804606d2380c5fd16dd080e01a820289330f2c24c46fb847e2d8237bc60316e91bb62fe8b2e8dd70df45884027803e009a2a8c5ff0aa1154e2ff85528a9f17fc2a7454d8bfe1532237c60108dd11ae300846a89f717ac27d41af804606ba021c0310085081601a8204807f00c401f4383806e0e0a1aec02506b906ce01181b2836f008c0db41b1804606c2060c021018102f601080bc817f008405f40bb804202ea1c2c0370709010601880408dd30fac1d042a98bde0aa2213c5ed084d081e01a82068c1717f430542e58c060b92238c60108e111b6300846c85d7180c17542e98c060ba2173c60305cd18362fe860c8c2317f430844fd8bd613f227bc5eb09ed13e62f584f88db71c0c37d46cf8e061b6a358c7030d611b2638186ce8d431c3438446998e1a1a82338c70d0ce1105e38084168cbb1c0432e46418e02190234bc6990d2d1a3e34c868e8d071a6434146778d3219da32ac6990ca91b1e36486c68d771b2435d46ad8d921ab2353c6c90d4d194e36486528dcb1bdc37246dd8dee1b72352c6f70d491b4637b86d08c3f1c6430f46df8e321b7a36bc7190dad1a4634886ec8d871a4436146c18d821baa35fc6e90d7d001e38380068cb71c1c32d46058e2a1812385c7130c091c2638586048dff1c2430246fd8e22181237cc70f0c09178637f85e08d531bf42f0461f8df2178220bc6a9082d001e30f8006968b008c5a24b53812e00845a94b858c022e12307c5fd0c1d2bee0468afa975309745b94ba7829203b406546758dee19d25d2c14901e2032a5c3c13d00460b045c34ba38982130c5d0c41d08fd2e7e2be861a8c5f0afc3174a0985720aec5044b9d82a61912382c14900cd18f612b85a480b318f402c4645811e18ee1e880668c6318c40214637803e016400f86370c761c1438086270c8a009c05d81cb056a07020dac1b500b12d1611f8b448d3b1c1c34e4b9b8496019a140c28100cd1266304849896b301645ac80bc973309340334b9787a213125cac2c10c5d2d5e02f828c892f131c24b4b49969206c23cfc3130f3d2d3e2dc828c8ccf007c0e880268af3016c03086090af2169c146462f803e18bc3608667035e00145a7462f803e18bc01341b596ae06d25c9c5b905112d46003805916a2187a5c8c15505952e3e12885a48c6318c402c46398c7201625c6c2510b752e2e04082849713016c142462b8c5618d25c3c0970175080e1718202970b104c242846c9707093c1974b81849a0a125bfc71b0d0f1c343434b7d849a07025bdc71b0d6b1c3435a463f8c7e01625bcc1b905951a4e0de82ca8d0b1a4c3424b7787f21702307c5f3091a183a5bac29706320b9a5b9c3d300cd19b6102805916a219b2331c7010cc518ae380862a96e3008402c8b59018119ee38c868484eb19b433d82748c671c1c31946798cf209d2571c5e10c0a2b8c37c4b6f8c1e1c5e3028ae30e2d189636586250e2e2c9a5b6cad30d952d362f08b4d0d952d8601a802303062d84102866116d71c1c3364b5796ae198a5b4c02316c118c631b87050c612d9e037822104e92d9631d805896c70f5c2624b61830606c25afc09716a919ee383867a96bb0f340334b5b96b201625aacb5500b12d663228b578e0218ea5aac63d161e02ea321c7050c852d0e01380591686189a5a9c13b0175197e382865e96a31c1c31c46478c8e1ba43324b4f8176009c32187050c4d2d3638c86f88c4318843334b4b8e361b8638686e09693199c02c86210c7d2d1e12a8212968b060c0d7467980b219e45a1c7050c6d2d0612c81c2967f1c7c37ac5ad0c47188c37a4b3d87c20eb2196c3db09a90cae196806106552cee2c186169673031c1674b3780920ed259ac04906820ed2599c10502452cc60468178965b18142688b2d0e151a4e3128692965f17d43074b2d8e1a1b12595c4191653029c2154b278bfa183a37dc6fb0bc12c961fe85c09647193c355c7030d552c8635d86c90d191ace38c86b2963f022c14246af8e321aba33fc7030cfd2c7612b8210963709541074b1984a6084258bc34f07592c561c583ac881717f430585ab0e2e1c6437744018802017c2054b1387aa0e5a588c37112e51a6e34d8b0f8dd2191a586c3630a3217a2585c5eb09fa2c2630286cf0e061c3a583c3d506c12c161eb8396960716ec2e1825116030f7c0334aff8bc6112257ec7dd02fb0bfc422417782fa016c0bb4afb89a62be61e8840895ef01840bc4af581160a2a579c3d5071d12fe0cf850c897712fc03184ba95e30f3c1b14aef87522bb61e6838e95d70f3c1b04ae98c020e04573c46b15cb18143598ae38e321c22570c25704252b7e30083810aa11b3638686cc95bb088c56dc6050cea1bdc3884ad98bce2b5e0de82ce95ab18041c0847095a71c6438b4ad18bc614bc2958acf84b60702566c26d0b612b2e3018297061a0b92564c25303912b1e3008485082611aa562c26d04452b0e1f483ed10cd) (ReplayFast.packedGroup 6 0x11ea69bc153021d00c603883bf0061294628e8bc8807f01ac01f8026949329240ea8a509a6b039c03980269a671854197459d80ea009a2cdc59b00ca1672631c4e118ca15bc6314d3182fe06bc0cb865b0cc134be22a845910f134660438d18947b05fc51e469b88ee04421aec69b06b934b620f85e88287050c05ec43b017929460e88a5082cb04840b2493b8a0e24e62f1842e926f24dc49d836b1271010e11080429a5705fc0d74d2984022b2a693c56f0a2534962b783151919348e18081109a4301d40ea823b1685347e1bd8ab08e07060c3814b69847e2da24b9c97306da25b268bc36d12ad28f60e68d16947728ec1b98a3c95770df455d4d1d8bc6112a68dc5450a8613ac2854c4989c213da51bc2451729268e4d18a1d023e26ba4d1c1210236268a491c419189124861c5855a922b04ec51b49139226248c488811d1241244e4898915023e24b2489c1210236244a52dc19109f9292652481db14b524a6070892893a7039c07180dd13a503060db8647018134660f8802e9a2f08ec381462f81ba18ba68ac21705fe0842689c58f09de14aa23ac475022d344609d80970181343e11f81b69a1b0b7c16e879c9a17023426b4ccd87b215541c84523894a1c3c5e28c37193e333426a8ba7058a1064223852315e1342620e85d30b9e11ec23c80ff06fe0b9c65a854c9a0f03fc1bf847c9a0b1bf4372854c9a071a3435d846c8d731b9435c4d01809633fe1cb83b0964700f45914cfd8b06185267dc4190bd133e61a58cf789c613da67ac0c719e7107423c8c6b089d33c61a484f699df106c269847b02563142676c14b18ed108e2ed842309f533ae1c583b299d3138427b83a119cf1a9c3694ce589da08242ae4ce3807a338637e86a5074d315e2718c570a99337e244846a8e0f1c1c3744cdd8ace13a42a64cdb87f601241d84b2382522c8c2134cd98d921bca66bc48309a133562fc84e915c5334e2f68297063227aa668c3e90b55333e27085eb15c5333620c84a50891332e569860c99930e045634cc78aca1832662c57b0b79330e2b2830b0c2d33064f1811d12f9307e60f8604997f138c27c4cbd870211aa65dc4e304020e042a94cb98c5a009a65bc6fd0c4616aa65ac6e50d1532ce37a86fc99631bf4657c6d109ed32b6372854e995713ac2f44c9b8402300e601854e975b1c5c30645af8dfa188c2d749eb8c062eb24cfc99f193627ac08f89aa933f267c50c4ca98d1e0b9a653c105178d3296244846c9947188c37e4ca18c021a8264fc4a509ad32762be85c093b71b3435085d509f1267e4ed8121133d326e08d811d1309326612981c2992f031c20c8449089632561ed8362992717f42b986a10e3632325d6c20117592d660f281c2880f023c2034a37812e2d62512ca37023a2892648c245028a2d920c9c1d102fe064a647c0df017d32362f8860c9917022c644c14b00cd321e0458c85829a019a641c3dd06cd256e2dc83cf0809253e4a7895b03ae297a4a7c1d303be253a640c34b161531fe27184fa98fb037c4bb4b7b96f611b263dc3dd0c2931e629481c88c57093c194403f8c5600fa63bc25500cd31d62ae8b128127024c04b897896b300845ac4c73894a0caa638c2390302086c1024c6f80ca070a636c3db06cd31ae1ea836296b704dc5ad80be98d3054417c825506512fbe01e83a717de049a633c6bb0e421ae437285690a9a0a3e2e7860a850f0a3c02e828698cb138427c4c638a2a318636b86ca98bf107423d4c5d8ad2183262dc5e30a0d316620d842898af13dc36486e298ab1bf431185b098a717942854c51883610aa627c38b17b5313620d842e9897106c624c34f085d311e37f86df0aa131160cf82b298870a64616442d883210b2620cadb044d30fe37e86e50aa530f62f18c3b8a1230e600d8506986f10642154c3585320aca619c38b08fd30c61a7850a985f0fe426e4c2d818e0b32615c5690aa130a63558688984f13b42ad4c25871611e2611c6530e1530860638448983f19540934c1d84aa0cba60dc5cf09ed02be057842e9833106c23c428184f20a0260bcc1109b130562c5858900ce30441ff84d89827162c0334c1182e205a40334c0f82b61362606c25d0b3d302e050812698130f4c26a4c0786820eb2602c1510c31300e37286fc98030fa41d14bff8cf619325fec20b0ab92fee29d8bf989da14225fbc6ff052a19ec1754a658d4a1ae2507c161024928265078a09057e29925fac3d107fe019a5f9c3d90b3d2fc6208847097df1a943284bed80fe019a354c6dd0d512ece0468bb297d713bc2ad4be986ea0dec5434be787a6167a507ca09141d12b62568be5883a11e25f1c14f021d2f8623a8110972707b45c94bdf857602ea5eec285051616d40fc429b8536043a5edc41d093611e25ecc0fd019504ae0a3812b021d09d610d818104e92f5e03284048a47148c2f44bd589e217a25e9c24f05152f4625284d4979f10642144bcd960613525e5c5890c292f261ee8362969f023c5a74bc796920b9a5e2c4a50c312f0e0ab80ca9783164c30a4bbf857e02ea5dec4ed0a0d2eee2be855e977309441424bb784862d925dac06508052ece2698178976305641944baf849e05643224b0182b22c025d4c57f00cd195e0aa8ba882cb059402086330cad2eb65a482e4965f0f7c5974b0184ba2c025d5c3db1755)) (q (ReplayFast.packedGroup 6 0x2e3c2e1481d891a1c023b6c4cf0d461db240dc29d059d1db640e84cf0eda17b4418845d0bfa0dfc45386fd0dca0b54714882f114a0a7440d483188ba22b240ec45d100d206e40d84eb0a6a37e4583850707520034375481b883a111c6558c6a9027022c14287c580c205d23b6c76d0f8a203618087908f8b1db417f87c506021dcc3b581910bfe17b437e86d11ae91f16180878c8edb133c3b687c50d4602842f688c1114e17f40b086050caa11440918dfb111d1f162ff84cf0eda17b470b87c51b0d20261fc84d88f8b1f143fbc5ff1c311f2e1a584268f8b02842ff85ed070e0dfc30286fd0caa1b9416d88b71c521ee445787c50a7206f41fc85c31aa62f7c26c47c5914611446b88dfb11151db63b688108eef179c17d477587f216ea3b8c2830edf09ec033476d9026386440546a387f21352267c2ff099e38b4351876d1bea37b23b6c2ff1c5a2004351c4cf060237d4351876d0ede0b543bb476f9bea0c043c68e1d05aa1dd23b6c5ed06021db43b88e2f0edd1a8e2678df505fe1a8c3e287ca8f9b0e9467384fa8f9702841bf87cb0fee0b543e685d7807a175a3fbc2d510391f2e16a88308f8b0bfc26786a31bea0dfc2ff85ed0e161a9c3e28e1d1bfd1f163e287cb007a387a3e5c2d50f951f1616a881a8d4733f41bf8abb0fee1f14404880d069a00f427083a51c361a8a55dc7fb1c3a202a267c4cf11020bfc71684cf05fe2004459c5ef0fb638cc43d47699c2a1be2267c301099e1e443b2c301099e17b46f9837f0bfe1d941c883d915761e5c718878e8ecb0bfc18084cf0eca17fc1bf877f0bb21e323b2c5ed0ed21d9471345d9869a17b438586f91a4e1a9c36483a5043e34fa267c2ff1c5a0bfc2678e23014217b41bf87eb10de00f42eb88b30bfa38822ebc5ed03220d342eb83a505521a942ec86fc9c4717b41bf88130fee388c3e244cf85fe38b42674e358fde38a43f44e318dfa1b947144abb8a6a2aea3e1c1851bf1133e3e182ff1c6217b42ff870b0d4e181432a80a106fe38d401e8e1d074604a41f0815b09b2133c4514e358bda21a4719c1911bb538c63eb8e1d0fc938be1a68e268f870bfc3e18e2d872238ae032805f079a0f646cb85bb0a760a12714c4e90ae61532713c4e30bfe32c23e1c2ff0f85389601e83a48f8717fc3e184e30bfe17b437c86c90ff60d3427b47f5811e0a123e1c5ed06fe1fd43e18e23807a388638586a71c3f0d1c1d24e1d869a138c2ff85ed1961386e36484f69c3317b470bc6f90d9233e270ac6c919e1384e3648d3e9c230f640334e0f869a383601e870b0d4e0e92705cded1001382636986d50d061ab4701ce030551381e16a882e9c0b37743b94e038bbe109a700c3e109a937fe16a881e9bfb0b6c3d54dfb81fe317a6fcc4eb0a6a14226cbc3cd1b2d37de1e683908d03061458545d78d021a0c35686050bae109a6fac31f0c3137ce1ea83909be3202c6b988109bdf0f642d24ded85aa20a26f5c2db0f6d37a616a87789bcf0b544164de58f3a0b5c3f84de388262b8a6f0c5f1115d377e2f987009bbb0b6c3b14ddb8bfe138c6eccb0909f1375e12e85c09a0b17fc2718d049bab214c3c8810511351d4e0b0815d0ea5374e2e0827f0a8137461e684d49b9f124c2354dcd8be6124c3804dcb872e0f341da4dc985ba1d5a6e3c5d1164d37161a880ae9b8717ac4054dc18256135a590cb2105d536fe1cb8063019536f60a8832e9b770b6c3df4db985ba1d7a6dbc3ed0b5536d616e875a9b6717d418a860c82cf059c0334db1863e18726d7c2810b8136b61f084d89b57073c28a4d618d5a1b4a10bc257042d30fe61f85c70b92154c35c8470987f1bfc61f86b31ac136a60a781109b4f230444d85fd15c936960b081289b4713846584ae595ca366a6d0c6f10b552af62498abc9b3f17c42b7860a9b3b0c741664abd86b62af26cdc41119bd209e16a88269b330b6c3de4d9787b217026cac0d301f51c5638a83389b2708b42e04d9186b6144a6c7c4e90bee187a6c6c313109d362e1b085329b13006c1da4d8785aa20ca6c2c2d5106d360e372871f0c1936061a98d7f834a142a6bec5ed100135ee2b78c8c9af3051c0334b5b80422d6a61fc5ff187d35de1388c549aeb0d2c63f4d738bd6349a6b8c161024535be1f68c549adb17f462a4d6b84ae16f26b4c253042d349e2ff84e3187d2fde3018bf6983f17b40508c1e988f11444014bd98bfe311a409c5fd0bfe204a0b2c15717b101b603681649a3f17c4693462f83ae18ba674c34919d132460118c90963b179458e4c8b86ea347a1cfc071073d256e047895a97bf093c6454b93811e2e4a120c14117bd080e12082028933051424c469b82a61a6a63cc25b18f1359e18a86ec976705345d9447582a611d25f0c15317c13596129820e9ac714e41b14d618bb611c26afc10b08f935761ef825700cd356e2f786030df935660c882269aaf042c69c4d5595b608926a9c29d059535462f9860a9a9f06346324d4d849a071a58ec2fb05fe2c726a5c2bf1a8535262f2852e9a8f179c1674d458106014a6a1c17f039e06ba687c1831a1d35062578c5e9a7f0d3463f49d38bee17cc45e491f93a60384072891e957713ac29546eb95761bac4ba4abb86ea2aea69ec87f069a21b269dc4fd19b216b23b3c17f048a06ba3b2c7650ed20d343b34d398836) (ReplayFast.packedGroup 6 0x34fe6b08d3e9d7f1b4463f4a6594ca0e82665cccb0ddd17662ff85d89d7b016435f849496f717cc209849316f62c9a75dc5ed0e013ae614985fb0db53ade2418700851f0a3c2a745d9870217626e7c4131b9d3ad613885ac9d6717d43804d839b063ac6271854e844f06441138eaf9d5a32fa40ec5f310393ab633b86d4995b1bf42718cac9d5713a42fc8567035a1452754c3d709793a9e1ec83969d4b1ae42a64ea387020e82709ce130df13a862f58dda8983112422583db09813a7e1f483a09d3b018c2014407880e023c032828a967b0dfc59e45af84da16ba603c37f180d3a6e1368cb29d331acc2364e978ad236ca74ac26d0b593a4e28a86d78dae1bba748c5fd0bfe2302747c6a10e361842746c3d707213a2e2ff86a09d13120c30a4e87888217a2652c41119493a1629d81a10a193a0e2308e729d032c4c2234e7f8bea183273ec3ed04d2315273dc269044539e622e882e9cef225420888789ceb201c22e88009b970b546e54e738eaa11743a64e7185b61cfa737c3d1070e0eb2736c3d7098539ae1368c549ccf399c22e8e649a5f399c22e874d1a5e21d2733ce6710f139a61b085309ccf114c4444e6588ae21d2731c4e90ace153a730c74305b21fc272ec05f0979393616a82dd0e89391e1f68acc9c8b09b43f54e378c0217fc44d4dcf890a2ba26e5c2db0f4135d66e583b29aaf092c1084d5180ca12f25afc6ff0d662b52465c5e7063e0b32454c02116bd21960de84eb0a6e14b2406c3811c711f862498d508f13103421443dd8a5e14b41ee83608ecb104c6e7464f8ad215342e7860c899f296c66c8acc874b00f4465412786b6347a091c1271c9a048c40881270eca048c2678127118217bc589837f0bfa1bfc3598e370832111a093c1270d460e92093c1231022133c6ab81231aea049c6fa880d05fe33f420d847b01fe22c44378791114e1fac45c88370322392c27082931c7a193a093c2ff099e048c6ab841b08f603fc6ba85ef06fe049c43788c10f221fac2fe8e44824f22a443287890fc217f40934d75824635d409184cf1c8e397417f8811068223042fe88b10fd6397e0c88b0a9cbb31642674e55869e10a271ac27b03e52aee55d85ba9b0b09342de4123824639346c24e3389d222ba711c2dd0ea13616091839502460dfc7118e3305fe36146e18e55101538ce17f8e23100e048c2ff8805102e1224589837f1b0a370c37f86b3158e11ac401840d088d388e0918e3506020bfc6c2837f1bea361c2f785ff1a0a1a842b28695072e186c6cb830b04c2388c71987e302c20ce272bc82d062a228271ac1231cae0bfc2f785ff06fe1bf468286e50aca0e5c032805f07ea16ec2e082851c6614e471a4e5b8102170272bc2ff1cad396624984891111395e2f78123162617fc1bf8d85112e22dc45186ff0d66337c563840d088e222a72acd051ca7159430a4e51862a1c02727c29d19f539366e883969c7b19fc36482a91c7a13ea721c41b1c85392e01e8a0e9c93308c6b847cd8a761432091c1230f9a133c723c34f18b138ee27585350a0d37c615382288f9b2034091c4cf1aae0bfc20d847b024617bc6f887cd1c46106c23d86a301fe38ec69387e28f9b37c42678d5705fe106c23d81230bde17fc3e6877f0ed6064437c86c9069231fa3e6c4cf0836355c23d83a51be2138c17f812306fe391c3f18867032200f41a487cc9c8f106c23d80ff1c75388616a87ce9be3133c6ab82ff083611ec09185ef0bfe1f946f886a31aae1e342f7841b08f603fc2ff8e21114537c63c680ff074a21a472288a2824703fc2ff837f1b861f1c72386a30ee6202c6e185ff100e1be43858df102c21b243298123024a026410f842f068231fa723c77301fe0e943fd88071c8b00f43858653141d390e2148e4180323142093c70b007a194c3538126874b37441c84127874a049c71ec341013210ba71dc5ff0bde388638586531ae202642154b4b8836175e00d8017085d133e2eb84cf110122ce2b98e2916963232267c4cf1c4238f471d85ef0bfe175c37e82ff0da222cc3ed4e3f853a0bea71ec5d710f538ee2eb88009c7338a45a58e1a9c6f229c4478ac7113538be2088e2d881e221a715c15b0671203617f8e2c8baf133c2eb876597960e5a2ebc7650bae2032711c76b1c661e32710c2ff1b09386e2b985f10c15385e0de8d529b4f0b6c3da45d7899e0bfc6c285d695cb1be433f86c90552177427c45d78eca133c17f88110bda0dfc3f588b10bae369c43786a3114d1d9617f84cf1b0a1d942678e1b0d4617fc2f68e1706fe17fc2f688a315ca225a70dc7f7116d209e1a588269c2b17fc70b4def971a37ba6c2ce2b072d175e05085d6904f02847048c7e904b17fc2ec4821891a182a267c4cf1bea18542b28e151c3636144138cfd1bea0b541bf8825104213a42fb835b0a9a387e37186cf0a25387619186189c37200470ac4cf1c2a35d66ba88109c2b385430a85651bea33f41bf85ff0bda1bf437282d50a9a13a441a4e1599fa18542b2837f0bfe17b437e86e50a9a13a44074d859a820bc430c4d759bea3612459c191197d1db627485731b21133e26788b30eda0dfc6ba85ef110a17f444086fd0dca38a443f84eb0a6a0d4c2834ded86a614326bac76d100122ce17f876d100222cc4404d278bde38ca5c6cb8d0b852e3e29d85c29577))) (q (q (ReplayFast.packedGroup 6 0x3a025f2c4af17c932b62f58caca00320d416a880e9fff051c087463b8112056431d4ffd84a6019a7fdc3cd07560e3a7fcc4ed0ab93fde2be85bc9feb0fac5964ff38afa15727f8c4ef17f93fbe1bf855a9fdb04145c24feb852a0b9a7f4c5e5059d3f9e2948f3298c717c4631405180a20eca021c06f0085212e2fe884a90ab17f442a4dc38bde370a66ac5ff19a915e6124857896ab00845aa4bdd84a22f727f2c5eb0d41276e2f589da9fc7129426c4fe180923c027efc5990c2d3f7667e8583167614d45d785bc9fb712ac26c4fd9811a2dca7ebc53b0a113f5630186a09fa709b419c4c138b12304a7e8c251190d3f3e24f84d89f9b12243764fcb8aba3594299416d87b2136409683b0825f04bc7df816c9f9331ac57883ac9f8f031c61085e705993f161af85850a553f0e12d85bc9f830d3c2834fbf86a63a120b6c12f1f7a05b27d8c1bd07b905b60978fb102d93eb64498b9d88a622120b6c12f0a7606847428015001e00640fe8b9d025e14ec0d08e85001e07f40fc824d03920a0c28484ed0bca006400a8c3d060205b47d68e669f7b0d547424fbb85a2078c2848fb98bca0b327dbc2cb1f6b030c1974fb38822109a5e6c48309ad2e7613d82830a762e740b48c1107ee2f325cec4dd09ae2e740984fb1834237e27d7c159065d3eb606382cd08073c4c079416d880616946668fad08f205b2201c4031f5e05b2201c4030b753ebe7d685bb08f20f342014f0d8836045a0b6c06302da3c32549ce59152622527d6cf350b760f7c2d24f2f853a2ce2097c3051e5e04bc6868fad060211d27d6cf2f1a1a2cac7d5caab1f4e0b6c7d4c4570f653e9e22b880288eb029c0b784d7026211d42154f2f860a3cba7bbc9eb111d3cbe0978f2f0602343478e816f09ae3c3c0b7849b094e3dda787cf0f05b63e9622988029bfb37f43fd4fa39b4e20127d0c5811f0a17027cfc5810ab93e7610082229f37126c62f48b3870222ca7afc3931eea3d7a7cccf751b2d3e5e0538c509f2b0d6c4494f93869e0ed242ac6030bfe2152425c6010c06212a7c8c57b0ab93e3e2e98b269f1b35942964f8b85ae1f3a3e4c31506261f227c4c31305cd092e12582129f0f10742f44f7580ca3dd27c2c24b04a215727c1c24b041d3e0610082e49d3b016c74e4f7f829e03327bec4ed1875331629a8cc4971301845c44f7b9e8a3de612782849eef02947864bb99e6e2ee27bac05f050930e62f28c389ee7054408b4f719b2e0e3a7b4cf410f8d08162a58204825f3da400a812e9edf0b3c1658155019904be09784309e332c9c3768f189ed30c147b480091a1a05bc05280fc9dbb016c76e4f6d8aca15727b5c7bb05b6203a77bc79b05b61f1a6bec5ef1af9274e4e98ef69ed30c147974f67818e2ce47b2cb41059939b6736847e9e7f3cfc3f7491588762452546c85b061a20ea544c2990bd125664ac8a8906de2a327b1ce8d08fd38b67698e2d10ed3d86084847a9ebf365c1c94f5d8f5e11743db4f5b8f6e0f9c3d54f59909a12344224f578bda3d0a3d4c6df0a9d1e8e3d1830d0f511e7e18a879e82cb05940794f55842a3cf46134f5386263d4614a89ea9e9f16942e04f4d90063d2e16d87b29e93324c4534f478626210a7a2c05d00b60cba7a1c31319253d063f9820110213cfe460820110b53cf62b08581041d3cee3f1845d0fb53ce60ab80fa9e6f017402f85a49e6b0f442014f3384b6070a798c60b0c2217c418988509a43008c6904e8384b60722739ce831ce6118c43c4deb90a615cc4284aab9bd6201a549c48d110d291640b82db0f810cd65498aab066a2912797ce751e3a11746f54f2d818e0d8c2264f2b8c22323444c848911493ca616a88189e4f031c1684f258bce0b2a5fbc5ef17ed3c8e73a82d51e4339e441448319062221278cc5f110693bd64248acb105939c66d98f190c192a0618982e4946728cc1988337147128ce54083331465343677a8d0d1ce13c7e78f82d705b21cfa78fc74505be1e8278ec7af05b6200278dc3151e330c4c40c4f1790863c56229884482f70c4c1728b7f0c2105b602f806302f5059e0b681669e27052c1974f118f5e3c3e22987b29e1b045c0984f0b862635ea784c3e918a93c1e47b8c549e0b129c781c0c9089d37966e58de49dff2054138879c9dfb3bfc2308efc9e032c141d84eff90ea116c3a64efd88a61d3a77dc44b1786111a77cc3f709893bde2f8888c9deb34343a14d999b3220426dccdb9102d3bce0c8818f0f353bc62a2852a9ddf138c2a64eed83f600340fa4eeb894a33f2774c16f193d3b9e2b38d909b431b346d04d3b869634ea772c2dd10013b8e38e8b269dc33a6437f4ead9d5a08a276fc5f30bea20aa76ec05f09893b6e18a87171af53b665a68c649daf0c8476ac58b0c2d305660a86149da7104420988749bb7159c6ed4ad587f60fcc03346b98d722b52237c54d0d7211ba5afc5ff16bd3b462f183dc9d9f0b743aa478986821e22766c4191d97006c21745df8bbe11b2730c0991d9539367268e609d970d042184e239c462012764c8171d8f0b5441d4eaf9d5e2b1215ece07100d0ade350869506720adc15e8ae29d8b160c67e85bd175e16ea761cdff0ff5379e6f388049d8312dc30a4ddb8bd61a8437f8ddb0de21b7c2d6821b1d6101f603e85a9047a19e2709c1910fb935862f585ff1c25) (ReplayFast.packedGroup 6 0x6be0f88b4e826f079c86140bf84b200144bd8137001e18ec4c3898f0676070c21d850f06ba02fa05dc2bb02fe073c12281af0cca198c5878b65000202ea3ccc00521b5110e15d8976832b079c221400593220654002897f048f07ac6374005800a26143cc8005130a0214007802f130e0354078897714a205044c98377131a091c5754ba59a8625f20dbc9910a420652002c1b700092dc6635898a8f3307c4221c331130500160028195a1aa2622002c08519da2604006897d032a07c44c1823f02fe072c0d58005035e19845b58c710a8e29444c9854b1316003c5838b13083a10cc635850f132606ac22189771a2225e48648448832b02146768981047e00344be817f005e003c078898712ee2f7c15f81cf130608d40d7821b0cc2413432d8361032a10b41a58798836f0f3c4c680c1801e352a002c2b512fe0afc5d289768007050401082c100062d945b88663000a06da001c00100060302688c1b70c8e34422bac99307920f2c1e28989131e262c8448b13186e126c25788310aea229c871c45d110143861be8910a1bf0dcc4c650dd8a3e2642865c5270bd1352e1bb8986848f10cc12390cb001a352c4be50cb8cca2c3c15f80be98df14846378362a18f021c0335039866626121ddc2ff042d0ee61dc8911076e031c1b0837513110ee606380f10772263486d898515d626241e490cb04ba264a1dcc0c707760ee41df89891316264c8639038a1b70ccc4bd50cb878e432c4c750d986ea244286bc1eb13214356007836d130d346668c8982a1a70dc44c64b7d83ce2df283fc3d720fd434606182cc8e0700d438150cf875237da866c1cd04361bea865c3bb0c762632864c4771625431e28e8990a18b0cc44c24b9592ee31f45ca50c3866e260a586c33712f5110e04280f1001a00bc5d2842d088a263c2218c35218639cc3878db90c1226141628b0ca187261c1e7837713192c365ef8b0d1dd9125e21984451ac6263c20483cb0c12051424b50c1801e346a85fcb29021d42f60338c1317960f442e050938506170c04481fc908f17fc4234a8d8a522f22503c74b05ba1fea3e8c41921251f263e487d1061a1f52494c0eb1251266678d8a8c932b265410f821b133126564ca821d140d42ee81282cc908f18043018846a17334f445750b789522f2a80dc57b20351d860b584d68e7b30e40d447378e6e058c0ae87608e6f1cf40b08736a16b3e142c085bca16730ec1ab4ea582c22cca682cdf9039207da660c297061a27aa5bfc19f20152d461c08ea508d5284e2f58d0493d3179429549e38402416c5bf8db28f533e7410087a90cdd277e0de81fa93af00f41d349a98cf62b2a4d2c9e91352047c50b49a39982275a4a8c9a51426047c4f1493f8202040c5a8491b823e269a48cc9a313bd245e48c893f122e086c48d493f843a087c4a04919923224fc1108950a0e713bc8394d938afa364c7f94939869e24e4618449d870e127423c4d7f86aa35fa858c4af0c2942be2998b070ab542b61a68cf6a157052c16643ab8756020c1e68404a153120c59650a7839207ca852c16b094e135a851c4b7179542561ff9094a14321ec22e88a2813f1e0404f8772a13f162c2de509d84f606e40fd509b9fa216ea84cc5871fb1425e2c385bca12b05cc26e446f870211ba849cbc9089d424614a820105d5423e2a2852ca11b17d42fe83191759422e62e8b6d197d4226277855c9a9b40d46a685bca10f13bc842c58d0ab9420e0ac84bc858714cc84182c30bd13abe1008eaea10709640e05081864e033283fc473072d41f60c28ac4a0f70b2c167815519f60332713c5eb1c4d41e618f8e16a0ef106c83ac47f1a6e11e2839c58d0a5541c60cd8508a0df0fa42d8506d813230da7eec5830a6a3f742dd4fd187be3f426afc38b1abd41ae25c8618a0d314ec2dd506787be0f5c5f550658b1a14b2831c41d071d2986121823f04722982830c0c70895308620c8c20a0bf30dc82ec0190851416e18c829705c932f62098cbca0b3031c07c50578ad2153a7c8c4ef1f21102e2b785f1081541561fc83aca0a715ec5f5505184ae3f624cec12102362672827d0070ebd342e446875908aa21fa38bc59b0b3e0f7c30c464f8bfe342c372854d0c9e171c38b4d0b8e3e1bf42e2860c94bf0f3c1b34a4b9496073c0ec8a5e9497294c0e98a4a987f06f40fa4a1b8bfe30fa4f2cd0b09a926b62f686a09343268408f811b135926864d081211435277e4ef898893b327644bf49df93de04744ef49d993b204744f2504d930e0db44c4504b8f721e740c8879aa093062c0c6880a8c8b13b47c28644a08f054417c810ea08b055c06641db83b6009a821c08f0809410602d8063080940fe1bf8478a07b0a5c17340d182ae0342129c253038140ee043824d051940e61ea8368a01713ac8055037893e11ea81ac25b038d40ce0aa80d09ba312746e88478a063031c07d4f6785323d9a817c19f097e40b600c82b2a057178c7b1847aa0531854257902787ae0e3a812c5e70891408e1f48349204316ac66c84f68d531aa4289501f8bfa2eb280ec5e708f5406e277852ca0330ed420483890765405e0ff8b60a02b365c2bf855aa02715fc2ae501183560b2a807c6dd0e3d4036276900b8a6e1422804c25b03e9401e6bd8b6d18c9401635086d8a0070a5c507830d0c9a19ec1734e81960a)) (q (ReplayFast.packedGroup 6 0x264c1e2898b076e008405d897f047602f4002891103aa036404b898518ee15d458341438286263c01080bb12fe08ec05e80051222075406c8097160226120a1c021017625fc11d80bd000a24440ea80d9012e261400083bd07960f0c4c68993131609745ae40d9826e2624000814301b203320a1c137131200041dc80d301b311144c783bd0796263403c8992817702ec12c89850662008205fc1471f22433a05dc143017e263400083cf00cd00860108075817e2632010c983028602ec4c880051222000446288c707c201e42dc83cf12b6264c5cd8981048605244bf81830042072c0d886690cbe1a443138d3512f62bec4c7807506f6261c1d4898b0a9631542bb4021800226440a183cf029225fc5cd8981030616e403c899301760a34143824f0432261406c86610cca2dac35f80210406262c4bc8b07086631ac4c98519211231d486484650932263a06cc00501b224420a4c1e9049a071a0a3c3a90809050e4c48137800a436206cc1d716d103063318d0e8177001448880bb12fe03044c48511132601e486f40c18a1e02fc578898c817f001487040bb8a1e26440f4824d038500be06a80ca800b2644002897b0182263419b802f1305025e4bb81411729024e1ba814680f713b4285407980f226444c1833712f60014488837514a2262203cc001004501ce08b89788047023c0114059930a31dc4c040578a4a17a202ac2ff16320bea017c1f1001a16e4860402384a22dca010c2430409000602c8911000a25ec000898f02b240e2000c059122200044c6802f00462624010897f0266018c1de805701aa00344be83630a1e015451e83c880af0164488800512f6015c05f897680af00044c683bd00b22444002897b005e008c4c4802112fe018c0398151130a091416080570a1e0d9c6358433131600dc5ad4073804225fc02c8911001a25f40bf897900022634002897b099a0ef401189890266018c15f8b6f039e192432586210d8606cc287836718d610cc4c5846909290166000837d1319015e010897f000226340178245004626240018433036d0156000898d005e008c4c4802112fe018c019805712f2053c0a88977130a000c2198360805f01dc03d802e8047434c000c99100aa2444002897b004225fc0118983047601e4000402380c206ba000c055122200344be800512f600844bf800101b625dc0aa814f02ae024c4c28979131e198c019807519210006010897f012e263c03a8023006600044bc814f02a225dc4c280730582016204bc09702ae25da04bc15312f205644c2802112fe0b045c380598c8e016203ac3c7026e262202cc02112fe0154488800d1749008e02a8911001a25f4010897f004604cc02c863f161e1884049807512ed024e010897f02aa261415c8d4280eb0154488800d12fa00844bf8023026601cc049815101762612039c02112fe04cc5df4055804225fc03a898502aa054402a897712f201cc5878b6e80e7264403a898502b2263c02a8151029625ec0398097131204dc4bc8033004225fc01181330c5a199c4be80d900b104de1e58a5113250366010897f00c208fc11d80d8812f01d44c2815112f200cc0a5897b00e605644c7815512ee024c02a8991004225fc0998061078e050c6908915161e260c11f862d1302199c04b897c80eb01d44bb814921b501d60ca802112fe0b04122813300ea04dc4bd80730c5d01d6010897f0c9218840eb802112fe0b044c8813300c228dc3b38b4500ea25f406cc9811306025e1158b9280ab052c0aa897b01b225da010c02100aa25ec002814918fa244202ac09700aa039c010c1db0c8600844c290db0292110c09b40bd80f201d4017c97b000a2442010c1db0c8600bc04b8155017a25dc4c4802118f2264a05ec13302aa05440ac8977012602f44c741db812e189c0ed90d71221076e04b899103d207944c1897d00ea076a017c097005e0cea0a3caf1131104de0a4814712ee2d4c4bc402f826e244415a802f00ea009c3138643218a052c0aa815112f60aec4bb4137a1ae025e04b814912f602fe0aa9038812f02fc3828096817f04dc4c886310482264c4bb8249017e2622124c061038f14840e1409792ee00bc0998911032a025c03981c7047b323c5878cb8826f25dc00280db12f5025e4bd814b130a05344c7814712f201840e181c10482143c15a899316a60f2c1248649012e1b0403a8136838f10dc11e41b780c60d82017c061039610ec01781b7038d00be21d802f0c7625da1e4cd19132100be1e4802f08750f260e58630805f18dc0e5805b1322147c2908993131202fc06a802e817f0f240078987056a0dac4c680bf0f32261231bc1cb0af301840e1443b80c224444c8857916b210ea2bcc991122214844c4836f130e077400d897c8483018486e81c2847b263c0ac814d207225ea0cac0e712f6052463e41378af2260a010c021029625ec11e80d900ab04dc4884021930a06544c281cb12220084019800100aa25e40a3897b01b2009c31386430481008648880dd1222261481c897b029a263c1e58249039600840998b4300ea0cea11ec13702b2263c1e5815112f2024c0998061122201cc31b823d06751c1615a863180c2070215dc63112f1025e04b803302660aec5aa4637806618da31dc00512f60b2481c443b83ba25f21aec08b0e090cee4c881e91305) (ReplayFast.packedGroup 6 0x1f2653c7f305ba1d1a39ac4630e850406767880680fb107423d830305fe0c1c5df8219090635f42fe86ff0cf6329c08087811e8e210c4008e8f00fa3faa080c2ff06060c1c5df848308ba329a03ec565006635f40b08101165a28dc1f082610b52170463a8735039601f2653cd7d0bfa1a8438d8d67105e201c42683130e022aac16e85f10eaa0cec4524b9385fe0c1c5c984b1021d324618985fd0dfe1c0433d85d31f11323e7c78f889913307411a4b93883a0c1c17f8b9298fb2d2437b4c7b861a40f263acdbb102931c63b982dd0e7531be3dc82db101531a645288a71c3622b2620c3f90b85308e79487f2972b126c5ca4c1b89361a8a5ffc2d50fe52efe20e84af172635025d5d0cb059d2ea630c815109292e9645581610f252e5620e8c5f17272f8c2244b879592072412d8ff896e711744534b7183361f325b7c2db0f4d2dae1818f1c96cb19ec5a24b5b9f36126c7ff84d896b335c45aacbff16892d4e7cd849b1b812d3e2be90b0968b0c4c7f54b438eae0b744054b3f896e31ea10bc5e51ad2085c2964b19815610aa587cedf0bf620ea586ca931141262e046898a904317cc4104afb9d8a2cea222c2c90889007e047801e95f3079c81d4adb89de4192557c24f1e25274e30389d294cb106482f47158bde1c5203ec3bf00f929362ff8dda947b17bc75c4971896a38720a3c477028d25ae1268c8692cf259c1ba837106da25aa4b3c96706f60ddc4b84967955e0df44b34a378c061c52518c0ad186d28b613285710b59282e18585650c3928161a785070bc637124d3c48d134d12ce2598bca937f15bc39349b589be13da4d3c3190e01265e6d48054932b04147704993960e0eb24c8c4eb18611bd619886f4931f31648678c18931b05bc26c498b87a600ba4c4c297194d1da62f584e10ed1261e1928616930b012c780498393ca101426a4981856202d24bfc26d0ade2cfc6cf40f5801e03d244fc01507611e5644f81050f2925f640a897b85aa20e24bcc979117615cc45f49798ad215bc45c4977917a230c2b388c092b712d423e81510c3924a603384b30b2611f423c810f0bc636c430e8c690ac5245601e8adb045124462c68bea918f0b2c84082ce87770eec11a48c58a7641c23e2c019002233aa3d4c4e11b3e403c68f47998ad2368467b47678ac2156c12b85a28e4f332c2d54719a136170a336c0350cd915d62ba8995132d1c1620d905e8e070a5415446c3859a1b065a082ce8d7f09640e44691820a05741868b3317fe40f2342c3810d721532334c1052079199e14e8c2c8ccb031c0da41c78616071a331c4af19e9192e2b285a919ae1872324c4af0c8f107461246438bfa3b6a31fc6fd0e021b4460d463b89be173c663855c8c6f01e42f18c328c630c4c30745e189c217dc2f0462f88360e2c83a462d8bfe35ba313c07b002633aa310c51f2069182625485978b2e18522efc71b0aef1a1c35a85df05cd15d601c8995140a0884505452584b22ec228cc05d0f89133603f805289332db467b44978ad23ac224ac7190c3111160aa82590651110e51689a7043e28c221dc14b02f2017419443cb8402398a1e4c4a309b60f3c22643c7815a0f1621583bd8bce0ee60ce82b2876f153c65a82e4870b308c599433b837a2ce479380c71e5e179c224844b1e8a0f6c0ac8067049e00ac0da81f285833c6c41d42bb861a2b2c342833885732a4c456428d87162eea124cead09f1091625d81591675090e2be8616848310647d8423f84f6427a11dc0c3053a367210dc57b1fe1081e2c08ba8840b0d4421742038532076e05482b283ab02ac61b41c783fe0b920dbc299185a0bf4852832e836b005c0d9c00d01f106c614c8b38835f069c6fc419585fa3d120c1c3e9196d05fe3f687e307d61f5a0a7c25b1c2105261eb8c84804300844e189b5043626fa0a3c1531d510516577902709a9050e270902082830e045328cbc827342dc84a8066826f023c57c40e981d224a2083c53b205d036620c8e54817f00f462040bd8ace16aa05dc5651ff1025e0ac84c28127082c2b040798716158203aca930c1501ce2f282ca80b3159c27487a8806f066c805402f84ba3222010c02114e2087c529402184420874526401f84a216dc14540058b36168c1ec856080030004002808f00e90016002891106fa26344c18001011a2c32001c08b01f9000603a8079026e26241e780010a1e0d8a000c0031316264c09b8989079e000400f80bf18ee26042a580bb12fe060c04b80210476001448881d516d219843348b6b0d3a1a44103857705c2169c2028399070a11940838072803f000c4c58037026e26241e78097004202ec4bf823b000a24440ea80bd000200bc381801f00b100be00289110a1e024a00fc097004202ec4bf823b000a24440ea80bd003e00040da82b505822d0c0178976817f26141e780010282051409c8977131e25ec5d5844515f6134c59d84c2800704dc4c48c6b0a1e02ec09b89890042264c05f8985012e25fc11d80bd160e10cc0018977088a18744c880bf130a04dc4c48b07012e008405e80bb12fe08ec219800312ee11144c78609028a0f3c002891103aa007c06c8b4319721c9c35f849681b300140758910817f04dc4c483cf000a24440008c7718d602fc1bd8986812f04dc4c48143012e264c1e28b70812f000409b89890286)))) (q (q (q (ReplayFast.packedGroup 6 0xb3c0618199125a0054557492d8c1224b2497c5e7163124b60de82cb064e0c94033819904fa00b40f94735860e0c0c63886b586a202ac218467987162faa326ce550bc630c22e5c30706063812245c303060e1dcc17f877b052a138c0e3879088db180c3b4423987d60cdc2d8409f860e1e2c03484570f0501a61838303013e08e4034846d09161e022bbc57d0c29122e16a8c71192e1de2243cb3d196d11b6183806912d611743c5407d8a862fe2034c96b00fa08e404f82ff00d2213444a810505ba381c3aa8c9710f239dc050846d0d121a3435586530d76109c6058bf106820e7401c837f0766219a236c1051fd62d141858333115a186459984831d321932225c6531666056c07b406988ba01f411c85ef06060bfc243844b10ee210c300810505ba382c0348b491fd508f62f88489164d01a617f830700fa1d3408a80c7056a210c0e5843306160cc41888f471e4e22140dc906b0c2e18641ef806700d209f40168a01047a24ba225c487060e01f411c809f06060bfc2458577089604146f3444b883205845aa809916b20b5441d81151ade112c5d3800b08d915de245896b060e01f411c809f05fe325c0bb811505ba1d44836810502c23a945ac864d0ebe19ec7f5830b066241ac30b8619142e0f7c13bc27d04ee019a245c239013e0c0c17f82d5194e325c40c4487813e0c0c5b58d0d192e37921ddc27f033614ec5fd83bb0b7911be0828c7a88db28741ba892c847301f4181830705fe1dcc40287f3020a08e4236809f0606203c03e896b060e0bfc3f98773100e058440281050472121c40a848b102213a4362871b09a2386c1f08817214615dc185861720d61594609846f1a021fea2bbc30305fe0c1c03e896b0472121c40a809f101e1fcc3b9880702c22014082848b10221c6c70d881721461b1426883e10d2a13a419c82610b8215942c5846f0ff615dc67f80390096400c85e83270fe115de50c906b02f20214089837d1261122e4028807091615dc34a86c50e360ce4268826107c217042b2857d1e56205a245c30b0626090c40b44878ee6201c0b084870d8a0fb426844878fe61dcc402810508db1ad423685c91fa908e6181807d100a25ac40384830912205c30c8615061615942e586f1047236dc40a4239860625ac241807d100a201c24488170c320c2c183877302c2027c40785cb0d2a0ce413086d90c2a1594245848705fe1fcc08286010e561ca410c85a70afa2044274873503960eec6e1870b1806194c11c8a0f00de19e239acd0d1bca1e7461081d31afa145430285d319510eee0cd83bb16e1172e18182ff0fe60c1c3b981050d0e0b9c2e58fd4813f0c0c04f896b100e1cd451cc1d51ce9286650c8a3902a6044a04fc2ff178e027c18181d5194d2f1e04f807d178e0b740ea8750978f35c44b58bc7013e31cc0ea8ece813f2f1c4b5807d1ae20c0c17f809f17a2367444a88791cee381c5558105006e06f44518f27061630a2639c1610c0631ca04fcca705ba1d443aa874d020a3a942088b590c9a1acc33d809e98530d2c7f58c29084d367603e8d9d08ba21da6cecd7102c22f443018bc718e717bc1c24bd192d60bfc426845d10852f1e2f7830700fa35c418182ff013202848368c7301362f4414a860306062d5478e80c7037a0b441858bc69ae325ac183878b06060c1c63881d508ba1e026b7cb3f06c535a61f585b095f714e457d4d4b829641aa690c3631e05071e2c68617038e42225ffc4ed0bd12e4e1a0807a96ab30dc705496b80fa0c1c18182ff12d62d545ff8b93013230dc6be8c8f10960b5440b88050ee634660828c7c97272d545ff82ff12d6323c03e830706060b5440b88050ee6041437b868d0d1e194c3918d191726359a1ddc01507752ffe5aa82ff06062ffa639c7f318e61dea5aac30312d60bfc183807d1032323c764831316aa120c3f88779105a04146908b4496ab135c0ad8b55013230dc64fc7f10ef202847054b558fe2379c3bc810516aa2cca647c4a50c32327c390c14b09291af635e86bb0d1e1c846474d218d1a1a3c35d87231b8e11b2681c30d19ad3226197824f1bad0f3e1b1832d879e0cb25e8c10510ee0284402496b9a0625ac6904aaf85fe2e0c644496b85fe340c8528d4b094a128c0b9896b17a2031c2f3844b01f22abc0334d4b85fe340c85280c7204a2f4268cc80516661dca681c3070606340c6a584a51b71340e181830714ca026c68c8303060e01f45328d030906352e26b8cb90192052c85d4d039a960b743a6873b0ea204142088d031689352e3a18c7102ba2014189810516661934569867b191d34d62b48cb69a330bfc1818ca71a3242940638bd10bce409422584a50946019c690896b155e03e2690c0c71a3f03dc00590309a3305cc26e808920612f466168b3904b20cbc5e8870e9a23325468e4d0f8b222faa66bc1050822331e681903c955f031c17f81b5001232540df82d1155e32224b5c2ff12d62abc60e8011002e08d24b5cf271ffa004400b896b046931ce0508842878731cc588406b806611a41e18ebc804f01ac0134cb993ca05d426b4bd197a2262c64f4b9382b62f3204fc295020a0b9c2368db90616120c30c409b9726027c04e809b10012e4e3a6873b01421d0a03ec2ff00fa0c1c5ca470589361074224407d85fe0c1c5df807d0e0a20c203ecb930e0a) (ReplayFast.packedGroup 6 0x45e7b981171fe312ac30c4597896e165a7efc3251fbd3f46145824f04a218727e5c155089d3f1e00781f88483178c1204fb183ea431c0fc4f718bc6362a23ac475014e005421840818102014a496c4e1007a24b2105c57d04163dc27c7c6e10db13dc662b86149e570c7c5e24f01894a2f14387832318260ffc0b984da964b3dfc1664af9853a0c7c616495b893e3092494c49f072211f2146c57d07160a3457c8ee712b608241408b2512513b9e146820f1db709541214e5b9a8a396c0294af980ca017c0318af89db303fc23e4ecf8c320c9c60a4ec98afa2df2762c3e115993af607f8d409d7313842fb8ed89d5b043c23e4d73840235ca754c09918693a661858242930b0fe425582810b8215f44c28c129cef17941218b1b1fe539061fc8e1d8d462c1434f4e1189de3f2a607c483181d37a65838fca9a47348c65f4de38cea1b4456284f903fe137c2ae4c07980e3bba6a7cd4f031a099c691cd230da936be85b8bf51b5d315e8138bba85872cec2c184ef0586414a579c38118ad0b0e6f18af3178214e41614baf8afa16ec7fb8615175e090a6f1d07315e624425e0c38f1a022f022b1c4ef0b1a158a6edc4e11bc5375e17a8c329b8f30cc086838b162a0ff419a8207041a157a17ccc33184a0e2c17c855f16020ff46e0c045076136de00a8011085d2cbe00a801300f523967ec801f11c901e603c82f9186501e61c580790abe13bc5974da1987a11e26afcc251abe178c6b84d9d86a6189a6c7c6f11d2935c61c58079208e11f22aac49f0bc611e42aa8b7c99b3127c5aa8b7c995f05cc7e74c858b1a3fc25bec49f0c292be61c6892895cf07fc05d4abf8b1a1852556c49f09ad29de2ee854e94db18045734a4186de29b2513c4e91dcd286666c8c648aeb0dbc52040df922e037c2ba4a118ace3a52506c465071d27a62f3842e9347159c408499b8c021be221bc437142125462708cae9283074c4a0493b8bd6368a3e4c03d07ce0d241d3456b92622ab2297c5e50a5e2b3c4f445278ab61584264c257041d0cd61fa83fd00cd0a6e1a7893a848f0d6c55f42358ad60f8c2d541c1801e10c2078c32720d5021618f824280430084294808503ce091c2de40858042091c2948a1880df01bc4d1402180560082037c9510242046c4cd402195f200840df800f00de03c4042800b0296019c1af832d0862399a078c00b004201bc16480f680df003401080f106c2080c1ed8aeb00de091c26d833509922aaa078c06f0042031c00580f680df00840df808500de0d7c6428fc680df003c123802101e20b3414e8c290a52149c5838aeb00de2fac10b406f8ac63664506837715220cc455340218a522df40048247001a094c0e0800b00c209646b890cb004208d406a8dcb1bca0bf4182829b0c2e1f2453b8a2713ea2a0c03789c89ae3179c1598de49a4719dc7ce4a198b7628640348aea9a23316473348a9806622a2680c473204d2dee0828b7a8c9f15a43274ca384ce09c43f644398bd617b443d4437886e10e45504c7390560b5c3d94c2985320b32605c83305ae1ee25fec839061a215a5f8c76305ae1de25e8c61709892f1e41c82d70f7d2e063df826d0f352dc626e814d09a92dae274856716a12d5630c84d7131613525a6c017169300642854b338c02368a57fc09307b22ff2559c02d02e60242558c3ff0b812abe3ae82dd102929ee2fe860310b52496564855c81af037406b892493ab2754071892a9487348c17d4a1d9aca2d1c1654a198b7616f40478b8085ef054417b810e942f048c60c4a0d956e29ec2a58ab28997344457f44c98996132452149778b8218540448f3481470644803409588a6224a037c06f043a025408f80a292d7185c7e88618926325e44bb492f87f21a7a496c267031a092221ac435086e283239ac5e50a591a7e1d8801507591a16209861f820a1a122e5c27f0a7216f2245cdf90a6a08c42e141c788a61e020a2d0670979027e183809f0f0201a42298782813f027c2148307013e071c3c987350efe0c0c3b982ff0ef60a5430185ef00d21e0c206841b0b962dc43c6814509161e3c2fb86db09c22d320a2c77f0f0a0a5430185ef0f22051437f448b9f22414c1168f70838f0c1c0e3878d0b4e027c39a877f00d21e0c1a483e909161e3c29e835b156a297c558448b860e071c3c687350efe0fa430f85ab0aca0d2417f877b0c060c0c3b985ef0d3e13dc5a4848a8d3f180c3b985ef1611122e17f83070ef60c0c3b984e309161e443cb90890626405a30fc30705fe1dec30183030ee617bc65141c7860e1cd43bf809f06061dcc034878305b61d8c01b819b0f1e142c03d85f709be1e441f48ee70dae02f204fc30706061dcc04f8ddc828b104c3598cbd0906124c3cb8cfd1b1e1e3a04fc30705fe1dec30183030ee617bc37f830700d21e0c49684130d3e0c0c3b982ff0ef60a5430185ef0cf6027c26f84ef0c3e17dc3c7409f860e027c39a892d08ca0514034878308261a7c181877305fe1dec14a86030ac207fc17283130f2e071c3c783550bee333c3c6492d860e39043c246db89c233c235bc49f0c311a7e18383030ee637a41838791060631c418387350efe0d0404f83030ee60bfc3bd82950c0617bc0348783125e24b43c785f709d22c64206841b0c3e1b6c3c2869f0d6e32f41c084831c020e82496c1bd0596)) (q (ReplayFast.packedGroup 6 0x439e3c68897109e34644194a8783fa14840f9495592aa20da4f6cac310e20f9c45549138a862ef2037c06f122525863d7873f08be1eda1b7c9ed12c20dbc1bc8a9e93db2a644ae8373152d277638783d31819268639d84610f01047648c891306de268400089ed023a27724f7c37906e62a1a4f6c9ed06de27ba4bac4ef19f525b64b6837b06ee25d24b6c96d06fa2ad212fc25f00cd404e3ed84610e81246e27590e68813012420441d18af63842037c06f03a2246a4b0c95f06d625826a4c51f03e5345e5838c83184d2906809838e8c43094c3108ff892ab211c46088b10f22214c68b889a929325240e98a4112ae25641b589549a2f17ac68c41e783e2079c6a44c8b9586220c22e88aa97d33e447fc854094df17b448a4005800a1572535cb070a3a309a4a9cbe91a2e254a523c881068e21ba4b7c88f08a622024a4c96f129125363c8888110a6335c44d422b8456355a0ebc1df03ba075c5234949929a25241b5894a9483075c4b7c96f06f20dcc535496f948229ba4b4c95506d6255a4a9c95312de152c4b44973991625ca8a8c7b306b61eea8a7c74f0ebe2c3c8a6c5690e4d40ce819846308ae1d3a819c75508b6222205cc0b91065034681980d10c31452e3d583810f6921061008c028fb3210410087d8a29308043ed51478f1a213c4198cd7112d167e128859ea28b0d1c6714705818e1c128a0c4a51d9d24e68a08938a2870fe44c284d8a2830d3c0098d74a27f341c09c513d9fe233dc24f8b7d1d5a0f641c84cf7863e1ada603c6cd0dc2301c67b4caf9fe218247ef8ad5195e019a839c1bd19fa160c29c9072a27709b489cc3ed226f180c62a5135866216b2084c109125144ce12d8616a26304147c4512f815624e2629c19f18a63112896c4eb0a6e141a4f4c9e9056544ae1988f9c9e030fac5664e1d89ee176c2134c1b87f2306c70e4eeda16e3bac5e284a51e022c441b18eeca253004485f512786a6142a892c16f185d448e3b885c0a24315a4668511f8382446a88ec53b125e1dd462083d90ee20e5c0b584a11011446e07e80f902d6034a083c107033e17947eb5119834e443a7b1c41b1ec634e268dc185132121f668d850c8ff30f9c3fc485d90fa1b6c42e511787da02f288acc6b17c93dce25c8f72a22709340e45111833e1f32887c0b31271132e27584caa21b17bc74542d3863a0b4a4c2c49f130935be6b78364a17f0fe41da493f8bfe2042019c033127d3c363018994980717fc60143858c060e12682c53b1a0932b62ff8cac8bc317ac2f04a279e1a42fa3c3c5f7144d1d4e29b811689cb0d0c27284f68e731d4c39c81630f0d442e1f48acca21300446ba51079546258c1b78a9aa20b41dc86ac39100c6043c86a42f78bce0bdc81b4d4b978a0f0c6a590411fc50136026801ca207138c1db510196262c1422750ff8bce02cc10250fd87c23152390c49f1f9e1c8430c48218ad2208287dc41309262652606cbc5181a1c3a2d0c3d30b4128560ab81550c31276625c8614933b043423f491b93b2267448d8a14a0d741ac60986168f4b180c2ff87a4a1f30c8c8354fc383f63f0c0e450f7801e1432776c15902aa113242cc161146d0bde24f82f68f2b1e5442c42f785ee186208bc4eb1f81042608b8109093e1252590c297164114c60dd8eec86bf16141af85309aa301846a850f582ae12f2879cd071fe204e2878c27d005a07f2868c32721a143be27583dca12317943614ed5818e1132683c3251da9154610090911a0e154281fce1b1c52120c81f50e78bca1b0c066806102aa439a876cffd09b143ae1ef84d489171dd462083f9091643ac1ec8abb04622fe2875c3f904660ec2245c3f90915195e32b85bca1d33264799855c9b0b070c7998d84a1cf070c0394e9d81860c741684b319d3a2cc262dc34f18b6395261ccc390a110a6e055829aa1cb0f5c34f50e180be018c0bc4ff1864e3fc223ac30108e9437e1898dcc9c630e047184def8eea0fe46f7892ea1bb1dc403383fd0b85436e1e885baa1b334e45f18fff01f5435e7bf82d0a1ab34e41eb9076a1a7083c2af50cb81ee002c07d50c9883617a25afc10516bd431e005842ea18b030c16850c3864a019a860c31b063a019a85dc0b30855427e1a884308987130c0a9847e964b0a746a98b2500a9426e294844ca12b05ac07d505da0ba10aa840cb1f09b91cd659c8f2710361cd401585830b0e07e4789801701e541ce5ba853080db01b4114507186b202dc21e4c9b8c06138c64d506d894a2d52832caf715e93f360ce82028bbf0c647e68489020a177a6c1c2011b05405e24487009ab302b4628463b83fe18ea689c58f0b22019a1eac58f1a260f545f54b2184022c82169c29d02ae054c02a82d2996317ac658455399fa405c59d439d89c61a2434586c90cea1b9427d8d59073a154a161cff7058615026f4c57d09de37a482946b9820a104c35c505f8a82170a590c381082604145908470848b12ac3b0414599fa09140a2504d86820264216498589522612823c57d0b751ae635c8cbaa07b090c30a8b1b18ad40ee2c684ef1bd2244238bc7170c2d3ac636586df1d6140e6218834116152d565aa8614a05f02b461a5021872241d280bc1591aa20ca25ebc05d17ad403e1b0907295ef017457b50078c36052c69950038b1a18727fec05f00c605d27b9c4b700cd) (ReplayFast.packedGroup 6 0xdac05483cd07c22664195839716a601121b5c36f1be606ee00883b481af402c01185a3060a0bf40dd80d700160ab615985e70855035e17e899906560c0c18280b3186e0acc88d85e720ea033c06b90ff0d7106ee05982b321fe0e520b2c0b313d1038605980db877a10ba022c045019e0372022d0e70eb5008e0ce8022807f2a5c1ba895c80530dec1b6895e804745cc17e85a309de0cac1818305007e0acc2f3852700460e241c58115005200ac4cc804515de032c0b581731a26019c8c78e108197059426c4029871613bc19589990052032c6b2855d18f2147c06d8aef001e0dca06dc4ef1aca157428f832b1535032e4cc84ef0656036c00a800f03e6458c7c28af50196247c07040db933213bc2a3850f0656072c0228a630012036c1078257055900a64cc84ef06560d040228009005206ec6b2855d18f23bec77e41bb93320cac15681bb1df90ab6277855d041e14644cf89a08377094468981f5094e2944223402385fa0c0c2778527201a45cc2d185470a1e0cac18281cb06ae2664011916914c60ab40dd84c9215d008e2778d650aba163c63c851f06d64104202802301123522156c50f14c606ec107805d00ca10145ad838e8377295453980db219a020453f403f85fa0c0c01f801909de002c15681bb1aca2aa47fd42ad8016461c8a9403f815200fa06dc21f0df629ca01fd00d22e60d5c181830505fa266415684ef065645a477e803f0bd235942b0855d0b1e418a01fc4ef039617a40058011083a07cc08a91631f0a3e0c57a80cb043e036c01f500d833e40328b9c0b30789457e2778d0f041e15828aec83305b21d5a8a9caa92227002c0f95019909e08043f245a3833a168a3ecd17306d5168e3ec91130566179489385a322260acc14887d921fe40642cd82fd0656454a80cc2fd10aa0c0c805843922d6266437c80e70d922dce67c8b728b47444c15985e50fb20c0c17e901922be168c002855d1f0a45728afc30506061f6488982b3203243fc17e85e522bd4066004800f005240628afce7301fa2bdc1078af51ff735242ae404587160e2400e80451ff6457c1b78067231f3e14543518586a601ea8a9c9990ad5444e05990d5815239ca554c0110516023c1da4a9f953e2a6654c8371152d2a7e1b68377153d1f6617e832b0606444c15985e7230a215410a89991552402c21587d8872b43541ca47d98fb2454a8c2d1130566179c8c2842b1ccd463606980f2970f2fe429b807b170e001400791879f0a07ca8c2c2fd0606444c15985e50bce1004195918522ce00147c2842b1df6462c4cc9186a3172e1c8c4c02b03e5461617e830322260acc2f285e70a4e0dfc200832b060a402c4cc842b06ae10e453d916915322b0c0bf87931c1a21c2889c2fd0656444c42a8999230a2aa6200859b1262240c55486ff15862b4c4618db31071461617e899908020cac181900b01660d5c8a9916915862a62889d1131cce02b4819511388020bf41958303230a444c0599167230e006403d51878a7a0d5c1b55113a30a0ab417e832b201625d4889518585fa26628c0c75b0e961d5c6b0874ca14f460441e49d591022214649887e81af035c4ea421f94e6295410f89c49d07094474181f48b47168c12890a704b607ca8c1c2d9106d460640f87d71a5221ba669c8510fd222e445e8cd3106945fe440887f0ae622128bec34b229137ae6f5885aa2f7389c45c4c6189c2144c63084f8a29322048a48842954f0fb4453436b95460dac5535179833e01ea8b5c84f116e20cc3f2916b10f5168e02e805f0b4545de53d86a116161c6c53a425184a20a2a8bac02d01f945ce0f7836e8ab3156410a5171805a05cc07d470d8bfa1c32512c45310f5258e047828a86e7258c5538373154500fe4ae89c5144a00fa549c84b152535266a481fca2df214415d8834956f14f4498859b156d15ae29e856aa2270d5c200911322d345b48b7887aa227322c54c48d19332234253ac84f116a22dc78588ae90bb17ac37c8ea116161b241a5885c948f07f488981f891a3213c41988b1052e45a241fd16d0fab319463f88b88efb17f430188d10efa20fc01e87d48fb30d5c2008ac3153229d4523916d0fb245be1a3834b10d145b61a4834b10bd45ae66988b09eef21147bb87dca2d3213c4f587e481cf039c3ed504f8eba1d6482787569407018402d90a6926b13846ec492b917a2294246888c86d70dac54d40e7910227ac42140e1933e1cea06ec0e101d624aa06dc0dd01ce036c49540dd9406037449a4dd98bd637628b3c363179231ac03290d2a2cb14e47c6cf9109de15ec7c64f3d9e7a156a8b1c06100b60a2a8b0c2d90ef12f76030805b041e3e442ae81c917ba07ca853c28b214d457e0308063041e0a2c2ae81fd03e6147c2d1515d9aca07ca8adccbf18ca22e235cc75b0e761d3c3a887470eae1d2c35c874090d713f4632834d10d53b062c98ec099af335c44a5147a28e21ea8acc6010c062122002c20f00091a163c088771086217c3428874a2af220c41c8793113a335c42b514f9dbe1c02719ceef1c6615327e5c5e702b23f2a4dfc5f1137d39b6736847aa1cf453c3ae44ad8eb221fc22f88a4871b0e342564b0d87d63152549d0e7116d0ae654982b9161a45562428892a2a71fb445f88571072220c66988c2875f315442b8839211a230a03fc07f075d))) (q (q (ReplayFast.packedGroup 6 0x1c4629e81fc8df70c945bc46b9888232e233ecff1094a32e232fccd9177e34ba32ecedd032d196e0598c348cb3344c2ae462989363e6c5f18cf28b4706ac27085148b3b15bc74a457589de42ba2b5c3e1180d155635b8ff1093e2df41928bf31d59132666c8022889b163427786150c2e109438784ab0a660ca458382550ac510966b2908686bb31ec1ae8aca882f106c85d43cf960e38421d7c57d169e40f21d5c57d20790e5624f85551ae218621b6c48318310cf619e841686d70b643a0435d83fe03fc31b432d82ba058c3c54221916221a445788b71166225a10fcf37156107b63c88e49114d064e2fe8601114103960598c3681bb113477e40cb926e28ec1bc8574818b398c44040458eae21ec22a888a808722043ed88431a5220a2014c03d1aa9009e2158c371da1008e0118107008a00ac0118045018a039401482fd060603744cc832b004e010c8838357033a00641ae8dee8087320c52f85ba804f008c02280c501ca0bf44cc832b004e0fe402180cb0b821a7c6cb85a504b6067471a40cb8046011406280e505fa0cac4cc8027072a00641fc827b05061a7c065814909a9010e18182fd22ce0dbc00c8372804f039417e83050606008c02280dd133210e406a832b0542072c1ab836d0efa08848b488d1138a257401386290c66196c0c98a7f22f621743b48042832707b40f4824b14aa298c10f819284430bf4195830301ba2664072835706d500a617e832b0046011406290a5044203744cc80e500560d5c014910712da3f0c19683ff0edd088660d83f909ba1a8c0a7c1730946039e103912280530d5c014832d1ac503960a7800d05fa0cac01180dd018a2664073814f001614e415980e5188224bc58381e6838f071c3c1414f833a0bf4011804501ba03144cc80a90a72424c0fc80e507f21dd449780cb02d6053a072c32b01c9039e18182fd22ca14e460d80e5a2d20d5c54d40c581ba008c18182fd04420a2c21c899901ca21548b586f90d9203144ea8cd306963122062c2fd01ca215406e802304420a2c21c86a10d2a2664022819d0a720a2c21c830305fa0acc14885e501ce114c7bb8fc5005607f41308771018a38ac07940e585fa0c0c011822101ca01148b28373833a0d7615985e50a4e0e240158bdd0ee207cc5648f9f03910396022802b05fa0c14181802304420a2c06e899906ae011419580e501fa03e401490e115ee2cc41ae91671e9d03961ab832b0a720392110c0a9008903964cc9169153503761e3804581ca003c01180dd04420ebc1fc82fd060601141d580e5060a30bc28c8ffd002a0ec40ce81c9056607cc2f385e50ee22f741b943af9ce60eae072835104410a2e0cf8fd70bca0aca110c0e5008a0884007801b148d088607280dd004614ec1e2835681cb008c888828b01ba011401182fd06560c0c1828e73133203941fc905518d62a7a072c9991ce60eac004832b04422a6c4fa89c92026268421280e5007a1d22110c009065607bc0f89169138a295453f822120250eae4cc832b079e00a21cac3f920aa31ac1b7436d810235142e08bc906dd0a2e21880dd8032037210bc6fd12a245ea06ec00b05fa008c10b80450656266417e82b10f9a0c0c182836b042a0e5406e836f17923f242e0808106d903761fc83ff01ba014c1454395974e2f0c26b436ba2ce00a210bc0b31ce5038e5e79032808b008c17e8303060a45cc7398045003206748b2900b05660d5c2f38373125d011617e83050606008c8b291731ce6266429c832b097e0e540228009217e00344cc832b22d227cc21c82b30522085c073828b013a4582022c539097e0c0c17e916506d6061407183f9008a0eb2071d16901c646021b5c539097e0c0c17e9165060a0acc0fe8217075602041fc836b07590eae85f91690516038e4ae80e313e50e5629c84bf06060bf48b282b10016085400890bf22d20a2c075895c86db0374145c7410eae1d2c1a4821e832f2dc40ba84dc83033e14145416589be376206bcaf503e500fe1968366805300a401f4023833a008a03bcf391b29008e01182fd06560c0c15081cb01ae05942cd89311332240c52b856b09e6006415989f70bca08542848a791e7e06040cb86590cba196c32f867d0c5201dc00481eb03e2272c5348a61150a2da4695864316cd01de2cd8931120621544b280e30e22167403b83ae82cb0c0c17e816509da2e1a0b2c0230a7a0e5481640d780460bf4195830302ca035c2cd89311332240c54e821514f2452479f834706da2a947e4886d10e2190c40f40d780460c0c17e91790a7a459c06b439586060bf42f2800500ba3e14741892503e9035e195899915360db45514023833a008a022c7d91be6004c1da40238b460bf401183052016035c21c804506820e5400c82b30bce41d44aa8e2715250e5686780190566003c2f38373019605ac1ca80d301f10e565ad8e8086e73bf48678b5b1b7e4402022d00b01ae10e417e802313320c0c1828045072a0acc2f3829120ea0dca1cac04501ae0bf4011899906560c0c17e80a92016085400883b322d2087c8094045808a00ac02282fd060a168c011900b01ae00241ca83cd072e2e5477e439593320cac1da91691be62a62022c5a305fa008c4cc832b060a01141b583ab00390dce4aa8a931c2a039a1b5c36f16262d6c58340458b460bf401189990656) (ReplayFast.packedGroup 6 0x166c49884df03d22a944788a73196e0f845268a9894e7212c461879302ba2902526c84b0d421c6c498859b149a29046078f3091e317b48a488f094831a8452086d90be21452526c8731e7e230c1f48a7c948321443c78385113128a62b28bac9407000c01184b713f33f3477e465d8cba13524eec8730ed222f210bc5eb042d272e318888e8443212c5d881f70441243e29e890f22ed20fe21c86a10dfa1c6c3688a75107e319485c477d8b66259a39cca411e791c4e00181068c5717ac38944b7800602cc08343af89261c320fbcd8d116d00160dc8004820f27a401140038606000c5df81f7020e18ac8368002820f000c20c84b7075e041c0fb829917a907de00184b7075e041c4fc81f6896f1df44ee8a290efa277425b862b9f9a39ca25bc4b713ba1df486a44b780062efc0cf82b30bca14240018739096e07c46b785e713ba10043be8af5088e120c5468f3b04da167e5618f06896f072450181f3092a12dc2cf862b0c2d1df639c8003177e2bd44ee89cb053233ec26f8a4d03ee17ac3be86a119e21bc4438886710da445c4374a4d833e196a4e5c003177e1ce457a89cb162607da4e5c41901660d5421747398e7227744fa8a29016627a239cc0030e72272c4ee8a2986ae100429e916919162ad24e5c4ed13951ce64ee800314622efc514853d0e7245748ac86ff0cf622c43b4886708c61d2a514c35522f1277600184a5145216a460689dd167e3b548764a29800628a47f88ec1178a1c3c12e84a5147f27940334a299a96000a4fccaf5162527ce2be8a7304852736422884d08a2210a4c4c88b10f6114445148b190a21e3c44c846f106920fe38586fd0d5a1b4427d85db09c2109c43f40dfa2b2213c3c68833112e1afc4c4400381be02a400146bf909e0c3441946858d7e25b2264c8b1116a22bc0898e6283ef21a4458884f0f1a225c08981050702286a001c0df1f9a000a0c0cff1216e1dc403383ff15650486458884f106633043f24113a03222c207bc1131065000e00180f7220a132473340f78606000c07b828b13e605045b480df06ae04840c2883f0d9619ec36f90a716f2114c44787dd1a5221120a0c8691162213c3c68833112e1f94590888a82430c0c0e4802b003a02040f940f780060c0c4f980f7108e10e44738b69149a1bfc33d86df214e2de4089834d1b4621442378898822722c44278d290fc903de4f983030006037c0cf8c450bca142c1a08e67108e239c1228b5501a6120c07b815b12de044c2b3814110a21fa4100916e8227044c2f684531d361f72089c87f09d21a12001c0031f9a037a001c00313e6399a001c4c901be27cc09080030606044a090c3031cee0ee2089d16906ae14f40fb89f9139a071c090811f147e28a40b5811280070c0c06f819f09da2fec5fc918b030207c400149f3878e037e5ad8d2f01be27cc8824b5b81be27cc5ad40df81be40ca5e1c2cd208a186206fc0df1df92ec62f58b6681bf0c0c05980df13d3067461a40df81be27cc4238b1322b9260e4f481c90a7a3f1a06fcefd06063ef40cf865b13e62ec40678011033e211c00589830952037c07484dd20862a9206fc4a90022211c28c8c8701be2a925d8c19f055927ce77e841713e526a64d486fe93e727cc2f28303174f2a5c5c8c5270aba164c1c749f393e6336481949f387722e444f991590872011437c86c91a1645b46244b9181660ee2109c2130ead2e1e4ec877096f3206441987cf105a32ec41b4b69a2b220a443b887510fe21ec42180431da6178614b868f0bc12d9e58487d48d7f297c4b941c983921afc899436b86d61f3a5adcaad1ffa3ffc4944a4d8ed61e443c78a4d0f19037e2548519190e002c06f40b98172222a5a3c78d1066225c348884e91cf22fc438883911221fb43c9889d1642215a39cc1770bd61ce447341f780260204004805303ee01740e4421390f6117c451412b89560ca206fcffd0022026409580df12522a4a06fc5190426037a589c5eb0c0a1bf434786d1214e33c436d84e311712bd630185ff10a52b263f58e270fc92a963ae87410e961cec13683e9007a233462a4a9f95c22d1c30b4a9d8296186254dc201057516a66068bc5094a018c588414184da16a43eb87eb0fba05043ef4a99996e3a6c0bf4a97841e2c6c03080650b2a2f4430e4a938fa61d043e7876b0d221f7a546cbfd22ad2a161c7855e94ff044c0a881530c3129e625a8f6094e72ec430a4a699f3639ca531c019186929860cf8a57a21e3bf252ac4830e1928ee57a808f1fc639ca4fbc5e3085127d60cf8c3513e700648bc49d58a4e0bdc1c7902700c612524e5cbbf0a4e3b041c749839306018c65c49c99a0e428c0788bbf072e271619a869e843f0a0c10f47499ce612943a449a189e23e1a4cfc4a51e59259616480fa92bf081c2ae490385fa30d43b788a11206007c00c81ba920706e42ae855f12060ff45ae91670192347200fc00b003d25766448faf151a3c0a4aac55f15da240a3b7c299059e2e443b749518bc621747dc8be3126f411423d49258b6a1572481c5c103d216ea468c3f91ccd007e2d9801f03f922ce76e84c516024312450cd651f06444a42ecdbd1f5e11ea42ac57d07f20fd412190830c291f6625e8b9e8f9b409c1c7861b00c634ca3bec84716111dbe14c82cb186a0bf45c191128e9332e426b80c92155)) (q (ReplayFast.packedGroup 6 0x7c05c8022803f000c00f8299037a231a00fc30500860f1c16c830322b207a48ae85eb0dfe1acc302868f06d60884100801f1a520ab44178b8510550f1e0018303207508265be8caf0b1a44f2021c0431f9a08221b9c3410d010826021800301730a640de8f6e80870c14001802306062dfc05c8cd9087240ec57a86050d1e1be4364812100863c5467c80e1906e1e44237889a81730f1c05c40d190a620dc3ad87910d22226a05cc003004603445bf830320762a7c05c83730682038205cc1130eae02e44708120825716348448abf0c2e082409543739c4e07a20f1c60903c50b665bf8002842f185c292852c83d3460c3ad41e5884a2b6a0f1c49f175224a20cfc5f703d1032e0658337020f25644f7896881ef058415d400385fa000a06dc5671805000e1828002808b0c4c6c1401f905a0b643a8400581ee32d42644003800a007c02280db0e2606740118299000630d44d0858a81b700140118045003e0c0c001819d1205011606d801f008a000c73380192251036e0598044819f078c0f28c40803f00140118303053229ec00f859b1262287408388f1019e06140cf80da819f033c0028023042e007c0018373096e162e00c910886e7001410b80cf0046041c3b781b90516007c14c80030cbe107442e82cd17c629a2145cfcd0045085e002802313f2041e05980cf803e00140118c35030a067c067843914f6036e37c86ff0d922b4c8ad8a74819f007c0028023186a067c0c289310b36036c1a0890e803f067400280230606000c083801f0372162c00c800b15521c42022c107000b0c0c0018045000a0a6437d80cf01e2428c4e481978afa0cd489140cf819e001414c86fb00060114054801900222f0c1da83b3064e0ff45ae40cf93d2001602280cf177e001410b81970e260dca10bc57d048627cc30a852504f60ac48894005808a0a2c0cb8005042e0dce21c812101d20d2c458421786e6000a109cc9b044100160018045019e00141458197042645644fa80e90696085a4fac045029639dc7f983c585660ef626f81851bb1065e0598c37019d03a621c8af5108620a48a489a8819f033c0748e66819f000c06780ad077903a6001804507f203a424f84d481d30fe426a84ab09521dc42e0857d1d4e1a7a067c1971a5e0114389915d0006033c7738c5915ea0d0410b40cf878a033c0cb80450e2645742f5817722b20884302868f001603a439d874508de1d42458d1590bd61bf430286d10d1e31244584197808a336400183f91c82065c2be8283156126d65a387568e273efc001404586060112156d1591dea26a408287788443206416c8746808b01147e68045015201141568a31044210e43898185177e260e8ac86fd0c0a1b4434789f4855b01147e682ac92ab22343eac45310fd0ab615682b1055a0614001898312aa1f544da8a2b10b310e437e86d1148218143478a4710b2319445d485998ca1e3c41a87e9114a0c341368858948f20cc1ae812094832144632884e936b31444c147d5855a06144c18955008a000c6ac839508722bd437e86050da21b9434784c900860d2c3ea42ad808a000c156898312aa33644da8a2b8c0627324dac4390dfa181431186970d1e26d44e68a2b1482224422888aa948329040b084510fba20ac1868fd2948322943f1882f14220d744534a2b90520d7402149b58f021e0c228878a8bc3456445d889110ae220c45a88390cd2103c2f049839306255421c91590c0a1a3c4589159038e26d449d834b108620a423788768cd31e4c42b8bfd107219a444e49f5916227d4632878c8d7f1afc8a34a03838e10e48ac86fd0c0a1b4434789f5916231944dac84f106611bc44b47138a7a072452381f5005a1c4a4c1c3c700890ab605682ac92bb3ab4602847c92ab01140548220914338bc213484b91221d2622988828e731f6c22987dc8443000c1a98c52808b1ce4022822105321d2241fc41114d91ce639c804504420a642918bbf107e33ec8ac818509be37643ab846311451ce602282210006067c2c58c35177e197e1a99108808b067402241bb86b628aa022c22105321bec0018c350e7220fc32f841f0bd2137c6978ff115aa01148ac8439161213dc1a081ba907f196c110473994ae000a110c2210e72323c739473984423bf2389c25117a6185a110c22100060ac41dec3bd0409088611080b313050886001819f221e08842c585a91ce5162e1a99178897f1794893422194c2000a10fc5671d35052e54f8edb13e500163878bc5094a162c194814b1011000e18282fd000a000c0118a03043e088425bc2991341088601182991f0e10740cf876f037240ac42e8be30599087e00180230606001450184b7083a3f3473991671f363c1408741e986b6318206ec87506b621fa00fc02305621dba002c00300463f3400181e9096e0d5c8b48005156e008c5018221030a1dbc0dc8e73043e007c57883f700ce129c06480dc803f087c0cb40058e260ac400180230606212c50184b703d21c4c04c800505321dbc4508955003e228439c84df0bc615fc2b281b9035610e4008809912ba0b34064800b040e1dc4048815b109629044ee88b6800b008c181843922d220fc35086fd030a1c6c368876f14ea26d400241e98006008c7e68003004612dc0cf876f03560c0c14c82b3002202644fa8a1d10960064888850b097e) (ReplayFast.packedGroup 6 0x40d42b281e51d363e2a0f2c2870f421e9c3b18b810f6a041450082bf143d0016181800481731e8405c876283c70f1c3de40b988de1ed2002c0b9000a000c0f18e67167633f40a58f911fba0c2c241849f0d7e0f0c0f28739031a099c6918f1683cb253441b41e38172399c00180050c12079410b849f0e42078c30c849502a20d8481b847d07520b642a28ad085b3178c0d3850a842f079454f828714fe12fc10b8bf11f1609a416b88371032105c41642178fda215c3c988bf113a0804082826714410796277858d084a079417b8a6b0a6502e600280b919fa2cec0ac832900ca14942c1801f015a3dc421540f589c606346ec40b9800602e46ac8f1e817303d416c8af5042e149c05c85eb0dfe19ec3348af51f1617ac37e86d104d2063462a8cbf154d149e0018217050e2bd488c88e704e20916200859e842f000c2c540f5800a182400185271e3e02b412280d3085610c424a85e301ea05cc10b859900cd149e002860909d6149c30a86170a4a362a293c0050c12166400f80ad048a10c406980f502e6019a25fc2870f361ef43d3876317021ed420bc201020a28821e7c20119590b6600282d902963e4216cc0050b1a079416c80030a890bde55f858d09de085e2a2821685b30f3c61341e989d2187a002c3030009050616b87aa82430d346d140d18b2e1eda03ec07d105617dc41a407d8bf217ec446400580fa001400180d1028243fc090414181a201f400285e5000639dc293838b21fe2a5c2ae84390aca45642f08e9b05b1034600281e901a2050425982f682430aec21c812085ef179c810414183d22bd403e800302821c4c5f885eb05b2099c16b818d122a207a068c0d103d22bd403e8b13017107a6068807d000600140e28e77050e14fc17b841703d2292c34842f7897e0012068c07d000a000c17b865f02821c4c16c83c704ce063469180d08cbf001417b84bf8bca2e9a03ec00500fa0ef615584be8443312c49c407d800a0aac1de80050bce000c03e876f0f4a088432f90748f4b000c3b781c500060a1c15d854314951dbe2f283550a1501f60018e7700f90ef61de82ab00090ef600282f70bca000c3b787130a160d541de476f8bca2752294c7dd007a218225cc88f114e114444040f790f2210c414914901ed08861108712800b0014054801e896f1ebc3d58b810f3629bc3b140d190a21dec496883c808709a42b385ad0de21bcc37086cf07963aac40c40058006007c15980050f4a034421c84b700860aec090c12105ae1f3c41a88191a9e20da021c0030afa010c2bb84b5001a034c0798af717662c7c2e044b78872061400181e913062164301836b8f4e0b5c40c41e9887207140c28013139a180c37e86d10d2207a4441886b116903460018185097203442a0836b0836313483a83a90b862e345c4800d163e46321b5c5410a52302c2c58ea1078d034600181c5030a03441d58f5f17e20b641b584b68973000c628853f050e07140c287110fb21ee2110cc73033a0b5c228882e83d309c45f8828703d231cc16b805988a220a2002c2b3003e1e94002805907f21c8425c8e4080b3007c15987a5000a000c02c849f1d92197c4ae4059803e0acc3d28005000612e416c876f096d001600181c5030a0a1c29f800504420e5438880588443061488f8a02800b33640c28221000a1f662f58982844306141108a028f4b069c159476fa23e0ef2389c4b70f351c46006894e80b301643df46918f6e1ecc22887ae8d03052c5dd466f97661c6232fcf990721165e16b882e85771e9415d879a83d31f8c41788a503d2219a2c5cfa90f6d154e2a085298afa3fdc2dd8f751712023c7bc87d88993018410744b9800615045d7436b84ce0dac1e38f9d040219bc359867b214e2b2c77a882f199220aa25bc7b50f7a1d8c3d987a10f4e2c843d543c785ae20da1e1c7b50f5e1d8c3d08d030f4d0ef60ce82d70773114c415436b90a22064424883d10a606b41c0803d14ba02044dd42d99f161e6a15dc7bd0f5e1e843d382ad840217b44d442218856178c5e08a970ac1084e2008ac3042501663de87bb0f361e9c5c08058842709c454840e181c2214a0f4c1ad007a26da0cec82905ae1eba068c01b1899010e1d588550047004c6c4401f9e3e000e17e80230086007c0018299037a06c4181819d01661dbc0de9113059e032437d859715f628ec033404393d2008e1828023003e2efc18280d1015245640688023003e000c18182d90442010c0f484390df21b2410980b916e603a2109c3030046000c277858d084a14cc8428f83033a00ac54341e9986e007a068c023003e03441828bbe81a30c0c0688e73016607a2068c1e90132008c00f80030e1e148c226856505b20c1454989b50872084c06841e983d239cc110c3030046007c0018eeb0e1e2f141e1916307723f2c28e8529033a07d20f4c2d90606008c00f80030a46010c1108305017207a4713834108590a2e15983bd0bd1088600f83030046000c277858d12ea43fc5c88b1b0c2d044e5e28f9b02a20f0a021c53919fa2cec25c823f0651007e00f804281731e3445a87e50226228c427883302c209b415d401f882e007c145801f1f9a02e4021c0431ccd02e61828043078e0b6418180030aa6456405c829121fe239c0a08ac30bd63154198826d1eee115c3f140b9803e02b41dc401f8006))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12e423c832507b2304225ccb7d0d6e3f3c1928be6896f127c60a44ad99a23a7c2b28fee892b0a7418f86170e2e095c521446f86aa316222fcbbf095e285a22cc35500f511164fb850a858b0b14227443f95ee035a21dc20d12bd061e5248187128902be2f180ae887314dc61f44198832031c260442fa1ee07f2212c0c7082f003c07c43f18df61c5a1f2c0c709950f760ab8d3886fb3a1c166437b86f60df44eb43c782d605cc10343c38b723e14840436b871624843b383d30d3d0ca61bf8565184d014e0298f371cb50ade2d98aef184d084e31d82e483cb217c01e87da836b0b5c41d4139960e0742089c319020a331a02bcca31701001618282fd000a084c02b80ef818e06d4101408d80063d9a02dc1df066e24ca02bc30300ae084c0028d0705324344194805b0966006c1b080a9001a019c07e808d12cd016e0018057042603bc67e80051a0e0a6486881e500b503be18180ef06d60adc09c8cd91696061408942b7800a084c02b836b000603bc68380df0562003458f80fc81df001402b8d070006070c00282130532015c09c8c3509660da41b58003059e03bc1e1413986d6015c00282130532000c09c82b7083e154c5ea42b784260adc05682d8856f0dac00280571a0e0a6410990d1000630d415b82cf01de04e402d8bcb06d20f0e1e1854112e50f0e531800482730014683829921a204e21dec77d12e50dae0d38329800a084c61a80ad1cce079600282130532434489f80578426015c00280c7036a0ca20a8c70f094a426a02bc3030652084c001836b00ae0034054801b01f225cc2228fe70c2d015e0018329000a084c0f2836b00ae2d2c14382090e221a42089c1511311015e181832905620ca4089800d03ca00141098299077a015c16c841e877b185c22280f88227044c1588328822707941de800306520dac56d8287030a003400d8013129e35d408943bd865207941b583dd0bc63b2a1b5c0030652069c2a24329800a080c10942b780060adc222836a856f0a6400186c283cb084c0548003000a30d415b853f001a006c0f24245834e30d2109c213048a0ca40598ecc848b0ca4059824486d73ccc30b4329865239ca1a2c93509590ca6002867d0427084c77e4311819a0b32109c0b305fa084a17bc01b00260eca109c2f71a5e0bdc1098cd9083d0bde0028c3505b3006c21842b7834e0912157c58d1ff10a165a08f6e8427001414282af00060914102800d0026006c73390bf04250abe00282af050b091400d8299001a231c142844517850a1614c85e9059e2eac28d897280b7016c14290bc855f0abc15b8e66855f0abc00282990bd2336412283030006006c278800d0756084a15fc5410b79016e02d8e5c857715f43e68bba856f0014217801b18690abe00282990bd232ac12285010a06003434242ad899a351426e4245986a001210bcda31171084e2a181e592e62bc44b641e387a60f4430d41cd8e7e1ecc22c87b6833b1d8c3d5803d0f35061e524894b039a255a002c2fd0009054675084b8826315f42ba41138f7a17fc25b40f7963e04c207ac0e10abd03a67588cbe81c316542c9806681a30804018c9eb1986300a00fc2d7106900161828005003e12bc30c849502a2317a00fc01f0062001477680e101a233f459d8fdd09060c2c51880f50606117407440f58f1621e44178cd7109903460708003000a007c51880311dda0c0c0ce80d1108e0aec1e38f8b17e203d41568e7881eb17b442888191092058413384e908220ada070c03113e6090c07082551f210386018800313e6090c2be824f04aa3fe406fc5411fed02e6433885f08be1d2a021c5ed0df900c60188003178d00c606f839901ee000c002804301c22bd416c836b042610e40f186a10c0a1a5437886550d1e02e41388bf105ae034439688331052058407a83391c4e3a8462a85ad061e0c441a2818707ca0fc40188033141d02e63d080b91d7a31ea06fc0f70006001402180e115ea0dac06f84390df2078c364811305ae207c41990ad1051044e302868f177e02e206fc003000a010c07b80df01c2000c08985eb1815044e57a800306d6044c13886a10de22b0c2d8411380061ee42f586ff0cf63c7c6ac80b881c313bc2c68217211d037e3878523022615942c68439108e037c35086050dfe1bc434786df01c23bbc75a914a81ef0794021800500060afc12282d9055e0c0c1388bf101ee0b5c73c42af89d630c449182af19f5091615f81e505b20c0c1388003050e2bd412242d9800a000c2528495214a3c7a15fc1e500060b6418182be85b30014001852306060aea0f2c04309d60014001858d042e3fe4613853303ca0b6412a89d906510b662779003087e0ef42f442178b1a094c84441e58b1a40a2021c303000a000c0f285a900861fb441c88570f7e2e9445f82671535010e001800503ca16a415f8f8b078e0b5c021883483cb000c0f28bc68427000c5188f1e83cb000c0f282bf000a084c3248f8b04d245640688f1f17e20b5c518819d02c2206441685ed0822265451b8e9b0906282a109c1e500060afc138821305ae20a440c882f103e17b43018b0c8427000c0f282bf050e085c29f8212857f0a1c3db87a10f4e1d8c5c0830d02c228dc471843b11e5085e0018355122507960018bc7000600142918113033a17b48ac8bc5094a2c440aa8a7f0e1e) (ReplayFast.packedGroup 6 0x13617f9104804f45646ea81ec803b02ac17888a9003a10944d08e27069213d200ec01d05e2163421282ff004e313402691590ed213d2013c341003a1634013800318a24564119458d8d8616345f58c51204e308200ec01d11520bc2119c5eb0e16194c6d1822f0f1e22944288ea51131024e22b8892803b0bc400e81f5084a009c0498c4d05fe01340c985eb0dfe1acc3b4886681270d0404941f584fe06f429c819903e9007617888a9003908be2f58b0b1b460a9c407401d803a1094001840109e614f40498341189a12ec0c982b9009a2b044ff84e1158637641538814812717ac62881931b46013200ec2f10bd631440c986fd0da2188c049822f037a0664015801d046607ca117c1bd068213f40c2802b03e60984713886f114e35a445f409398a206f419d82f109de15d42c78093033200ac00e838f03e608bc2b04093837a0cec17885750b1e15942778027000617ac62881930dfe2b4c37e86d1057212ec2008341071e024c08a86c709fa13dc15385cf13fa27843868ac30f2926864538457111d0bc6055909f05e125b600188de887f3e5445e42f1804e10fc178486790c2219c41e877f1fda218a21fc0ab087d1f9e71384f312da2b2221fc003087e1f9c1d28c5122b2021471b499590c20d6c43647e789e6100429e83a513da242a21fcafb087e10c227ac86108ae219a21fc1bd003600ac21f80fc885b389c5858da3102206443f342f181560bc21d2c8df09ea269a178c02700060bc41d28995084b109421649958326013427ac5eb0dfa1b4446f8c6509ea0d243eb404d809a22921d2cc4d0682006c00a88df0bfa1e5c40b87ef074a21ca494c34118b1237e2f589a91b461fa227ac19109ea33c43fd46c7902e201c40186310fe50bc661b80030612385c11d82f106e60ae40c984310bd61bf4368830b068213dc2e78701102e259c3f74373883639b2013c307004d013622b888c804f0c040538027009a10c45a5915906e51a4e4268feb100d13463f1823988ae1f720bfc5e70bc606f456c8693118e3ed2026c0a700560d4402641679182272c4294027965617ac4ca80270fc61f743eb8f970fbe180424284130e161bf457486c70c461fac0b383010755059e3f187d702fe1fb411c84d0804f26540b388df060245641d58003165617ac01388070ff6200c4028dcf1021237e59584f30802237c29e836500561baa46fc003125241e44d083411c4e25b20b3c995014e2cac00184f31696313420d83010682059c713896d134214f44d4860311da237c15387f2935317ac72f8da3101d268659586c292db2bd44b6416794f2341c83984b300ce059c3b8802d01e607cc16382c90bd2090c2784995965617ac4ca8f970fbe1f743f78dcd06260c043e94995814e000c2f5843118a20d044ca8193134126560538c510006064c7f289950de220544038f010ff5009e2f586fd0da2397c0c88c65004e269e1a4886c9343368c72f8027101d265672f8341125126262fe8968930741344ae496d9cbe20424b4c19112b9259e0c88b0b1cc22572144c08f00ce0fdc144495d8bd62b924acc31f1649255e1ff8fe0929b3fc467b810f206d252e2b28e9a829f053c60d494596c61a7a49cc5650ad215d440841398272414a499c539203524b626e8ef909ad009e0538539037a009a494c0a70861248e0638b391a8e409464a906092273f1c86381f887ab0f54807490f87f6012c13e8ab2915306644544063865e3ebc0318d209207308420c814d001a40c2454c02b115123c627985448893031c56c8449094a0cea2c8c5750b22163c4734171837a05c43048fdf11cf2b54033827700962aca470ce9d01860b4478980fa9197018403185a4916722cc40448c780ca09746c548b1837a3c9458c48a9809e02ac1a8801c871315f464e82430c2a056419a4171864e43120b4c31f1aa5052e2f1814a825b022c6bc40e782d205c409683b10712039a435cc9d0afa428c5c3456b8ad231748a6856b0e350f4e032838921a60e241e983ac82933e840a4414b82963fca151c2a3199d053e1fc8c2f0d462dc40a74859820a32920e9c1d318c51446551851114cd1df62f5819115b90d761ae89210d1e15943be485587f2374c3ba42f98afa0a3449085e305f2090a423c40d08551f661a88b148f9b15945f547a5871624ba314c2991f0e13bc17e86288efb1c8c6d9476f80d20c223b3c57d0e1d140e249850285470a8c6ec47398a72090482e47218bb63c3212ccff101c2185430b84a9218506de62181b704b206c238bc34d084d1c4e87c81108d8716340de85748d0b3fc42be86848d7f15948444691862618ea342cd071b5e1852095cc850255094e7c88253026119f60ff8a808cd316345be465f8bfa1be230fc4e10d921b3c6d58c648c3713840c886031bb10e960c883a48bf7137c25645e18aca15d2093c4e1024d16a62c6870e8b3f159c65b41b7800a06da219c433161d16662ff8e308b2f180c68c45938c023b822c5c5eb1665154e2f989a6827f17ac75c406b827e01aa1cec1910739149e301893a85f30be403cc0791abd04ee09d88a88383002c0e045258dc2153a281c41316a113062c68616887302046a285c2858b0a744658caa84a33e1c20e82c4810f37e429b8439037a21940fc808704a112fe31184ac89730c940dc8f2687b3106c5be86b7093e)) (q (ReplayFast.packedGroup 6 0x1b4433f86ab12de31fc153817081973a442f588010fb6220437e81911d7d028e0038e17061606f415d8449003a000c0518133019505c62138e03081e384a099c34b012b089c2fe80948197000c40a87c70bc2205a051c885110620043ed88750be60644267908b0829001e15d801d09e6028c099800704fe05c47f88d07216e060485e88e7133e020c5f6802d15620d5c64180ca82e3007415d80a30266001c0b88003069629ec13b417194f617ac279888510fe210c18985f10ed2217c5148854800f04cc05182bb003a000c15a817120da001c1a5801d0576000c2f587f702fa243c12c8af5042d05f6279853d06ae241413b400790fe220c40087310e66210c43a860306b624ec1a1800682e3028c099817100d205f213bc5eb1b46089c407417d8696114c4488845112622342c68f0a82e30074442887f1106210c2f8856f024e3c2c43a871d0d9e168c4914133814607d40de82bb0892028c00e85eb09e604cc7f881710c123f7c8b4827700ce00b40f9818509fa1b3436486f1073a17ac37c84530c0605f21cec88310be266c66888770aca2df2099c01d0576028c099844900063e9400e82bb014604cc1a58a7b044f17ac58586f9054e1b243558e1c826729ec0de84490bd613cc4428883108621d47a385f3026645a42b58415175904ce43a85f30266220424c8c5c826721d42f9800310020a5439882190a8e15d42b287270c1a0fa41f783e30e361c7c42f86cd0d0e188c2c884f7150216b409984e704ca19b2051c2bb003a000c051839d1fe2341c85b81810ee2019c01c808317da00b464e8fe30a2e1cd4113834b15ea237a113c7db2292089c440439d81460aec00e800314f60e7430d86611001186e00e82bb01460e7430d8a7b09e61b5c0a7916912d91b5e53d80030696114c4d487dc8c3729ec43f87db03d713840f5439d800611241ce87348b0b14e40de8775188216143b880c302d60b440ac8808873b459429c839d0696459400187e6873b22143ed884322922204189829509c60edc5b08565073a1dd442f40a38576007400180a30dae41b430d88010f8e1ce41a589a88c37007415d906d0006186c33087398c063c5230dc87f0fb6186c42146d78576007400184490dae1cd67d288008daf0aec22480a3003a1b5c78a86030696114c72f87dc8daf220c3ed884303223abc81d888081470aec00180a3102a1f1c40b87f306261784407856f0be2133a2f0c003089206f440185f31272133a051ca7b003a000c2f080a30cc30d2c46f40a3910a21fc44187db10860c4c05145e18576007422481bd0cc21b5c39a88450fba09b40c88eaf1a7617844474735803a0aec22481bd08a6198236bc1bd0cc2199e22988908cc3221444188750fb6210c7a385f303223abc44085e1099f332c74a44158bc222020cfc191033d0aee26780030dae105433090a301e21dc40348af91a0e083c15d834b0fcd0aee1c48b4f0575198636b8069099e1b5c31284150696000c22e87e3115a17f44d44625818e06f429c8734882b1b5c267801d0006200420a8d0715f2428c07888430ee2019c301802d0a2e21fc3b4885f032e01a44408d270fb5145e29c89de882b007426788790dae221403486610006200406387db082a064443f851718ca17c431246618616199c7a345178906122467a8876882b06f429c82a310362b5c7f4852d1102210c7a391490522159488144098bfa205a151c1bd126507ae0c88dd8800f17dc27086031ab60a8c6ec86dd0c4610540c48517145a001c3308d42824f049c36e86cf0e3e1bcc0f543d399d60f4c2048b14899f1ce4267801d0ec10a8e27082a28ec3000c3638e6700d21d8237ac5f10ade1bf437a8bac90cf0cdc1c247958bfa15bc65b47618696200443c87db10fe0fb40c88a1915991ce60de84cf003a1b5c79780690d8e0d2c2f588790fb644ec42146d7803a399a363c34b110507ae2b781ea8b1b2db462444cf803a000c2c686c7099e11744528e671276149c2fe884d15f222b2267c80110f221fc1f684cf0fb60bfc29388428d8f163400e8003037a1b1c22e88071cce3cbc42686031cbe01a479d46c78006200443c83ed099e1f6c0348e6510f108f611e830b062630b414e8856847b22ec2f8823d164e22742418cf48b1b22ac00e823388ba220a117c0bd0dae1e1a0f5d1351af506e61119149069a21bc7ce883c82ff201c623880081af2414585401d8d6a007406b90f314ca05fc17f827f1c86109411781b9037a08cc3b08375090607ac2de856514f617ac4ee89d30e1910961fb90eb0b8108be13f842482ff007406b817f037a000c87980ab045d0dd606190948467131451f422f98a208ca0bfca6521e605fc117841b1a8e030c076892c845f05fc005873921e610a4001801b03e638d414188e100ce3744119417f800643cc62884310326006c01581f90a720e9206bc17f003a035c279819981563fc45aa84a904ee10ac2f386fb084a066403381bd0a7a43c20bfc01d01ae05fc2798a650a7a02ac0018c510862064c1a08365045e27ec0158375124d10960cc918882ff02ac224842b05fe05fa06bc01d0156035a178c00320f20c22119c193074907b61a087e681af10ac2f380d71fe22d5437d84a900ce05cc8ba40d798a2064c21883410006237c21585e3086230dc0de88b10036231c01580d701f9) (ReplayFast.packedGroup 6 0x2e1415382411e950c4622e87ae85bb0b74003879d0f8e063440a826909e606a42f58ea113b6204437885ad0aca0a1c4748de30df90b76279800703523bcc15d41e192ba3c7416d80a10ec50306378866b04d239ec2d88229073e0de431a80c103c10aee1438057050b151452942478f263c3444e424193062c2a10bc37f14d908163fd8921100907b60038d0c83bf0a643608c2883bb0d3411341d38be215bc30f86f30b5a07640e941d78be217cc3d840cd853203320ddc1ff09be3db2066c285059a0b2c2bc80cc82fb293c0ef894282e305c40eb8941127905c60ec81cf03ba251a0afd149110a220c24b888081c72c2c6ec84e11a7902563f1874102be1daa03fc067040e365c869404b9efe0f741b940498bfa1bd2003c003000e01240238095009601fc7958ca702e2180c0714171808e16a40c0834b0a4d039e69f871680ff000c0038049008e001c001807f1b71038e00180071c3204ca03fc003000e17f41a5822708c21d0a02fc5f3075d012e0038efd0093299404a800700920a740258ff1063e0c42025c0490006001c0fa80950bd636e42f9804b0302017c03f81330ae6039c0018db90ae617cc0018a170906182c051c71d0d9e1db203fc2ff060201fc1fc87d90cb901fe0018db90bfa0e9202fc049000e000c02581f502fa000c0038aaf042e0602025c007037a385c40d831d0199012604a80070006329c03f80a31fe2017c68390b70ee2019c1ff8c9d05ba038c67f804b00920c22071ca0708da060202fc00700fe000c0fa8181194e180c2f58aaf00be04cc802878680bf000c00381f5012a01fc05180e31c463fc40c08ca70c06096402e805f060e05c456a8b3511bd017e02f800309e631c453f81050a7a0d9c0dd4171860e0e92071c003000e2abc0c0841b093e0aec4ad8c19140e0dfc1f48ce88147000c0fa81810bee17ac6dc80e3026615cc05180e7875e388a051c00302660c6c6dc85730bee329c1e780a281c7000c6dc81f5030217dc65380e31c46124c0b8846d140e0fe432e83f901ce30ba0b8cdb90bd62abc2b7870c81c7000c0c08ca70c06038c3b487a5140d038e6dc81810bd62abc0f6879507d2281a03fc003000e329c0fa8095037a038c361813309c605c400180071c46104c09980951fbe18247f88067194e081456a824118e2041430185eb0dfe3c3471386b309060d0423884d906fe01fa120cff11fbe2b54304824700cd08160018e23082604cc65385eb140e08145af8c70840b388c1c08ca7060e35cc065417188362df424f86b708f6159460c830b01fe3dfc1bf82cf0a9a0a4465486e681c7001c0de800303ea17ac6dc80e302660c6c29c81711c46124c2098ae9140e0904489801704090c6e6dc85f30bd62abc2b48a130e1a0dfc24184931832388a071c003000e07d46dc85f3037a329c30180950bd613bc0718e230df2124c2098dcd0d621c34185856505a241c429942dd9fe2106c25b894c85770f642aa427f95aa091e0248cfe8147032c18391050eda0fe4051417d8006001c09981811b7207d4557859b02fa000c0038aaf030215cc0fa809509e6106c13f8a07093a14f41b3824684ff15cc2709022842f001c0018db9042e05f6711849302f9085e00380031b7215bc27081ed2046281a0f6c41b1b723094241817d86b61ea20b8c539037a106c0b8885d049e14c20b8c2d11efe24da071c1bd09de41ec2f380e300c2128442e90d708f5038e27781bd019a0b44463832e812b001c7398007000605c404a829d01c60c7c0b48301048601544ac845f0e25038e001800702fa36e42fe80e3030102560b88003000e05f40c08095042e03c46838003194e180c85180670ed2281c0cb833500d21dbc0f68b36842f001c001817d030229ec071c5eb1b460d0407141f590060b743a7417182fa02540fa8170830306043ac41f58006001c55781010bd613cc29e83ed03ea36e418f8217155e04041f686010bfe242c71181330c92100210bc6a1196e315436283370c9507d61f6879508c61d620c0c2dd101d05f60be80071ce505f604a81bd02fa14e41af81811c2e0c6c18e8fb10ee2003428b4181812a05f40cf800700060a8c0fa8180833f06f429c835f01e233f42c18d070ee23dcc2df80890a2d060609981010bd636e423187470e863d4c3a0417d812a000c00381010bd62abc1f68171053a41e44ba8db91d2234d409941718006001c04a8aaf0202001c0b8846307da17ac3a38603196e31542b283371d122cb20b8c5eb14f61a84378800707da118c56680690e8104ce6da881081971d0416e87c6812b001c81940479dca1d3200ec3491c4d001e15d801d0006001c14e809515f241e40b486fb01963fc467b829d063e290c6fa84a900ce090c0c0821100aa011c08840cb863e185c2b282ff01960d2c33381271892114c3668d8f0fb9049e229888c819721fc40087db033e21d204ac00705fe0252051cc070db102560518007053a0aec00e8003019602540638c2d22e2430425183f709a9025604a888510fe20043ed85fd03d5032e0518007053a0aec00e80030bd6032c0638705185a45c40c9830b2182181446f83c90d2e1b1c1a5815b1fa61f6a065c0cb012b0d2c46f80950811032e442887f1106049c43a40a3800e0bfc15d8449003a000c27980a3054616148b480cb1f4a3a442f586fd0df2))) (q (q (ReplayFast.packedGroup 6 0x2e60028a7b0bd61be436486ff0dbe0a6404c8d650a3e146c2ae8f870032009c0af8011215a35d405c4115850e015c0bb84f30a7e051451a80958e6e063404a40c1800e0a1c02b84f302ee008400282990bd60ad417e82b314f606140a2850f05162c2c4ed8605083a19dc08a88f1146a27c45118737174a025408d80c0828b0a1c02b853f0289012e010830500420c0c025418f8b423bc20a3c59b028d05160bb8145146a0cb4827411f8eb60b7c3de404b8042063c15884f3000e015c143818f03a6012c010800505320bf408f800d03ba0b3c0aa832f00ca09742a28e6883bb06fc1648402823f008414c82fd000e015c143818f18520b2c5f18d65002623c44e189f114e22a0c51182e3023e1dea0b3c167114d012e0108299000a05dc7b7800d037e004c00b82fd00960b246de891f0eaa1cec0b089a48097008414c8177000a0b348228d2f00960ae451941d389e6001c0c78185050e015c2f5853f11fe1bf46ec862309c2229445d8e470fd1063e0108c35040602cc697414792622a520a2c177066628d205fc01101f901d629f8a52804301d401081ed017e0514836880308ea114c4004145804207b405f807520da001c7a5813188ea037e2298f1c817f01d40108ff103da001c27980bf01be04c485b8d070502019c55883ff0b06417a098c00703da01d401080bf0ee6037c27985eb0a8a04c4400834b0fee204417f87f30c0609dc2d483d48263148c66c8b551006201424184131e1a0d7a06fc4f30f3a06a43e3818d04ce43cc0a340bf800e377405f8007028a3c74050834b0262063c113860301bd05160038075004217ac2918cd916aa3d2c6d3848308260b6c78680df85fe1e9a05fc00703da01d401090f301bd00860a280bf102e17f42f5802103a620041a58e271022181465882770d1e177410d8f910cfa1fca0e9c145017e205c2f582ff0fe60c4c5328e43100637344024021800e07b405f88170f3a17f42f584f30a8a205477f81d3101e3c243fd86b5100226b41a586f919621bc422986ab09be176c2d68803084e159406380990a5614b401080f8828b001c05f879d102e17f403a81ed0f8e06340ee84750289077600380bf0f3a1f1c0c688170bfa07b42f5877304ce24543fd86b50289051e1438284828b320440040bf800e02fc0f6807508ea3c7452285fd028a07746fe414583da01d405f9125028902fe0038a45017e3c742fe8146817f02fc0038ddd148a17f42f582ff14ca390c7a58da721f62dba0a2c007148a17f46dd81451e3a051e1a58226828b17f40f680070bd61ad46fe83e906921c2c37e879919621a9c31185fb1b3102fe00382051bba29142fe80bf000e081452285fd12cd04c670484fc81bf3bcc27981a9057502fe1ab8f1c814b08043018add066227aa03ac075060e029400382dd00ea037c17f87f30c061e7455581ed0bd613cc3b980bf02c2366475086f903b228dc1858b3b0c2e203c0348565100617dc30f40df80ea0bfc06f40f78626122442c81050d79037e0038aab014a291406f806900e9037e3f983130bd6207440140a580ea0bfc183876f000e13cc0f682dd00ea029405f8d990bfe2aac6ee8f4b01be369c71389290685037e2f5848508260b6c78687a6817f341c1218327017e428c5a7828107120b0a05fc243064e15f417f80bf051a12cc1408c9d01be25dc3848965026102fe12183270afa18540a284bd07a2150482340a580ea0c1c03a82ff000e2aac52285fd0bd602946cc8ea10d42063c38d8241017d02960038075014a29142fe85eb0d4218140a3895c814b2aac6ee8a45031e0a9c3d38b59062603fc08287b5014a3c7422880bf8ede3d2a052c5eb1a72120c0348ddf1e9501d60038aab05ba07b403a879d0f8e099c0c680bf01ee0c043ce87c704ce063407b8d070bd613cc3f98d23102215f418e80a50c2a434c4008b4f09060dfc41f880481ef1dcc75089db02c2204434a8e99067102fe3ce87c7031a291405f830101ed06ee2fe85eb1bb22b740dd870c81ef17f40c682670bd61fcc1898d231022276c6ec8add0e3618ea03ac07506020b740f08d0703da001c03a82051de617ac27982a51b3215f430a90d309060dfc18e80a5169e456472f870b1bb21aec2ed846b069621da052c0a501ed0c7659580a701ed0a960038cbf0d9619ec16d87a7052a348c100833105c903de68380f683c301d41808007040a07846938d98848318c43d341e1800e29142fe8007040a3bcc2f589db131218140a3cdd90e360a9434782db063903de2be8de90c2a434c06f8147171603da03ac007040a3bcc16e8ea11b320c2403a8085148901d655589db0e363a846cc85eb0bfa262472f870b1bb2078404c83410d76137c2e785db0482313403a85650ab615741bf81ff19be1df413387b4840b0b6c3cd40bf8bfa1f1c40385eb0ee63a843858dd910221aec26f85db09c2203c8298f910af60dfc0ff8cdf017e08121b9ca7b0bd61d8c3d387c10f6643ec3da4357814225a218dc13910a61e4444d85eb0e42376216ec31b05ba0d5c1afc2ff0fe50d5e18d8807000e3bfc40a85eb22710c763d3869115010c6e16e830705ba0c6c17f8007063a0d0e0038aab03c2063c188431b800e2aac16e82ff000e377418d831d8c062dba18dc2db000e1e9c18d8e430f690c6e2f5870b0d76181432a81051d4a) (ReplayFast.packedGroup 6 0x17bc8ac8e6a8177032c3e984b90c06083c05d8cb681cf169c07780e701ef0a7418f83f081cf0fb40738af50ace391462a40ef87da035c276823901de0a7418f8169059a17a40d581150aca36c4613847301ed045665b85ab0baa173474940f79b62309c1eb90f481df0fb422b826d226e2112073c3ed196e16ac2ea86030b9a1bcc42286cf1b21038e7fc8b1b0c39035e0038dc30fca09b406b9079226e213a06bc5a70a7a315448588ff011e04dc7e84093800e038c04980878342021a049c00701c60fb404985c50b8e17bc40b880f0f8e2b344df856f0de60c2c18986cf0fe6145414e901081270fb404987e901ae22f2072c1ff20f9024e1f680b90fde09b462a80cd0125038e1f68dc30fca22dc06bc26d1ad9033653d81931d22030614e84ed1f0d02e61f68794815f0684326409d89da248203ac5fd00ea17b437a40758ffa01162f78048804f0d5405740218bda17bc3ff40078042009c03a81b700420c0c0228075004e008400380b9018213cc04e80051d2206141588023003610c48b4862b09c625ba011c3f90045030604e8057050e0014748818505fa0ac406080cd0bd61bf433a8b0b1d4206e43f540cd800a3a4481c40c18d6a08542798545003629c48be8a8a813b027417e8138813b0a6427785e9030a0bf48af809d1a02030400d84f30a8a45a406b40c19ab22bb426a409d87161ad420f404580420c0c05c8021056202e402280130139011627980070172008400282fd018205140a3804517721504388409d89e6001c0108005004e02e417e80c1028a051c04e806500c229ec18281850bd60afc5c18f250856033483a8391217e0d045b340cd89e605140c280e307f233fa060c02105fa02e403a8005000e13cc06080cd01ca01842c082bf170601cc7c240e5800a0bf406082991f6e077a066c0070042001405c82fd018213cc0c2853f050e1c4407b40c194f606140b290e8817301d41018020808b01143cd409d813a0afc2d283df181102767ba87f50a822aea03ac021060a008418180cd00ea009c0108299000e17ac53282fd012a03040c289810172287404e8013003605dc20e849b1f362f8c5d5844e813b1cfc3b187bd0f5e1e9c072815d013a08047cd8fff13cd02e60038021012a001417e8a7b0bd613bc54480ef1a8e35947c8855d129602e2060c0070042009c0668a65012a0bf42f58c350182004400c80e701ca35d408a818d0242057a073c2fd16a5030627980070042009c03a80cd14ca30d414c809505fa00142f584ef1f0e2a24005801900220394077818d02be0b340b38f7b01820d340be40cd80420c140108303004200140668075004e0a6400384f3012a046c17e811f022a06340af80e71ede006c0df801302ee254409083b5217e2bac0c7417782be04546ba81219ac20302073c00700420014279811f02be02540c6811505320bf461a80991ede06fc0088019024225442f4840d01ce059e85f82ba8243057c08a8e2d1aea039e07380c0823f047c39f411b800e0334010800505fa196c0c28b4b02420dca066c0210606001c010829900ea13bc7b780050bd60bf409c8a7b1aca02e402b855d0aca32ca03ac021060a001c0108027019a0a64279807517aa03bc7b28d4681df032435c40e58e7e1d8c3da87a70f5e057404e838480eb008414c80cd09e6001c002830300ea0bf40a382cf059603247a28f7b040e0afa03ac00700420334279853f01de0a6404a8057050e063403a88ff01ca26041e2811a81df001c3b18021004e033431482fd0f6a1e9c0038021000a1f042fe873f02ba17ac07781851d520e120afc2df0e99051e79981c3049a0afa022c7c10f76075c3de87a70ae601120a2c53f00ae0a1c0a340cd800e033401041219d42045208fc7b308aa1eba08dc53f050e43a438840f794f603ba013c0210606009a060c2df0e95025604a879a80970bf414c82cb059e06547bd86570b85009e0108005004e03dc0258c430362023400680a905fa0772025c0f7030a00840258ea101820bf4010800514f63f9438d813902cd03060108007009603dc08d8185000a0bf47508a7b01de03047f28dd90e36173c2708167117a24ac13381ba82370614182800505fa29ec08d8b4b05723a8418d411b94f63f946ec871b09c2229445e888d0c62214207bc0210406009a060c7e30fba11443ed402780420c140608021000a0a6400385eb004e061407b811b05fa260453d89610dfe3764145867b0bba107416f875f0e761d1c8988750823706144ba8ea1023d045616f875a81ef06140108005000e0bf453d80ef1bb2138416f875881df24d43dd40278096030401080050532001c2f582fd186a29ec04c80ef0166258404a818d1bb23a8426f8f87004e3e340e88f910a422c6c16540ef804230d400282fd14f6001c08a80ef012a06341a240ef94f617ac3db87c10ec61ebc3dd87a701de03dc09087b50f8a1eaa08ac65b004103be3e087bb0f4e3d0c3de40c18042001400381cd012a03040c689db0e360b7c3af87550e9e18c43a340c185fa008204ac2df0e81012e010804b01de0c1404a40b98f7e0b7c3ae409580420c0c025802101820ac40038021000a045402580c1050e015c0bb82fd0166046c05c8a35012a294a08dc5eb0042001417e8a7b0c0a1a5c003828705320b2c005830b02e21cdc3df8fd30f35)) (q (ReplayFast.packedGroup 6 0x2ac3e3881504da200c077880f017e02bc3fd847507d21dcc566803d0de21bcc33886990d9e08941d1878703fe0dfc3208810817f02ac401845b0e8502ae07780ab016f06f429b90ee815717bc01380ef056a02fc05580d508ea33640578b55055a120c63680c5112222ec44e85f706b6104c4cd82470d62215c21e829d063e02dc16640c5818a22643008120818b031407387dd110e09b43008f0881cf0d6c1f480e704da315430088d3007a1e12073c3e90fbe18042098b6b196e29b419487ea818b21843eb899510c617dc13686010826315474d86ff0b260f8c1f785710d5e04ec21e40ab817e17bc5578181019603bc07380aa817f009c077811f015e11d405f85ef018a230c3cb87ef087e21cc13683e9007a3c2446b8a5f11a503162f785fd02420314022889082431fa445d886d04da3c22062c5ef0bfa031405f85ef0bfa1bf436e86a50c0a195402287ed10e200f41ad89d30eda22fc68b89d106f624740f781f11366270415383370251047e6dc8aaf008a0602077c027000e03bc6e1880b000e3724382889703aa21ec2088601023e053c8b4870b0d5a109c04c802b20b1047e0038dc9089222bc45a804920da22da077c0ef0203001c07e4063800e018a077c02701de001c40584751b9103be00380ef11162894003880b1b921e3444587e51b86009c87986b5116e21a42fe85f3007a181432a8101025202641538c51122a225c1988dcc8203056c1998eb709ad03be00380ef01fb289444540ef800e370c40587e5116a09b46e480ef0d6a0bc443488b707d235b2077c0071016372445a87e504da1e346e1853d0d6a21a405f803d11b63c22062c78f0f261e5c3bf856f0305000601e80010012020400981fc817f002426680be8177452406240ab826625642b384e91082329a03ac8c11e7e02ac45e40638616385c0fb4027804e2aac01380751156001c45180ef004e01d445580fd1556047c05d80071146018c080411f800e035c45140bb9556229400388a3025e22b440385ef0a76040405d811f053a30b461d830b09da3d2208fc78b100e21e405080c7114a225445685ef109a0c4c082869319261a34453844b09da2d3208dcf8f0a9d045e5b286fe81fb009c03a88ab1556001c4518fbd1ccd02ae2748c02804f009c0558fa7039628e468640d79c76006c6fc40a38be6028c70d40ab85b6009a049c50b169a105a013c0070126009c405846f1ce9009e04980ab004e0c4403a87bf000e1ee47ee8fa9192e3432013c0d7004e1074257819f222a111a013c0d71cce001c07e84af033e2d3c5f286191842285c5df8c6b04a2009c6e440fd9f7a001c07dc4571115035e03a823300ea035c2578c21155d035e03a8457112102ae0558311000e1ee423780928157024c05580d71cce03ec739862500c704bc29d8063047606840158e85085e0064141817901f9018e20e80c70a760684015842f213a018c7dd411583422fea07dc0ab1cce03342f7807511862abc04386ff15a608f2078c893111a21147a1888e81cb2b842ab85591ea9035e049846f0157001c23190a118a202ac3ab409380ea024c3ce8815000e202c7de8e74812701d4003809301ae1efc3dc8fdd1a1a117422b87af192e1eca06bc09301ae0394077cfbd0a76341c7398e6701e2428c063877100ce2e3c2de802d1fb203ea072c0750bde22743008aaf08ba115c44188910d6a2cac61089ed174a42a206bc0071b92115c85081d51115024e03a800701261efc3dc8d0d08ba115c3d787b30177240c6fc8c96812717bc03a80930176117422b80d71f7a399c06384cb03423f5a06bc8831122021c64b40bb800e225c45b84572142222c20c833b047637840fb90168127064c2f78075000e2abc6dc8e23091237240978c7108c639cc057874b02c20f9c596407580ea072c555809300ea072c22e8f1c812701d40e58aab00ea072c2d3800707da024c686828700ae3bdc060854301c610048978b4b01b216c4378867101ae02ea071c8f91e0d035e1a7912f030a39ec11481ff00720abc6ba40c191fe23f462a40bb83260ae425d88fb18a9024e0e585a70a8a06a46e187e5209209a44768c5480eb024c5558093000e228c40381010176075404388a500ea0304456860315f22132060c7e3100e17bc35086f1020202ec00388a300ea284474d88ad114e159457c84b909da083c2ae40bb8fc6399c4448007114602ec30086030bfe225442688a708360a745ff40bb8bde001c45185a70176229429b8865022e15944f685ae817717bc2d386050cee1a8437886d904da1e1c74a8c55114e15944f684ed0aba039489740938126169c68683ed0f3a015c2f78fa901762be489b87a68177024c2d38057000e1ee47d4879d0bde0fb40668c5481270fb404980d7010e0fb406b80bb101e1f1c56686f10de61b8436780e301821a842e285c71afa03bc0b48af91c9e06ac27685150ace04ca077cd7d0f8e1fcc1e5881101cf068422c40c18c02180c49f880501821fca071cfa7017717bc1f680d7017606043f4826d18aa18b430086031172226442884ed053a2be4864888d08a221fa05dc5ef07da035c07380bb053a0c7c0b48af9035604542b285671b6204cc276837c817717bc1f680bb15ea315465b85671c8902ee2f783ed0176038c65b860322b2198c65340e38aca03bc25780e281df) (ReplayFast.packedGroup 6 0x1147b5803f00e5011e1aa804680e705ac0e08a450d6a3d341ad80bf1f4601cc1978c89183a09745d98be9157a15cc6cc40bf82d6289c0b98c5920ee43647b18cef09fe0522039ca451e9a3e8c24980bf084a0fdc2da822d09aa3fe41eb8d9900e615cc55c40bf850213145478331154102ee2c78ff880b7076402d40ab8032105a04dc00100d2009c7d540878366142a024c0271a19011e0d2850c808b06941aa887c805f178c6bf4027800201a401380010776009c0178007168643cc0038b43000200bc44588b7144a001c23a82ff0f1a36344278e4316f6225a017c001004e0eec01740278002011c013889101561d22013c049010e02ec6be8001008e00dc013804512aa026c44788610bfe159c0c1409b9afa026c05f8af50df21b3c3c3896e817f3fc467b8494804f012404380bb1afa0004023803704320114013888f10ea200c44688930bfe159c18386fd05fe027c57e85550c46028444388670b59009e0138047000200dc04380bb009201146be896f0faa3eb466c85ff09d217dc7f88e2d16aa2b8c25482910df6239a022c0bf0faa114c0228800809300040138087008e02ec02484ed03363eb412c8cd904fa00b48b88d2d058e07ca04dc09b102d01260008047006e012405fc803008a2232024c001008e02ec6be803700921f5205dc001008e02ae0cd83550889021e0438e66812713b46c040878002011c01b819b004e44bc4f680871122200c44685ef00c6024c4474087810e000402380370156115c45240ab804e0004023819b225e27b40318457100e229c2f780938bfe167a043c4571155018e2768d7e80ab17bc3ca40478202001c013802f0002011c0cc88b6808f011c00388b51116370c434805507d21e544574055800e181c6e180631b9a390c44b4047800e222c51286b5004d00be00380fb1145009e0008027005e00dc0c081f5010e01540234087955e281c1f4822f02650156000819b08b100be01380af1df9009e0038b42800300bc000802700aa3434063816f1a3d01560178001004e01540988f4c80ab0004686402f804e00bc000805521e63432039cd991bfa452c1c082db10090156013802f010e0004686805504120c2414e831f02d20b14260899680ab0004043802f06120c7c0b4861704b601ca017c0870002343477b8a451c0a17f401780550cca37e4143805718ea024c6fc835310f90156017808701ae000452285fd1c0a3bdc143805718ea0154049cdfd007a0fa40718d45119a3c2202ac001004e021c6868ef718ea015c1438f4d005e13ac52285fd00aa21f40c2800d01260f841f983fb0b621bc433889ad0452088c78e803903fe11bc1d983750175024e4c9810680ab0d3c06f402f8002021c686802f018e19948488092805f000401380871a1a3d347028ef7005e015426e83f91bfa037c1fb83ff07f20f8486584d701862fd42628c5118b20264184834117de02fc07f8f6280ab13741f08c7500ae0a1c2a180c0805f000401380871a1a29142fe8e051dee02ac01783e107f237f402a8d7d228a3c7202ac17302d60fdc03384d306120a7486080bf131e044402a82d11e4a03b421540bf89da10ea017c087004e000468680ab02e605ac7a68ef7005e13346fe80bf1eea3de45cc82d11e4a03b421580de817f381401e815b1e9a29142e08c83078e03146cc8f1d017e0d1c065840f1645032e05082671006203c1ad89c0818b17040e08355077902fe4e987b30f3a1eec3b6910d0db100be0b9816b0d3e00bc7ba8f79173602fa017c1730d3e17046cb802f078e18f405fc30909aa1a6c71f40ab850e015c63a854301560f8406040ab9dee015c1438e050a8602ac2668dfd007a270a055c0ab06ca0ed400786ea80e7070c2a1807318720b2a05dc659072d02de3d987c10f561ed428187bc8157004c6f640878002001c637400181de021c055802720da000205ac6031d35000607780b50a7602ac08a8027025e29946f780b7000102d607780ab016a02de1f2802b169a416205ac0ef0156033455781811b7202d450383e9016e35f43ca40b786aa2f3a05acaaf030236e406580d91afa15bc74d40ab81de009c05a80b701ae02aa05bcff1216e341c033877107fe2e3a055c0ef016a02ac0138d7d1dfa02dc05d8fa51afa02ec097853b187a02fc3ee889310c21e0c2fe8347007a02843858e0d183e1ab41bf80ff08fe228205fcd7d08a602ee097853b087230f41b287db10ea037443f8781110a217c0f285f711a6181432a80bb135e0cdc1998915175a06145fd917e81771e040ad866f024a273c07f849308f621da05bc53b223a24bc3ba8bfb078e15fc1c580cf116502d6077808701561cd4055884b016a02ac01380ef1afa02dc05f80c50175039e1f085ae818b114c3ee886104da0fa462a86010c06221c67b8844817721fc18080ba817f031409380bf060233648ac84530fba087c44740c599b20c0406e887f10860a5418088430c0621d42fb8e2d018a1aa42748881017f09641fd80be818b3fc42b285670c2e2204192825915aa02fe1a98b368177210c30187db1ab63a6c372856501762df430a8c271c5a21dc2418216816f02d4055802701de0c2414e8cf701ee13b469640b58156212c4aa809b008a224a04dc0451739000650380cb18e202d404d8000808f114c02340ab81de3ef407780b7004e)))) (q (q (q (ReplayFast.packedGroup 6 0x13b4612883302321e9441c85eb072a20ec04d8c4f1dbe2952021c073008602a441985eb025620ec17f82c10c0a206434780ab0fe22d145b080ff020a07fc31b882c81570c0c021c7cf04da01cc2778043106617ac0598add03fe252c2ae4043815202ac17e800510761f3c40c81a7008502ae6f281a1201502a601b80b680e717f4300883b0cd220b2035c5dd042501962f786030ad2193c7ea86ff0e3619ec308846916890156160883b1032046418287f100aa01ac24180a9105e1234415841d184a0192035c09b060a1fc414a811902f618440ff871b0d0e2d1407f863700cb00cc04f87ce80ab206418287f10bde20ec1608603103e01942418055105e0fac35086ff229e3244596871b0cf6107407f81630c222d8423f87450aca15a40ff837f165220dc38388291ff20d344194065860a1fc42f7860300ca20a437f867b168a03fc62f83b880cb1fc42f786031a7203fc08b40558906126c24f882b107610cc1608ebb10523e5c0328f1e806720dc10085690bfa00cc40f806b00aa20a42f6848717b1015641b8569040202ac41980550066207c0398017044101ae2b48201015620cc02a8033103e0d3c0358828815702cc074406b898e08042b485fd0e5a17b45ec86fd0d4218146018cb30dca1c6c34785dd08a6098c137828f00d60baa02ac2010ad220bc1f685ab0ad21bc437786870dc22b4c82b828f10421774241848910560bac6fd882c8087010c8c2881e808717f40198055106e01cc2768829068e010c35284be80e70b8410c80730fe217bc326881f01561de423a8e4c815717f401983e919c62e4c41b40738b4e181c2fe8003221e015c143881f06560b044798f0880ab015441783eb0b4e0e642008909006620dc02a8bbd068220bc17082190bfa1c1c05c837f22be20d202ac82f07d600cc41b85a70732030420080730006402c02a407385c2181c2fe87a10c4239f405588ea806700cc039882e818317f41f480c1000614dc02ac7f100aa20d2060c501030a169c1cc87a10a8609a483786f10c4619c40218e7b1f3a20a40ff88370ac202ec5a5838e81571e8413485a704320cac1608287039e2962039c569040201cc100860306fe0e044168bdb1dbe02ac41485ed1806181438685dd0d1e120c76c82ea8157106c60c847f015603fc38d86870dc229dc175407398561b843789120806700cc3e783eb0bfe09b403980030fe217bc62a4073806601cc3bc81610f9e09b401e83eb0b4e17fc1cc828718aa02fe47184cd119900ce01983030fe101ce03983eb0bde17fc73587ce817b0c0c3e740b786063792019c5a7006502ce0c8818d0fe2000c3d040ab8906126c76f860a806720e42f785ff0dfa1b9435086f10df21b24302868f015620cc2718cf1196213e411a84e5103e0d040c483070ef202dc2b285690ada20ec0598c5507de00ca05bc5ab167a1532059c27304ca17bc2ff86050d1e15942b4883b00671cb417f861710320c2c0198fea815720e42f785ff0d421bc4055881f07d202f441a80371aee1e82055c8390bde17fc37c86cf016e02cc27588350f0e02aa05bc8390bde17fc35086f105b61e8401b88350ace16b2059c8390bde09c43d08037033620d42858c31060e0d044148779014202cc0498836816717fc2b384e90df232dc35586cf06e2109c2e88512815701a441540a99032026c055871b015239c441b8c4f1dbd02ae14a86870dc22d1454080ff03fe18dc41b8551060e1f3a054c30110323c6c73886111dbe120c684409b8aca15a42b788370cf220d204ac191052a080463f86cb0daa19ec33b8087a2560b92039c3050fe1017623a805c80cb000c726405d860a3932028c30100a20f4a02dc435086d012e3cf87a2807f0d845758072804f01945ab401180ba2ed2005c5eb0859001e2f78f508003001c000800b035e069c04d400b807e000414c8007004e310c0d880a905fa0014159800d03b9001e01f8001011a00040018087060600fc05b80ab012a001418282fd048a0a641508007056a002c02d804b059e0b2c0648b83191206541978c1d02e216cc0ba8011046e1f043b187bb0e7e2fa40ae87bd088615cc6988a2e80b7000401f8087016e02ac122800300160c0c04a8305193202cc6c281c31e6600640088065049a14645f4850b122e0d8c2f184471ce603ac24d8b050eb61cfc02d8952816702cc12240b7802e0912055c001010e026e0018245003221f2043c03f00020234013407387b61362013c0070002000c01340458f761ef427480b6807f011400082b1007d01263d787c10f4e1eec7ab87bc808f1c3403a403f808a000401f80030152246c5a440458002091401fc00701fa000401f80ad05b240ba01fc003000e009e3dc82df0ead000600083070092026c01f8045018e009c2528151204a2ce2013c045007e001c024802718de021c29a8027008a00040038c6f007e011c6fe8a4500e631d2043c0c709d602ac283407387d2026c02480270e0a3e8c300800718de13ac0ea8d7d1e3a1c2c65b86a1068e1a9c2b486f1095a3662023c4eb1b0101160138f4d007e037c003802718de13ac6bf8000807f001c024802718de00fc06383e5169a105c043403f804e00fc7878f1c807f001c04d8049004e31bc00086b5008a43cc02382ff007e137426b83f70b66432c69b815717ea13146728f62807f) (ReplayFast.packedGroup 6 0x2f629d83030151029e3b180fd030d025e2e083c700a9008e00089988043008c010807f8a7602a2011c021000613b418183c2804302748298c270b6a2fe400685b70afe006c1b486ea8037006c0108c270b6a3df2010c4ed00363e1401080231f3604341c682ff014e1dc4144402380360084276838f07ee2bfc2bf90691ee9006e01084ed202a006c03f838f09da3e6c08682f512bd006e613801b0b663df200dc01b004501fe00d83ff00472e3c05440218ece04bc3b7801b834e13b4285850905fa0c1400d8b95056d006e27682fd0a123e84001830309ba2dc41e1807f02e60152004c2fd0152002400d838b05ed006e0048fbf012e02f41c3907f004214e40f78d6300462f54176861700360ef2011c0091f7e025c01085390906008c17e8dc300122d2c0754021812e02f400482fd1f7e2d2c01080130036003406a4121a18238fa06ac38701aa42fc24180eb024e12c45838972817b0bdc004409780120bf409182f6801300247df811e8013002405e8097023d02f61c586370abe04342c08207066a370204bc0bd0242025c11f89711389025e05e8009125e04c413d869f066a0fd4086813308fa2e8404b4131801202f409085bd0b8604c40999009066904ce0868777133904c61fe8b0104ba11f40868334824302f4090869e816702cc4194121817a16cc09090b11c862342090c3f905fa370c29c8e4301d6120c23c841d1ccd03ae74886ff15a6007c63490e31c3620c205ec00905fa048c23b8301070e02f429c866f024e12840ac815709620b4c17d812101d604b600c800f01e703cc02a40eb896214e41b080ea824314e409085c2824f14e486e8771212d02f627882fd024641fc23b838706fe17a414e80bc81ab12d411f90dc817b120c6e1801f017a126c6a08e9114ca1bfc5698c6921c638e441840bd817a0d4462c40bd80fa007c6e184831cce0fe424f84a10ee217042b280bd09d238cc37186e50d9e1c7c289860b1f2902f638688c0801300241c580d5017a41fc179811f0a722f52090c3a91a21047e17e80a881ab0bfc004838b00c102f617e812280c308446ab8d6a80130bd45d0847f0836002446883b080130bd423e8ba116ea0bbc004869f002a0fe41fa83bd08fe178c23e89210c2e34540308ba2806700043f887a1000a20ec2fe80bd10660c0c3e782fd13320cac40c826701aa20dc01982011072047c6498add0f86007a08fc8f3049623ba06ac00105fa20640028999034e01ec1aa801910520acc00083030f9e001441d85e50522179c2fe85ed13d61bfc41b8ad30cf62a040ff855d0aca2eb464686111dbe007c2418f7d0a3a111a05ec0010fe2032c05e80010166001441d85fd0e8a035441480ad2071035600080b3000a20ec2fe8c808197035402a4043808620b202ac0cb00a9045e2cc8810820f00044be41018bd629b207ec35b0f0502c62748573016103ee000882305aa0b5c3fe80030f59034e22080d28163080414b80b081ef00040e240c182a603041038c2681df130c25d40eb8a5e079c4b9406586260192074cc771aba2f4206dc4e901b5039622980c2803f0004800801f00061eea071c4131479037e2fa8319202d007e000801e81b3000460540cf8bde3f52066c5f90be220ea065c00300e5032628f8f32818f000470540c58ef2028441440c38002200c16a882a818311dc81340218bd6008201ac035176d02e623284ba816f412c05b90491de61f1a05bc7b920921f92058c319076d02ae3048ff11fbe019a054c0011bc9027604e85bb199a30ea053c477025a136204fc3090e7a0bea04ecdf7079a2ef41c784ed2166314400b8bf8813714ec041c00100f300146f2407380023c7a02ec0b1014e015202cc7bd0f76452c71c405580023932028cbc915e216ea021c38b008620e4829883500aa0be441d85fd00a21f3c02c8d9d10661384059805d0c5620a41a0841b1b8d0166028804310720e2c02c882900ba20cc04e80e50c81017602a80510f9e010c41c82f9107617f41c59053106a1384059834b0c55016602a862e80a30154028882f05fe01a441584510c5e20a202ac04310720c0402a83071dcd01561c580431072414c41a812f1066138441d85f10602206408c83050fe20a5404f87cf01660154414841b183238f424182c11dc501561808819052a0e2c021883920a620d4097883309c220ec2f886030166333c210862a80a3010c3d288388087010c2d3805900a9010e2d3804300b21de418088190c0601441a088330bd60e2c4888da3106901462d380590ef201741c5805080bb169c02c8779189e017441584531051010e3138073008601563bc830100a9010e1a780431e4101ce2d380730ef20c0440c8603000a1fc42f7809d0aca024c74d87ce80e7010c03c841b1e410166021882f107201cc41d864900f220ac20d805880e7010c417838b023201cc6198c250106120c1a0809b0c82158441984ef106a16346cf4079823220e404183410716244441a80790aca02a4320883302860f8444f40a99866026e61281531bae043a03cc0050fe20e2c61980ff0abe07fc5fb881900f2185a041cc33184a054c24180ff071639bc58a8ceb07c2020c0338d0f106a102c41d80050b2a1fc42af81ff041a2fdc40c40738836107441484511055010e039838b20a6010c41c407382320e543d2836b0bc6)) (q (ReplayFast.packedGroup 6 0x31a06ac0d50c71052643787d7040220f209cc5410026150a074c4a901d102361f585af0dfa04e42b28675030a0232017c02f1631051e417845710550516844801e82870fb43fc41418bfa31f209fc2d705b6072c01940d1852a034209dc7930f2215a43cb413987d601ec1a08707065232da099c5ed0c0904c63fd8773007a1f1a096c47500a9049e2f5860481ab049c16a872b00060354392412780021cba090c003020d047e0028060816702cc405411d833602a208dc76302c21eda08bcedf0866224a087cbdf12d504262558a9d1fb503e660980670c2e093c2e040f7801208841a7910881e3122474740ed863239fa075c005025d0376000877881ab0b6c06a40d380123b9a064c00117e103060008e06816700046c340a38002379a04fc60121f5025e0008f22811b3fe40ff8ac480d70c4c035407f8c461a943688cf1069217ea03bcc67197901be5628ae71d29018600082bc80b317bc3854053820e0a8400180d50f7d009e0139042809b14a43c140458e0600fe00088188043268c40a401b81661f3a00cc413027d00561f383a719ce1b6a009c02100b22ab403b85350a7603dc02c80210026126c26b401380ee14d429d8013002a03742f680a9003601dc29a801f05fa0d6c078401580ee011404f801b00b214d400f801506ca14ec00c830305fa014c788803f00c201344b740618fde3cfc01e89bd04ce092c4e0404d89d204dc748857300c2144c8a489ad0db100fe437885f10e63d5c41e401980fe01da009c05900ee14d400f853b00260d6c8a880191ab20b7c3a7401985b6200a009c0770a76004c00c83031489006600d807700260114439853b0f82016404f8535003e00541b280530fde00f44dc81ad01d5004e00d804500b2027c03b8535003e00541b2853b002621bc3de801900a61fac01e89b9035a025a00cc09f00b2011400d804c802701dc29a801f026e13a42b985130dba1c7c36c86e100b2004c81f4015826e1e443cb87830eda1b6437084531c521e041bf836d0145004e04f8059083a106c0e38059083a01dc29a8021007e02342f180130a16005429d800f0032027c0378be109ad004e00b801300ee14140108059083a00fc20d809f09ae2f84006811d038d023603b85350a7603da03bc02100b202345ed8c3d08f20004060807700a9030600690f6813f04bc02c801b008a0c040108fcf093e0fdc7678108811b0114010801b1d1a37dc26c40738f8200040da40618be215cc08d405980b2008426b405980b214ec03084ab047e01cc5fa8b8e80e7016403084a909561dc2030c12f00e6016429d809f0a76006c1dd8061000600840a9815902ae0c2417d85e5025a141a039c0590a76000c00d84a70946129409783bb00c201cc5c783ff011a0444090876e811b01640398b8f008a128c1ff853b0b7a129c03385870aca006c25280030906007c0668a651afa023476380c0811b35f4386407380b2128c253877080b30234241802100e602a40028059013e055c8654059815200140008dcb008a006c29a8058813f3b745cb8b02811b011400d80d7094a120c04680a8813b005c61b408d8542016602c803280f31fd42dd4049902215cc40b4045985e0086022853b004214d400d804907ee0ffc2dc85b3000201cc6f28079038a05ac0d182fd042a0cac12f4049808a14ec04180450a7602a402480450a6a170400d88cb05fa322429d8021019200342828a5106de2524025c0010095012626a80450a76020c02480450a760084006853504623dd45c48501025e1314409809d06120aac158808d01f2034c2f4409d8b6a0bf40994049808a14ec0108231093e04bc08f81a70611011602284d30e31011626a80451316135402283f717be16f2022c00100aa05ac0b7801b0d46135409383f7004201142de822b04621dc40d38111013d0116010801b13ca1a8c04e84d5024e01540b7816b034241442db8565001a2b3c4a787a10f7a452c84c8c13141201146d480ed00d230dc04f82fd009100860988117000a015417e816f00060a840198df9003e05ac00d83f909a637dc1818ead021e008428485e503b500866a281411d2216cc16b87bd0f820674010857311b904c608b800300aa001417e82a1006605ac6fc801b09aa04c46ac82d7009104c6241801b00b2306c4a2405985ae01643e0411b89d2046c28941178262045c03f8718826f17c42fb8892826741a4054413189aa045e02a83f702d605cc08b8066824f37dc6d04117815214ec13d842e81fb029c40b40eb800220ea060c7fb102e045c40240a780023b1a04bc001106d02460008ec2804315cc27485f10b322eb4601830b0626395c0ff8e3f1091006e00d83f90042025c00d83f909da029c6c98090814f008400d84ed07f23e847df8b1e8123006c276848b045a2492010cc2f0037006c0d081a70151006e010801b09da142c1aa80eb0b8202441e38efc8123006c0108cc509da40541b38fd721d2007c285800f01d6327409780a7002a0064048806f01821362075c4ed0a16005400c800f0042331400f8fd721d21424075801b202a0d9c2d982b71ff203f40938ec9025d049e053806f05ea132408740fd89da142c28482b70b663fe41ff801900423f5c075901509a633b45cf812f023e3ffc80e82b3061101be0379151123103ae2768303118a02a206ac2d70065) (ReplayFast.packedGroup 6 0x4008800b001200ac00a800d001e00143ce853b01b1005600287fa801b001400e802b00c20004008800b0012003400b8131002900ae000800f010a00ac29d8050805700740008011001600240068017000a02cc6ff86db0da61a9c03082d503061f2406e400d810a007a005c00f013602cc0028085003e028c30087690122003c042854100160034309800100220c8419183350b8243943b8400d801e026c0068341016615dc7138192801b18540028001002215f409185650afa003c2d9800d013602ca006c00d010a007c0c984e9003a028c00280fa801b064c0518005013a0eb4059809106922bca005c619048600ac00080110c2e2c7400590f9142a05340168b4d001a03ca016c017000a00740448192801700ac00b800100223b5c00786170b6a16cc2b280a3000a021401885e70392002c04e85d7032602cc85e8ea1016e07cc016805480171804007809b0326005c00280850166002c509834106fe0eb48b440318002004430b856505f607fc0c98031195a02ca018c09b001d00ae0a98110802f000417f8010801f003c0008010801f020c007802b00a9003e018815f0b86043c04180310b860a0c04280b1039207e400b80f3142a003a058c31f016200c48238df505a6170c3b88d07010a070c0b440318002059c01890f9003a0562044c0b30112349c26840899f4e0182018ced701120344047803081a30cd400e80d08113007419a808901a3304c79a8614806307ec0414011810a007400f808302ce00c40c981150afa02cc0a480d1169e034c00885e30aee090c25984b516361dc45dd8c9d12ee0dfc1f081f319d2175c430845310bd0046069801d1fe63e0c1078011193903460a48031032603441d5414b80ba10aa068c1490062064c0a5915901a204540598085003e007400283091b8a07ac79d4149806205240c940d18062064c0688149803a0c1c0b140d1800a034405180310326045405987f30c061fc414b8085003e17e42708dc301061a040a58ae30822104c400880310d62bbc21440d1800a0074030803103262d3c7d340a583061f1a018c19f000a06840188dc301a20a540a487cf003602920a4c2d501a300140188dc30342067c0a487f0806306840cf8085003e13a42a38005013a35f406887f10f8e3da401840d1813a060c042801f000a35f406841a1800a308a0cfc06901060eec002801d0186308c0a380b3010a007c0028dc30bfe0a5c22982d5100224ec3c48cd4833b0a54149881882cf02140e4414999821f1a07cc13f0f39021e25780a2810b2bec041401d99b2021472080f9002602cc0428193003a336405180050ff61f5c0b3852310c206740a48001107a0a54209819109c6180440f8a3d0ce61a24043419d803a059c29180050ff6021416a881f21e625620b3c01d10be004c0598085032600143fd80f90fae06440b388270efd059e00e80050ff6046e009818081f300740028091130a1a8a042c57d010a03e45bb82ff2286261413c900681f3004c05980850d0a04ac00f84e1060e00143b3801d19b2028c30087fb10c2082c3bf881f082620f41498a3d020a0c3434482e6810b15f466c8085216e090c1d582ef1509021604290b701f10216002808502360c2200ec01d02ce064a00ec013003a02ca0b3c57d0ece0e6466c80050aee315c0748167156103ee3008cb1069603ec0cdc45d018d066609f87ae832f32f406141938002064c41b41958e362c9a0c9c13f05aa1ef40018810802b0d2400a4175902e05d4083418f8836028a0c6c09d025d013e02783b0831311e405141879a72028a055c6091fbe3fc466c827f0155048609087be80630a5c0184181860e01540b7830108ea06040598183032200044cc82a101fa29ec06384d709060d2c75d85cf0c55060e0008e2083030a8402a8475018e3ba407240d981b2202a08dc3f91d9e45047f88d07216e046c03340d9800603620bec5ef0dfd05ee6a080a28167036400180b282f3000c03940e999b212ac074417799b2028a0bac5691021035634e80d482e711342d486c282e318cc06a41458aca15bc0a240a38146000c09f87b482db0d34315416b90b6215c2b488528117022c0bc4167850602a20a1c14300c105965028c310342150a068c4e901a1058e002857d048627cc30a824f04aa32745dd801107161dbc6a8415d95aa05b460b411b9a0e3fc466c8957010a065c8238de9027103e63b3857d0eea0fe45bb810901f20a0c129813881d7001407240cd800a041a021c043106d02f62a18fc0816318641ef861680f3001400187c1031a22da028c0a90026007c00180050f821e8418a8051025e02f408d879b00f21ed417e832b0f4e02c43de84ed06ba3d6c0ce8b2f138e2cc44d5407980061d8c00287c10f6e177c03ac2fd0f4d0146181800300a213b485a80790aca2ef41a0800500e603ac0098001027e1e843b1811b0f360c546d9871b0e461a6434b833904c2170c1f089d71eba316c3d54051800235340008005003e033417e8051065626642888901203e01d20aac3bb0151003e0af8067182616f41278616801b0034007850a80f301e42de409d82ba00047ee809d010614ec11f81550506170c0448d04813b02740ae4155a14641ac7b9806702aa1f4430a415f8b12436c5e5415d80260566002815780c2054622b80c2822b0454041414f800a))) (q (q (ReplayFast.packedGroup 6 0x41c0c980db003e17dc1ad8021079613a470f400d801a007c05580db8ea603e2055c7c705c2022c006801f02ee180c6be8149024e0dfc4888193061202ac30287f10d1e34a2006c7c705c2022c083800d1afa05540c98f6901b505560bb81491afa1f1c301812706fe252c613412794da05da006c50f0f8e0b84006808a813b00b43e38817017a1bf436886ff0cf62b4c1cc809d00260554059803106021fcc093806b09ed049e3f981931e82176441282e906fe049a0acc63f01650556018831306021fca043cd7d0dfe19ec569808703263a5c40b817700fe05ec0bf407f81fe01fc63d87f2810f35f437f867b06021fcc56581ff15a6021c40b81451b65021e4008d7d010e1bfc33d817700c20c043f98c7b01fe035c1bf83470e0d01263b98031090601220a9cb2f0bde00040838061001e0b540c18161011a048c13688c920ca233a005c0030015053e805859d003d05362e78601016617d4063801b02d9043e087882a82970c543f840e981d217a2078c6010912366c0788f1906fe1f32046c7cf1072023441741498822053a046c08d103d038e40f80e310c104e62078426825f309c0c94129827e1f0400180fc824f03fc06b4125830a402c00d41238f9e00f440f4121902e3acc3f84115869602ca088c10707d21fea087ce511125042e0c7842a81c339648aa88ac813b1fec0098349016502260ba8088806b063c0c4403181f61f1c01a8031020e02f43028697013a03847e940bd8bfa18040bb8816806302f400480fb102e17f401a8013016600c409887fb02b60d246d68ce0817b00d400980b301f61f1c01887fb0ee6002440b85fd024e1bf435286551fca1c6c098812501fe00043f88d67069238941bf846901ad026e7298e010b5d00c601a809b017a05dc40b85fd0dfe2b4c01880b7902e041c6d98d250aca05d400f80b717d503860ad84d6817b03ec3e380350136041c30080bd02b609b487e84da817b03ec65086950f8e3f4c04ec30b00021fc418a8619102d026e351803581f61dcc0308161006a1fcc05e810f01361bfc72486b3013204fc04e81210012205c0708489194a164c423880081c30384085818881c302dc091409d80c21dcc05e80fb02c200d43f9810f013602743e3409b8f8e17f430085ff102e20440048103016e041c04d818904da178c2b0855b04ae03844728dc0821f1dcc03080fb0f8e1fec72586510caa188c30285fd102e00247808106817b018407d87c701fe02f42fe86010bfe205c4088009020e09b408187fb02620fac086c02b11f235144674103816e035a05ec0ff017a042c05140bd81f61f1c03080bd013a041a05ec6a10e36002440b84890163359c01840358ee601840b080fb0f8e1ca417086031faa1be430286950e361b2432a868f027e043440b83130c623f4c51b8001100609ac3f885f515960a5c3768db30dee34a40ff8f69043a09d424784910aca00d407f8103016201ac0948ff90ff62b8c05984230912018c05e837f067a3832086c60305c201840b080090116041c3fd8fd304da00a41718e4a8217018c087408782ee021c0bf40fb85fe1fcc301802d02161814347806101f604340bd8fa6821f063c0bf410d85fe1fcc3b9810501e5042e01682ff0fe6180c3b98177020a181434780f281f70bfc3f986030c0a1a3c07f80f398f600c2074c465083d03662328392814711ec05140d788fa028a069c47f014502f624080a2816f0e2c051409b821a028a049c49b014501fe08580a280c71074051405f894a03a2028c5eb1335013e2f6805e809305847fa402d85fe205c0318dc30fe600b4030804f06261c0424680b6805b02dc3f980631b86205c2fe80490dfe19ec350871b00d60c4c6e680a3005a041c3d287fb102e17f40318dc30dfa1b4467880b2809300b408380510aca012400f85cb0151014602780631b86205c17f87f30626407a027c09b102d00b640b85a7005a05d403185fd1b860142016c8170bfa018c6e186fd005a02cc03f87fb01260e2c65b83e1009d00b640b80631b86028c0168dcd016d014635082ff00a1026e2fa80308127169c40b85650ade05d433c801e80ef0e04249807680c70bfc3f988170bfa018c6be80930026041c35083130e3635ec00f80370151024e04d806080c702f420d814b017a024c0319104817b1fcc05180bd102d014638d80508127205c049819302aa041c2fe80d11afa1a8438d8e970061034635a8054817b0c1c3b9831316f602de03488028163120c244848d0146191c401409b80d23e9a045c09b011602c46e18d7d09da02bc05e40b1820e1fcc301809d80c21a843788e468137022c84381ff020e1fcc301806107da09b47238c550de2370c6be867120fa2642045c08b020e064c2b3801f04323da43f98603013635f437f867b0139026e08382191ed21fcc301809b013b2b2c018409b8d161a3c33a8127158a346c059408b84323da40c981070fe6180c03083ed196e16ac2e385250de102260c987f3102e278c0184085a016007a023c0130012216c2f780d71eb237ac4e980468107002409740518fe603b4018c0010fe100b6189835e805700248b180050ee604c40b080810116101c4d8401d8bde04c446a40178542031a00ac003019100463b9800f85aa0372006c055053602bc09c400b827e1e9a004c00100120c040084009827e) (ReplayFast.packedGroup 6 0x1bfc33d8acb03fe1a8409f879d0e360b843e38f69005a0064094814501d90066003800d003100b6170802b00c200b407e808b000d00b60838d7d0c06181c06f80b7010e1fea015c009006e35f4015802d102e01842fe86a10dfe1c6c33d806906021fcc318880300021fc406f8d6700fe0122034c8171afa00c424180b0805b000401680371afa01a430186050d06020416a8c9f0e0500b601b8d7d00d2180c37f867b1ab61b44067871b005a01d400480fd014a01ac041408180d20b840048999005a00dc6be818501fa02a416a80f3003501a6016802b006e055402f80c701821144061402d811e00ac03480c0805700dc0638075006e35f4004802b102e00b43f98313012a1fec1fc8009102e1fcc18980bd0026056424180810061025605e8009102e004c04e848302b100b6004802d00be3e92035c191012a13ec0358192805700dc00480fd0056180c03a80371afa0c4c08d817d0e1619ec3568b4501fe01f42138fb3081a174475b80a28057004c01b800901fa06042fe8075006e35f438582d50d5a000406e881900560bfc02f882a8107020c0594075811e01d422e809680eb01d404740bf8bfa29ec02f8892812f00dc030408f806e031a034c03708a201a4061407d8142003a03ac013022901262418126806f000c1508009027e00cc3d787c10bea0c542f685fd06061e6c01b87ab02661a3c80f8565060a032402487a700be3c42024c5fd0bda34a482d819303fe157c7fc837f1c1e02ca01bc305000604fc181879b00121f042fe87af0bda0a8401983150bea0324380860509061a3c03a829702823e042cb80ff0206064a015c0a10271009e0028096800f0014003802714ca0542014c07b0325009e002819b000f00240028107000e00ac08f8193004e02cc0028dc30052057c0bb8381000a180c37f8a130d66159438786150906065a013c00501220c1c0bb80050052064c1c08049003e182406c802709d6180c37e811d0d4a142c1a083e91d45009e01b8009000a17bc77f88f50222009c483404982ee0e0400280290c06159c66e86e51ab61bf43b985c903d1001e015800500c20014052807d032605dc0148201000a356c00386e50616012456f809080fb05dc01482e1000a064c3fd8f690702286c082877300aa05dc002816f08ea35f40a48bcd15d101262b286168057001408f802b009202a40148019816605dc30182e1000a02940b9801f00420a5483681910032030a010c009000a0082024c0050056370c059811f02ee00040148603060e03ec14a812b00d2007c03e8ddb018500ae08f802b09da05dc0028055000200a4170906d014a00bc002829f01d100ae08f800500aa086401580c720da0392015c02905c2001423a830880530014014817700c20334086816302ba0c0401586fd0cea1c2c329804902be060c007803d02a500ae0b1830102ba00142f7802b0ee500a60148005017e023c3b940bf8052003c047c30102c502064c680548053000401440498012001408380490ff500ae2638119001200142f787c7020e04c40a1826d02c200ac05f4029800a057408c816300be043400481230f8e041c3fd8803026209b420980290222023c0408d4511ed023e0048005119a00740478bd303c61012014c0050012041c136811900621bf401484830c4607fc5368ae906fe064c32085630166007c2c5839b1599048e0ae810d001217bc16a881f0f9e048c41c826d00b200a448a86a703fe006c600837f070219040c94163800a056a0a9c26d1be23692086c00502b618040bb830102ba002400281530f8e041c0988061028609b408641538602003c0ae8183019a057c0a980b3032200f42ea826d0491054e2ff81930c0205dc180815d001200140a940cd801203320afc0050121057600282ff02b71fcc0aac0011e5101e62f786050d06000403c414b8bd6407c2e887ca824f018c051405f8602017a090c80101cf000c0cc405f816a000402f80e705aa004c05980090542299464f883b003617f44ae41098bba18aa07ac03d0f15039e532800101ce3c82079cbfb1bf2064c649801e81cf0b5405a405f81ce017c05a40e7800202d40c180e7016a0a8407e8a65016a0a842f785fd0cbe19fc16a8c9f01ea03cc4b480b281eb022403c40f390520a8464f85ef0bfa1bf4311865f0d5619fc0a781851c060ddc56640e7816a299483682a1012d036e24180d6816b0bf453288011afa00c405a84a508ba018205aca651afa00c424188010157205c2fe89ad0e3602c204dc81702963adc01840898f9e062c3d04079855204fc14987a080cf001403c87ee80bf0a84083402180421fec02f846d003d017e01087fb0c06041c3e38fe50de217ac37f86df015209b402f8d6900c1017e170817702e632ec0c9402185c2019c02f87c7011605dc291880308260082033c5eb05c21f1c301881701120c4c30286a10d1e1c6c00080f300d61fc409085f5052e119c05b405f8f8e0b840458177029200863e382e1011605dc2f586030c0a1a3c010848314da0dfc04d856500be3c3466d877280bf12a4255805f00ce261c3f88d2901ea064a04dc5eb016a041a010c2e1011617ac0838603013500363e382e10116041c301800d090600846be86150c32159412e803102ba039c0844021801a120c3e382e10116148c4018021157e13b40b283088043)) (q (ReplayFast.packedGroup 6 0x2c001813f015e1e72006c26d0006002c33a862304522b3401c83e11f25002605280190006002c532815b001a00240098893102e03840c684130bde3c343cb400d803203f40ad8007001a003c1bf8d5b0c46006c083400f801a056c0058a650186180402c86bb08262b1c2388105002e003a00dc00300163b1458b40198006002c5328607003221143f985f30826124c2f7870d14da15941bf8c27008e05aa00cc00b14ca030c1898b7b21be17bc3b98457002f002c02a847500c1000e0058a65005a008c00180e10c0202cc2f58001022e1bfc0878ad3006d000e01680250166000c17f830105fa02441a48017161600ac03080b3069200942f583e70031005e01680230bfa02fc00ac4571159000e0018015006602a200ac3050152000e011800314f6009405980170076005400f87690121005600a80230016299415190530a7226641958b071545005e0168025004602cc2f5800b13da1c2c00b86a706921da471383a1003e064c1bf801a8077009405981931c4e0d24048402d807e0bfc18080410002002c0168043007500f601e80a4808702cc0128dff0692014436482d514b61f3a020c2fd007f008c01f8027860a009a01fc00b000204b40168023016617ac0058a65030203f4061800f02b6027c01dc18f20b900de22b81471ace22b201aca6502ad00ce0118026804b0344005402195d2064a00ac0210602008c05985eb0016000402a8025060a11d400a4025801600841808023000226645328a7b01660a840c080fd018601843078fe50e3500860598023004e03f42fe800b06b200840ad82ff014a00040168191004a063c2f586f90cfe10ac214809906820424154402d8046002c5328117016617ac04d4025801629940118027018603f4249841306b200840ad82ff014a000408b80b3001e06442fe80250bd6164c38086fd02021c3409e8331062e19d419f83c10efa2454114854b070600ec06a4021801629940118027018603f400082e1133200b40108b7b001d00b6000802305c20cac4cc800b14ca009c061802d0906061c5f1805a805b002c00080231332009c07e8a65022e0654011802701fa17f47f280b2804f002c02a813f00060bf405687c10f4e012c013810a8057008c3f780b30322019c40b4027801629943d98b7b0ec500360038009000a00343f9402380aa002c35a80068043104c40b87f30ee61fc424981128037063c532803520ce03ba00cc00b14ca17f422b804d19c100560058a65002a200a00bc00b14ca13d200ac81700c21fc42a987f2801700ac029800b003217bc00b80230036005417f8a7b0c0a0b54341807d0089005600d8023002e002c00c85ef054200542a3800105aa003c07e80a5018a17f432f826d122a19fc56e881f008a07fc021805f028a013c061401b8046005c00c8185004e00840c285ef054229ec35086f100020b5407e80a9014a053c00d40278032002c00780190bde008c17f8a7b0e161ab4350871b0c0a1a3c00a80170542028405382d5000202a44cc881916c235ec0ff801f028a402c0204023802e002c00c85ef002a151c003800105aa031402186010df21aac7d983410046061403d81148047002c00c85ef002a151c000800705aa010c30086f90cfe031402282ff0032005c010c2a100be039200bc0170033048400c8005000617b400a802114f61814347813f00661f043d3908d0c8600b4565402185fa00662f6800b0062120c05585ed001603ec0158007001a1fcc05a8fa4802b005400280c7002a00648368026803303ac00ac019001600ac0108023006e00543b940378056002c00c80210046064c2f680370ad205e40ba4037806e05e440b40379d161c6c6d9803f0bfe18143478e8b0e360c4c327901f0c220dfc2e984831f1203fc08280d6804717b40c985ff0c0a1a3c745871b006e029c2b485ed0bfe3a2c38d802301420a842f6870b0d5a407c6bd85d1003e109c1a080a9225a01060a580b2806f064c3cb877b02760c4c5a280650c9e184407f837f01b500860108019032600dc2f682ff1d161c6c02f8fad1b660bfc02f8453000220aa01bc003032615a407e4021832600842b48072804300ac00c85ed03260bfc74586f100ae16b200cc0e7018d002e000800a801b0014010800d0165002e180800b05420064063402d83fe1afc00f40198056002c15081070016067400c802d13320c1c30185ef05aa20ec3e7826d05b627ac3d081930cbe1a8437f86fd01961c5433f871b0d6619ec33a8f0b1f12007c09a80370732010c09280f100da011201bc0190056002c150819d005a266418382d5107617bc30187cf13d61bfc33d8f8901fe2a040ff86a10e363c2c00f86fd0d4a064c40f8037022e01040a6864101762832020c81f00c6028c069809306fe20bc04681150dd100de30185ef0266407c347856516c207fc7fc80b3069a397a016c00b005625ec00585ef0032180c37e86750dfe1b7c016830705aa1f3c1008ac5030a08641e5801b010a0222016c00b0bde180c37f867b0d421bc400383990232064c16a872d005a07fc5fb8b61027a0c3c18387cf04da35545668e9b00e201041df8170805b180c2f786fd0cea1a843789087003e00b449a80b3060e01bc3e7402d8bde0c1c3e7801b12963fe200ccf2900170064180800b0fe5006618283070fe200ac0838d7d0c06) (q (ReplayFast.packedGroup 4 0x15a4014400f806a002a003c009000d00360058001021601740054009801600040c78e550005001e00380fc80030034003800f0c02000c0058a650002007c09b8009002a17bc0be86fd0d66188c00b889111861d94249870d06fe15946138978802f007c003859d159a0fa44394015801629944018817020e124c4bf4009801629940618009060200340078001002a02440058a65000e000c00980e10172007c00b880d0325005e0018013003e002c5328d17165e0d6c4e7845701e90056003800300260052000c00d001e001c00486010006002c532800110061fec40b8493002e041c136807703260c040888131165e315446688d9003a458c32240178016299440188170926000c0098535031a02e4486803080030034007800b14ca030c30085ef0dfa188c003800300162994000849301c221cc009910b1185000620986010bde1bf4311817d0d662b4c37c800714da0dfc0008e950fc2230c4399053004100061bf86010006002c5328565184e064c65e85490002038a007c0070006002c53287dd0f8e1f5c3f784130bde124c2f9870d14da2ba42b2837f025d0036004800f001a0292007c00300160d3c30080af01ee01ec0c280f900f20264218400d801e014c311800300160d3c0068185132201ec00f8a110325003e30086fd0bde) (ReplayFast.packedGroup 2 0x58003000200bc02a40018002001401340018006003c0098001000e0fa4029400780120242000c0090122001c01e8000800f00340084001814a000c0078013000209b40294001800e0024001800f0026002c000818f1b6e005c00a8052802f23544668bd712c500562fe800319c224542d78341030a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29761 : (runProg 6 (evenMask 217) (s29761,get4 s29761 0) p29761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 39] [57] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h60 h64 h66 h94 h96 h100 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s29761 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5380 u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1032,Z7177,Z1032,Z1032⟩,(R Z2077 u100 100),(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z363 71),(R (R Z5784 u60 60) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1224,Z7702,Z1224,Z1224⟩,(R Z2347 u125 125),Z3569⟩,⟨⟨Z602,(R Z6593 u52 52),Z602,Z602⟩,(R u126 (R u94 Z1536 94) 126),Z2590,Z3854⟩,⟨⟨(R u1 Z817 1),Z6889,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1879,Z2855,(R (R Z5019 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5464,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,Z7332,Z1088,Z1088⟩,(R u44 Z2138 44),Z3326⟩,⟨⟨Z459,(R (R Z5837 u60 60) u124 124),Z459,Z459⟩,⟨Z1288,Z7779,Z1288,Z1288⟩,Z2431,Z3672⟩,⟨⟨Z663,Z6732,Z663,Z663⟩,Z1594,Z2649,Z3885⟩,⟨⟨(R u66 Z906 66),Z6924,(R u66 Z906 66),(R u66 Z906 66)⟩,(R (R Z1945 u46 46) u54 54),Z2875,(R (R Z5100 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5545,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u7 Z1143 7),Z7469,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2228,Z3415⟩,⟨⟨Z519,(R (R Z5871 u60 60) u124 124),Z519,Z519⟩,⟨Z1358,(R Z7846 u52 52),Z1358,Z1358⟩,Z2451,Z3756⟩,⟨⟨(R u7 Z722 7),Z6795,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1712,(R (R Z2716 u100 100) u124 124),(R (R Z4782 u60 60) u124 124)⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z6985,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,(R u7 Z1990 7),(R (R Z2928 u118 118) u128 128),(R (R Z5192 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5723 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,Z7587,Z1182,Z1182⟩,(R u44 (R u36 Z2257 36) 44),Z3500⟩,⟨⟨(R u44 (R u28 Z556 28) 44),Z6185,(R u44 (R u28 Z556 28) 44),(R u44 (R u28 Z556 28) 44)⟩,Z1447,(R u57 Z2509 57),Z3803⟩,⟨⟨(R u32 Z774 32),Z6851,(R u32 Z774 32),(R u32 Z774 32)⟩,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R Z2770 u118 118) u125 125),Z4914⟩,⟨⟨(R Z993 u52 52),Z7065,(R Z993 u52 52),(R Z993 u52 52)⟩,Z2030,(R u57 Z2948 57),Z5294⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z5404,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1053,Z7221,Z1053,Z1053⟩,(R Z2081 u100 100),Z3231⟩,⟨⟨(R u71 Z367 71),(R (R Z5800 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1231,Z7707,Z1231,Z1231⟩,Z2404,Z3593⟩,⟨⟨Z629,(R Z6681 u52 52),Z629,Z629⟩,(R (R u94 Z1547 94) u96 96),(R (R Z2608 u118 118) u122 122),Z3873⟩,⟨⟨Z873,Z6894,Z873,Z873⟩,Z1900,Z2859,Z5038⟩⟩,⟨⟨⟨(R u66 Z179 66),(R (R Z5471 u60 60) u124 124),(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z7375 u52 52),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3352⟩,⟨⟨(R u66 Z480 66),Z5849,(R u66 Z480 66),(R u66 Z480 66)⟩,⟨(R Z1313 u30 30),Z7790,(R Z1313 u30 30),(R Z1313 u30 30)⟩,Z2435,Z3701⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6749,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R Z1600 u96 96),Z2658,(R (R Z4305 u60 60) u124 124)⟩,⟨⟨(R Z912 u81 81),Z6935,(R Z912 u81 81),(R Z912 u81 81)⟩,Z1951,Z2888,Z5114⟩⟩,⟨⟨⟨Z288,(R (R Z5564 u60 60) u124 124),Z288,Z288⟩,⟨(R u7 Z1149 7),Z7494,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2238 u108 108) u123 123),Z3428⟩,⟨⟨Z538,Z6043,Z538,Z538⟩,Z1384,(R u44 Z2459 44),Z3763⟩,⟨⟨(R u71 Z736 71),Z6810,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u36 Z1724 36),Z2731,Z4849⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R Z7007 u52 52),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,(R u7 Z1996 7),(R u57 Z2936 57),Z5208⟩⟩,⟨⟨⟨Z334,(R (R Z5741 u60 60) u124 124),Z334,Z334⟩,⟨Z1195,Z7604,Z1195,Z1195⟩,Z2310,Z3506⟩,⟨⟨(R u44 (R u28 Z565 28) 44),Z6359,(R u44 (R u28 Z565 28) 44),(R u44 (R u28 Z565 28) 44)⟩,(R Z1471 u30 30),(R u57 Z2518 57),Z3823⟩,⟨⟨Z788,Z6857,Z788,Z788⟩,(R (R Z1817 u67 67) u97 97),Z2827,Z4931⟩,⟨⟨Z1003,Z7071,Z1003,Z1003⟩,(R u36 Z2042 36),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z5305 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R Z5413 u60 60) u124 124),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R (R Z1072 u69 69) u81 81),Z7262,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,(R u57 Z2089 57),(R Z3235 u64 64)⟩,⟨⟨Z386,(R (R Z5814 u60 60) u124 124),Z386,Z386⟩,⟨Z1235,(R Z7725 u52 52),Z1235,Z1235⟩,Z2411,Z3613⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z6713,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u32 Z1556 32),Z2632,Z3877⟩,⟨⟨Z882,(R Z6899 u52 52),Z882,Z882⟩,(R (R Z1920 u69 69) u97 97),Z2864,(R (R Z5052 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5495,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u94 Z1113 94),Z7411,(R u94 Z1113 94),(R u94 Z1113 94)⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3372⟩,⟨⟨Z485,(R (R Z5858 u60 60) u124 124),Z485,Z485⟩,⟨(R u94 Z1331 94),(R Z7801 u52 52),(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z2440,Z3719⟩,⟨⟨(R Z700 u110 110),Z6770,(R Z700 u110 110),(R Z700 u110 110)⟩,(R u32 (R u28 Z1611 28) 32),(R Z2664 u123 123),(R (R Z4581 u60 60) u124 124)⟩,⟨⟨Z940,Z6941,Z940,Z940⟩,(R (R Z1974 u110 110) u118 118),(R (R (R Z2904 u52 52) u54 54) u64 64),Z5160⟩⟩,⟨⟨⟨Z293,(R (R Z5579 u60 60) u124 124),Z293,Z293⟩,⟨(R u71 Z1165 71),Z7515,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u44 Z2243 44),Z3455⟩,⟨⟨(R Z544 u67 67),Z6067,(R Z544 u67 67),(R Z544 u67 67)⟩,(R (R Z1392 u92 92) u123 123),(R (R Z2478 u46 46) u64 64),Z3780⟩,⟨⟨(R u71 Z745 71),Z6818,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u66 Z1756 66),(R Z2743 u54 54),(R (R Z4881 u60 60) u124 124)⟩,⟨⟨Z973,(R Z7020 u52 52),Z973,Z973⟩,(R u71 Z2012 71),(R u57 Z2940 57),Z5221⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5750 u60 60) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u32 Z1200 32),(R Z7641 u52 52),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R Z2320 u46 46),Z3528⟩,⟨⟨Z577,Z6489,Z577,Z577⟩,(R u94 Z1476 94),(R (R Z2556 u81 81) u97 97),Z3827⟩,⟨⟨Z799,Z6864,Z799,Z799⟩,(R u44 (R u36 Z1823 36) 44),Z2832,Z4948⟩,⟨⟨Z1015,(R Z7126 u52 52),Z1015,Z1015⟩,Z2050,(R u57 Z3029 57),(R (R Z5325 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R (R Z5429 u60 60) u124 124),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1076,Z7298,Z1076,Z1076⟩,(R u121 Z2112 121),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z440,(R (R Z5830 u60 60) u124 124),Z440,Z440⟩,⟨(R u121 Z1265 121),Z7771,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2427,Z3620⟩,⟨⟨Z652,Z6719,Z652,Z652⟩,Z1566,Z2642,Z3881⟩,⟨⟨(R u66 Z902 66),Z6906,(R u66 Z902 66),(R u66 Z902 66)⟩,Z1924,Z2869,Z5063⟩⟩,⟨⟨⟨Z247,(R (R Z5506 u60 60) u124 124),Z247,Z247⟩,⟨(R u7 Z1132 7),Z7458,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u44 Z2198 44),Z3384⟩,⟨⟨Z503,(R (R Z5864 u60 60) u124 124),Z503,Z503⟩,⟨(R u28 Z1346 28),Z7822,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2446,Z3738⟩,⟨⟨(R u7 Z713 7),Z6786,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2699,Z4745⟩,⟨⟨Z948,Z6964,Z948,Z948⟩,(R u7 Z1981 7),Z2923,(R (R Z5181 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5585,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z7579,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u44 Z2249 44),Z3488⟩,⟨⟨Z551,Z6089,Z551,Z551⟩,(R u32 (R u28 Z1400 28) 32),(R (R Z2504 u110 110) u128 128),Z3786⟩,⟨⟨(R u71 Z751 71),Z6834,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1765,Z2761,(R (R Z4896 u60 60) u124 124)⟩,⟨⟨(R u28 Z981 28),Z7055,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u71 Z2019 71),(R u57 Z2944 57),Z5271⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5772 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1212,Z7659,Z1212,Z1212⟩,(R (R Z2342 u110 110) u125 125),Z3545⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z6515,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1487,(R (R Z2582 u52 52) u54 54),Z3833⟩,⟨⟨(R Z808 u96 96),Z6885,(R Z808 u96 96),(R Z808 u96 96)⟩,(R u36 Z1831 36),Z2850,(R (R Z4964 u60 60) u124 124)⟩,⟨⟨(R Z1020 u92 92),(R Z7150 u52 52),(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z2070,(R u57 Z3033 57),Z5370⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5388 u60 60) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,Z7193,Z1044,Z1044⟩,(R Z2078 u100 100),(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z364 71),(R (R Z5786 u60 60) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1227,(R Z7703 u52 52),Z1227,Z1227⟩,Z2401,Z3570⟩,⟨⟨Z605,Z6597,Z605,Z605⟩,(R u126 (R u94 Z1544 94) 126),Z2596,Z3861⟩,⟨⟨(R u1 Z823 1),Z6890,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1894,Z2856,(R (R Z5027 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5466,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z7351 u52 52),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2145,Z3335⟩,⟨⟨(R Z461 u2 2),(R (R Z5841 u60 60) u124 124),(R Z461 u2 2),(R Z461 u2 2)⟩,⟨(R u28 Z1290 28),(R Z7780 u52 52),(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2432,Z3674⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6733,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1595,Z2651,Z3886⟩,⟨⟨Z908,Z6925,Z908,Z908⟩,(R (R Z1948 u46 46) u54 54),Z2876,Z5101⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z5549 u60 60) u124 124),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u7 Z1145 7),(R Z7481 u52 52),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2230,Z3422⟩,⟨⟨Z525,(R (R Z5872 u60 60) u124 124),Z525,Z525⟩,Z1378,Z2452,Z3757⟩,⟨⟨(R u7 Z723 7),Z6798,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u36 Z1715 36),(R (R Z2717 u100 100) u124 124),(R (R Z4797 u60 60) u124 124)⟩,⟨⟨(R (R Z966 u67 67) u81 81),(R Z6990 u52 52),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,(R u7 Z1992 7),(R (R Z2930 u118 118) u128 128),Z5202⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5730 u60 60) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1186,Z7597,Z1186,Z1186⟩,(R u44 (R u36 Z2260 36) 44),Z3501⟩,⟨⟨(R u28 Z560 28),Z6305,(R u28 Z560 28),(R u28 Z560 28)⟩,Z1461,(R u57 Z2512 57),Z3805⟩,⟨⟨(R u32 Z777 32),(R Z6854 u52 52),(R u32 Z777 32),(R u32 Z777 32)⟩,(R (R (R Z1814 u67 67) u97 97) u100 100),(R Z2771 u125 125),(R (R Z4919 u60 60) u124 124)⟩,⟨⟨Z997,Z7068,Z997,Z997⟩,(R u36 Z2036 36),(R u121 Z2961 121),(R (R Z5296 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R Z5406 u60 60) u124 124),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1058,Z7227,Z1058,Z1058⟩,(R Z2082 u100 100),(R Z3232 u64 64)⟩,⟨⟨(R u71 Z368 71),(R (R Z5805 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1232 u96 96),(R Z7710 u52 52),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2405,Z3594⟩,⟨⟨Z635,(R Z6683 u52 52),Z635,Z635⟩,Z1553,(R (R Z2611 u118 118) u122 122),Z3874⟩,⟨⟨Z875,Z6895,Z875,Z875⟩,Z1905,Z2860,(R (R Z5040 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u66 Z181 66),(R (R Z5479 u60 60) u124 124),(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1103,(R Z7381 u52 52),Z1103,Z1103⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3353⟩,⟨⟨(R u66 Z481 66),(R (R Z5850 u60 60) u124 124),(R u66 Z481 66),(R u66 Z481 66)⟩,⟨(R u94 Z1319 94),(R Z7794 u52 52),(R u94 Z1319 94),(R u94 Z1319 94)⟩,Z2437,Z3710⟩,⟨⟨Z679,Z6755,Z679,Z679⟩,(R Z1601 u96 96),(R Z2660 u123 123),(R (R Z4307 u60 60) u124 124)⟩,⟨⟨Z917,Z6937,Z917,Z917⟩,Z1954,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z5146 u60 60) u124 124)⟩⟩,⟨⟨⟨Z289,Z5565,Z289,Z289⟩,⟨(R u71 Z1158 71),(R Z7499 u52 52),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2239 u108 108) u123 123),Z3430⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z6047,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,(R (R Z1389 u92 92) u123 123),(R u44 Z2461 44),Z3775⟩,⟨⟨(R u71 Z739 71),Z6811,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u36 Z1726 36),Z2735,(R (R Z4857 u60 60) u124 124)⟩,⟨⟨Z970,Z7008,Z970,Z970⟩,(R u7 Z1997 7),(R u57 Z2937 57),Z5216⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5744,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u32 Z1196 32),Z7605,(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R Z2316 u46 46),Z3509⟩,⟨⟨(R u44 (R u28 Z566 28) 44),Z6381,(R u44 (R u28 Z566 28) 44),(R u44 (R u28 Z566 28) 44)⟩,(R Z1472 u30 30),(R u121 Z2535 121),Z3824⟩,⟨⟨Z791,Z6858,Z791,Z791⟩,(R u36 Z1819 36),Z2828,(R (R Z4935 u60 60) u124 124)⟩,⟨⟨Z1006,Z7073,Z1006,Z1006⟩,Z2044,(R u62 (R u57 Z2970 57) 62),(R (R Z5308 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z5414,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R Z1073 u69 69),Z7293,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u57 Z2095 57),Z3257⟩,⟨⟨(R u1 Z389 1),(R (R Z5816 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z7730 u52 52),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2413,Z3614⟩,⟨⟨(R Z649 u69 69),Z6715,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u32 Z1557 32),(R Z2634 u52 52),Z3878⟩,⟨⟨(R Z885 u2 2),Z6900,(R Z885 u2 2),(R Z885 u2 2)⟩,(R Z1921 u69 69),Z2865,(R (R Z5054 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5497 u60 60) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u94 Z1116 94),Z7441,(R u94 Z1116 94),(R u94 Z1116 94)⟩,Z2189,Z3373⟩,⟨⟨(R u66 Z486 66),Z5859,(R u66 Z486 66),(R u66 Z486 66)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z7806 u52 52),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,Z2441,Z3733⟩,⟨⟨Z705,Z6779,Z705,Z705⟩,(R u32 (R u28 Z1612 28) 32),(R Z2665 u123 123),(R (R Z4583 u60 60) u124 124)⟩,⟨⟨Z941,Z6952,Z941,Z941⟩,(R (R Z1975 u110 110) u118 118),Z2910,(R (R Z5163 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5582 u60 60) u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1167 71),(R Z7520 u52 52),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u44 (R u36 Z2244 36) 44),Z3456⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z6075,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,(R Z1393 u123 123),Z2489,Z3782⟩,⟨⟨(R u71 Z746 71),Z6821,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u66 Z1757 66),(R Z2744 u54 54),Z4883⟩,⟨⟨(R u28 Z975 28),Z7038,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u71 Z2013 71),(R u57 Z2941 57),(R (R Z5233 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5752 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u32 Z1202 32),Z7652,(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2332,Z3530⟩,⟨⟨(R Z593 u92 92),Z6497,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u94 Z1478 94),Z2560,Z3828⟩,⟨⟨Z802,(R Z6867 u52 52),Z802,Z802⟩,(R u36 Z1825 36),Z2836,(R (R Z4950 u60 60) u124 124)⟩,⟨⟨(R Z1017 u92 92),Z7137,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2058,(R u57 Z3030 57),(R (R Z5338 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z5458,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1077,Z7299,Z1077,Z1077⟩,(R u121 Z2115 121),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z452,(R (R Z5833 u60 60) u124 124),Z452,Z452⟩,⟨(R u121 Z1268 121),(R Z7774 u52 52),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2428,Z3647⟩,⟨⟨Z653,Z6720,Z653,Z653⟩,Z1590,Z2643,Z3882⟩,⟨⟨Z903,Z6918,Z903,Z903⟩,Z1925,Z2872,(R (R Z5071 u60 60) u124 124)⟩⟩,⟨⟨⟨Z261,(R (R Z5508 u60 60) u124 124),Z261,Z261⟩,⟨(R u7 Z1135 7),Z7461,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2207,Z3385⟩,⟨⟨Z514,(R (R Z5866 u60 60) u124 124),Z514,Z514⟩,⟨(R u28 Z1347 28),(R Z7825 u52 52),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2448,Z3739⟩,⟨⟨(R u7 Z716 7),Z6788,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u1 Z1663 1),Z2705,(R (R Z4749 u60 60) u124 124)⟩,⟨⟨Z950,Z6965,Z950,Z950⟩,(R u7 Z1984 7),(R (R Z2925 u118 118) u128 128),(R (R Z5185 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5586 u60 60) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z7581,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u44 (R u36 Z2251 36) 44),Z3489⟩,⟨⟨(R u28 Z552 28),(R Z6095 u52 52),(R u28 Z552 28),(R u28 Z552 28)⟩,(R u32 (R u28 Z1405 28) 32),(R (R Z2505 u108 108) u128 128),Z3787⟩,⟨⟨Z758,(R Z6837 u52 52),Z758,Z758⟩,(R u36 Z1773 36),(R (R Z2766 u118 118) u125 125),(R (R Z4899 u60 60) u124 124)⟩,⟨⟨Z982,Z7059,Z982,Z982⟩,(R u71 Z2021 71),(R u57 Z2945 57),(R (R Z5275 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5777 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1215,(R Z7665 u52 52),Z1215,Z1215⟩,(R (R Z2344 u110 110) u125 125),Z3546⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z6521,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,(R Z1499 u125 125),(R Z2585 u54 54),Z3837⟩,⟨⟨(R Z809 u96 96),Z6886,(R Z809 u96 96),(R Z809 u96 96)⟩,(R u44 (R u36 Z1833 36) 44),Z2852,(R (R Z4977 u60 60) u124 124)⟩,⟨⟨(R Z1021 u92 92),(R Z7156 u52 52),(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2071,(R u57 Z3034 57),(R (R Z5371 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5395 u60 60) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1046,Z7203,Z1046,Z1046⟩,(R Z2079 u100 100),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u71 Z365 71),(R (R Z5788 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1229 u96 96),Z7704,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2402,Z3589⟩,⟨⟨Z609,(R Z6623 u52 52),Z609,Z609⟩,(R u126 (R u94 Z1545 94) 126),Z2602,Z3866⟩,⟨⟨Z864,Z6892,Z864,Z864⟩,Z1895,Z2857,(R (R Z5034 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5468,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z7362,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u44 Z2151 44),Z3341⟩,⟨⟨(R u66 Z477 66),(R (R Z5845 u60 60) u124 124),(R u66 Z477 66),(R u66 Z477 66)⟩,⟨(R u28 Z1291 28),Z7781,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2433,Z3675⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6739,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1597,Z2652,(R (R Z4183 u60 60) u124 124)⟩,⟨⟨(R u66 Z909 66),Z6932,(R u66 Z909 66),(R u66 Z909 66)⟩,(R (R Z1949 u46 46) u54 54),Z2877,Z5111⟩⟩,⟨⟨⟨(R u66 Z286 66),(R (R Z5557 u60 60) u124 124),(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R u7 Z1146 7),(R Z7486 u52 52),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2233,Z3425⟩,⟨⟨Z526,Z6029,Z526,Z526⟩,Z1379,Z2453,Z3759⟩,⟨⟨(R u7 Z725 7),Z6799,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1720,(R (R Z2718 u100 100) u124 124),(R (R Z4811 u60 60) u124 124)⟩,⟨⟨(R (R Z967 u67 67) u81 81),Z7001,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,(R u7 Z1993 7),(R u57 Z2933 57),Z5204⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5734,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u32 Z1191 32),Z7599,(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2295,Z3503⟩,⟨⟨(R u44 (R u28 Z562 28) 44),Z6307,(R u44 (R u28 Z562 28) 44),(R u44 (R u28 Z562 28) 44)⟩,(R Z1469 u30 30),(R u57 Z2515 57),Z3806⟩,⟨⟨Z780,Z6855,Z780,Z780⟩,(R (R (R Z1815 u67 67) u97 97) u100 100),Z2825,Z4926⟩,⟨⟨Z1000,Z7069,Z1000,Z1000⟩,Z2038,(R u121 Z2962 121),(R (R Z5301 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z5408,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1064,Z7258,Z1064,Z1064⟩,Z2083,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z369 71),(R (R Z5809 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1233 u96 96),Z7713,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2407,Z3595⟩,⟨⟨Z641,(R Z6701 u52 52),Z641,Z641⟩,(R u32 Z1554 32),(R (R Z2612 u118 118) u122 122),Z3875⟩,⟨⟨Z877,Z6896,Z877,Z877⟩,Z1911,Z2862,(R (R Z5045 u60 60) u124 124)⟩⟩,⟨⟨⟨Z184,(R (R Z5486 u60 60) u124 124),Z184,Z184⟩,⟨(R u94 Z1104 94),Z7398,(R u94 Z1104 94),(R u94 Z1104 94)⟩,(R (R Z2186 u108 108) u122 122),Z3355⟩,⟨⟨Z482,(R (R Z5852 u60 60) u124 124),Z482,Z482⟩,⟨(R u94 Z1320 94),(R Z7796 u52 52),(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z2438,Z3713⟩,⟨⟨(R u94 Z692 94),Z6764,(R u94 Z692 94),(R u94 Z692 94)⟩,(R Z1602 u96 96),(R Z2661 u123 123),(R (R Z4361 u60 60) u124 124)⟩,⟨⟨Z926,Z6938,Z926,Z926⟩,(R (R Z1971 u110 110) u118 118),(R (R (R Z2900 u52 52) u54 54) u64 64),Z5150⟩⟩,⟨⟨⟨(R u66 Z291 66),(R (R Z5570 u60 60) u124 124),(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R u71 Z1161 71),(R Z7510 u52 52),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2240 u108 108) u123 123),Z3451⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z6057,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,(R (R Z1390 u92 92) u123 123),Z2463,Z3776⟩,⟨⟨(R u71 Z740 71),Z6813,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1729,(R Z2740 u54 54),(R (R Z4866 u60 60) u124 124)⟩,⟨⟨Z971,(R Z7014 u52 52),Z971,Z971⟩,(R u71 Z2007 71),(R u57 Z2938 57),Z5218⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5745 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u32 Z1197 32),Z7607,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R Z2318 u46 46),Z3519⟩,⟨⟨Z573,(R Z6395 u52 52),Z573,Z573⟩,(R u94 Z1474 94),(R u121 Z2538 121),Z3825⟩,⟨⟨Z795,(R Z6861 u52 52),Z795,Z795⟩,(R u44 (R u36 Z1820 36) 44),Z2829,Z4941⟩,⟨⟨Z1009,Z7074,Z1009,Z1009⟩,(R u36 Z2047 36),(R u62 (R u57 Z2971 57) 62),(R (R Z5310 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R (R Z5415 u60 60) u124 124),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R (R Z1074 u69 69) u81 81),Z7294,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,(R u57 Z2099 57),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R Z5821 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z7732 u52 52),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2423,Z3615⟩,⟨⟨(R (R Z650 u69 69) u73 73),Z6716,(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,(R u32 Z1560 32),(R Z2635 u52 52),Z3879⟩,⟨⟨(R Z887 u2 2),Z6903,(R Z887 u2 2),(R Z887 u2 2)⟩,(R (R Z1922 u69 69) u97 97),Z2866,Z5055⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5501 u60 60) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1125 u118 118),(R Z7442 u52 52),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u44 Z2194 44),Z3375⟩,⟨⟨(R Z489 u73 73),(R (R Z5860 u60 60) u124 124),(R Z489 u73 73),(R Z489 u73 73)⟩,⟨Z1341,(R Z7810 u52 52),Z1341,Z1341⟩,Z2443,Z3735⟩,⟨⟨(R u7 Z707 7),Z6784,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u32 Z1614 32),Z2693,(R (R Z4721 u60 60) u124 124)⟩,⟨⟨Z942,(R Z6957 u52 52),Z942,Z942⟩,(R (R Z1976 u110 110) u118 118),Z2911,(R (R Z5170 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5583,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),Z7531,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u44 Z2246 44),Z3458⟩,⟨⟨Z546,Z6081,Z546,Z546⟩,(R u32 (R u28 Z1395 28) 32),(R (R (R Z2501 u108 108) u110 110) u128 128),Z3783⟩,⟨⟨(R u71 Z748 71),Z6831,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u66 Z1758 66),Z2757,(R (R Z4887 u60 60) u124 124)⟩,⟨⟨Z976,Z7044,Z976,Z976⟩,(R u71 Z2016 71),(R u57 Z2942 57),Z5234⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5759 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1205,Z7655,Z1205,Z1205⟩,Z2334,Z3531⟩,⟨⟨(R Z594 u108 108),Z6509,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u94 Z1481 94),Z2570,Z3829⟩,⟨⟨(R Z805 u96 96),(R Z6876 u52 52),(R Z805 u96 96),(R Z805 u96 96)⟩,(R u44 (R u36 Z1827 36) 44),Z2839,Z4955⟩,⟨⟨(R Z1018 u92 92),(R Z7143 u52 52),(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z2059,(R u57 Z3031 57),Z5367⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z5460,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨Z1079,Z7300,Z1079,Z1079⟩,(R u121 Z2121 121),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z453,(R (R Z5835 u60 60) u124 124),Z453,Z453⟩,⟨(R u121 Z1274 121),Z7775,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2429,Z3663⟩,⟨⟨Z654,Z6724,Z654,Z654⟩,Z1591,Z2645,Z3883⟩,⟨⟨(R u66 Z904 66),Z6919,(R u66 Z904 66),(R u66 Z904 66)⟩,Z1931,Z2873,(R (R Z5086 u60 60) u124 124)⟩⟩,⟨⟨⟨Z267,(R (R Z5540 u60 60) u124 124),Z267,Z267⟩,⟨(R u7 Z1139 7),Z7463,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2215,Z3386⟩,⟨⟨Z515,(R (R Z5868 u60 60) u124 124),Z515,Z515⟩,⟨(R u28 Z1348 28),Z7831,(R u28 Z1348 28),(R u28 Z1348 28)⟩,Z2449,Z3741⟩,⟨⟨(R u7 Z719 7),Z6793,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u1 Z1668 1),(R (R Z2713 u100 100) u124 124),Z4761⟩,⟨⟨Z952,Z6975,Z952,Z952⟩,(R u7 Z1986 7),(R (R Z2926 u118 118) u128 128),(R (R Z5188 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5713,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z7582,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u44 (R u36 Z2253 36) 44),Z3491⟩,⟨⟨(R u28 Z554 28),Z6097,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u32 (R u28 Z1406 28) 32),(R (R (R Z2506 u108 108) u110 110) u128 128),Z3789⟩,⟨⟨(R u32 Z770 32),Z6848,(R u32 Z770 32),(R u32 Z770 32)⟩,Z1791,(R (R Z2767 u118 118) u125 125),(R (R Z4901 u60 60) u124 124)⟩,⟨⟨(R u28 Z984 28),Z7060,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u71 Z2022 71),(R u57 Z2946 57),(R (R Z5283 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5779,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1220,Z7681,Z1220,Z1220⟩,(R (R Z2345 u110 110) u125 125),Z3547⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z6525 u52 52),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,(R u126 (R u94 Z1533 94) 126),(R (R Z2586 u52 52) u54 54),Z3839⟩,⟨⟨(R Z810 u96 96),Z6887,(R Z810 u96 96),(R Z810 u96 96)⟩,(R u44 (R u36 Z1836 36) 44),Z2853,Z4978⟩,⟨⟨(R Z1022 u92 92),Z7164,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2072,(R u62 (R u57 Z3125 57) 62),Z5375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z5401 u60 60) u124 124),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1049,Z7204,Z1049,Z1049⟩,Z2080,Z3211⟩,⟨⟨(R u71 Z366 71),(R (R Z5794 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1230 u96 96),Z7705,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2403,Z3591⟩,⟨⟨Z615,Z6653,Z615,Z615⟩,(R u126 (R u94 Z1546 94) 126),(R (R Z2607 u118 118) u122 122),Z3868⟩,⟨⟨Z868,Z6893,Z868,Z868⟩,Z1899,Z2858,Z5036⟩⟩,⟨⟨⟨(R Z162 u2 2),Z5469,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z7368 u52 52),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R Z2161 u46 46),Z3351⟩,⟨⟨Z479,(R (R Z5848 u60 60) u124 124),Z479,Z479⟩,⟨(R u28 Z1302 28),(R Z7789 u52 52),(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2434,Z3677⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6746 u52 52),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1598,Z2655,Z4187⟩,⟨⟨(R u66 Z910 66),Z6933,(R u66 Z910 66),(R u66 Z910 66)⟩,(R (R Z1950 u46 46) u54 54),Z2878,(R (R Z5113 u60 60) u124 124)⟩⟩,⟨⟨⟨Z287,Z5562,Z287,Z287⟩,⟨(R u7 Z1148 7),Z7490,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2236 u108 108) u123 123),Z3427⟩,⟨⟨Z529,Z6031,Z529,Z529⟩,Z1381,Z2454,Z3762⟩,⟨⟨(R u71 Z733 71),Z6807,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u36 Z1723 36),Z2719,(R (R Z4824 u60 60) u124 124)⟩,⟨⟨(R Z968 u67 67),Z7004,(R Z968 u67 67),(R Z968 u67 67)⟩,(R u7 Z1995 7),(R u57 Z2935 57),(R (R Z5206 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5736 u60 60) u124 124),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u32 Z1193 32),(R Z7603 u52 52),(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2308,Z3505⟩,⟨⟨(R u28 Z563 28),(R Z6341 u52 52),(R u28 Z563 28),(R u28 Z563 28)⟩,(R Z1470 u30 30),(R u57 Z2516 57),Z3809⟩,⟨⟨Z785,Z6856,Z785,Z785⟩,(R (R Z1816 u67 67) u100 100),Z2826,Z4927⟩,⟨⟨Z1002,Z7070,Z1002,Z1002⟩,(R u36 Z2041 36),(R u121 Z2963 121),Z5303⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R Z5410 u60 60) u124 124),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R (R Z1070 u69 69) u81 81),Z7259,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,(R u57 Z2086 57),(R Z3234 u64 64)⟩,⟨⟨(R u71 Z370 71),(R (R Z5812 u60 60) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1234 u96 96),Z7715,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2409,Z3596⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z6709 u52 52),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R u32 Z1555 32),Z2613,Z3876⟩,⟨⟨Z879,Z6898,Z879,Z879⟩,(R (R Z1919 u69 69) u97 97),Z2863,(R (R Z5049 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),(R (R Z5492 u60 60) u124 124),(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z1105,Z7410,Z1105,Z1105⟩,(R (R Z2187 u110 110) u122 122),Z3357⟩,⟨⟨(R u66 Z484 66),(R (R Z5855 u60 60) u124 124),(R u66 Z484 66),(R u66 Z484 66)⟩,⟨Z1322,Z7798,Z1322,Z1322⟩,Z2439,Z3716⟩,⟨⟨(R u94 Z695 94),Z6768,(R u94 Z695 94),(R u94 Z695 94)⟩,(R Z1603 u96 96),(R Z2663 u123 123),(R (R Z4363 u60 60) u124 124)⟩,⟨⟨Z938,Z6939,Z938,Z938⟩,(R Z1973 u118 118),(R (R Z2902 u54 54) u64 64),(R (R Z5155 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u66 Z292 66),(R (R Z5575 u60 60) u124 124),(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u71 Z1163 71),Z7514,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2241 u123 123),Z3454⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z6059,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,(R (R Z1391 u92 92) u123 123),(R u44 Z2472 44),Z3778⟩,⟨⟨(R u71 Z742 71),(R Z6816 u52 52),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1755,(R Z2741 u54 54),(R (R Z4874 u60 60) u124 124)⟩,⟨⟨(R u28 Z972 28),Z7019,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u71 Z2010 71),(R u57 Z2939 57),(R (R Z5220 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5748 u60 60) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1198,Z7613,Z1198,Z1198⟩,(R Z2319 u46 46),Z3527⟩,⟨⟨Z574,Z6457,Z574,Z574⟩,(R u94 Z1475 94),(R u121 Z2544 121),Z3826⟩,⟨⟨Z797,Z6862,Z797,Z797⟩,(R u36 Z1822 36),Z2830,Z4946⟩,⟨⟨Z1012,Z7075,Z1012,Z1012⟩,(R u36 Z2049 36),(R u62 (R u57 Z2972 57) 62),(R (R Z5312 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R Z5417 u60 60) u124 124),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R (R Z1075 u69 69) u81 81),Z7296,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,Z2105,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z398 1),(R (R Z5826 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z7769,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2426,Z3619⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z6717,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u32 Z1562 32),(R Z2637 u52 52),Z3880⟩,⟨⟨(R Z888 u2 2),Z6905,(R Z888 u2 2),(R Z888 u2 2)⟩,(R (R Z1923 u69 69) u97 97),Z2868,(R (R Z5056 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5504 u60 60) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z7453,Z1129,Z1129⟩,(R u44 Z2196 44),Z3382⟩,⟨⟨Z493,(R (R Z5862 u60 60) u124 124),Z493,Z493⟩,⟨(R u28 Z1342 28),(R Z7817 u52 52),(R u28 Z1342 28),(R u28 Z1342 28)⟩,Z2444,Z3737⟩,⟨⟨(R u7 Z710 7),Z6785,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u32 (R u28 Z1623 28) 32),Z2696,Z4733⟩,⟨⟨Z943,Z6960,Z943,Z943⟩,Z1977,Z2914,(R (R Z5176 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z5584 u60 60) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),Z7538,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u44 (R u36 Z2247 36) 44),Z3470⟩,⟨⟨(R u28 Z549 28),Z6083,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u32 (R u28 Z1399 28) 32),(R (R (R Z2503 u108 108) u110 110) u128 128),Z3784⟩,⟨⟨(R u71 Z749 71),Z6832,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1759 u97 97) u100 100),Z2758,(R (R Z4892 u60 60) u124 124)⟩,⟨⟨(R u28 Z978 28),Z7054,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u71 Z2018 71),(R u57 Z2943 57),(R (R Z5266 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5766 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1209,(R Z7658 u52 52),Z1209,Z1209⟩,Z2336,Z3534⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z6513,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,Z1485,(R (R Z2581 u52 52) u54 54),Z3830⟩,⟨⟨(R Z807 u96 96),Z6884,(R Z807 u96 96),(R Z807 u96 96)⟩,(R u44 (R u36 Z1829 36) 44),Z2848,Z4962⟩,⟨⟨Z1019,Z7144,Z1019,Z1019⟩,Z2064,(R u57 Z3032 57),Z5369⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5462 u60 60) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,Z7321,Z1082,Z1082⟩,(R (R Z2131 u73 73) u97 97),Z3319⟩,⟨⟨Z456,Z5836,Z456,Z456⟩,⟨(R (R Z1282 u73 73) u81 81),Z7777,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,Z2430,Z3671⟩,⟨⟨Z657,Z6731,Z657,Z657⟩,Z1592,Z2646,Z3884⟩,⟨⟨Z905,Z6923,Z905,Z905⟩,Z1937,Z2874,Z5088⟩⟩,⟨⟨⟨(R Z268 u2 2),Z5541,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u7 Z1141 7),(R Z7466 u52 52),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2226,Z3388⟩,⟨⟨Z518,(R (R Z5869 u60 60) u124 124),Z518,Z518⟩,⟨(R u28 Z1349 28),(R Z7832 u52 52),(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2450,Z3754⟩,⟨⟨(R u7 Z720 7),Z6794,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u1 Z1672 1),(R Z2714 u124 124),(R (R Z4766 u60 60) u124 124)⟩,⟨⟨Z961,(R Z6980 u52 52),Z961,Z961⟩,(R u7 Z1987 7),(R Z2927 u118 118),(R (R Z5190 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5715 u60 60) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1177,(R Z7586 u52 52),Z1177,Z1177⟩,(R u44 Z2255 44),Z3498⟩,⟨⟨(R u44 Z555 44),(R Z6163 u52 52),(R u44 Z555 44),(R u44 Z555 44)⟩,(R u32 (R u28 Z1411 28) 32),Z2507,Z3801⟩,⟨⟨Z771,Z6849,Z771,Z771⟩,Z1808,(R (R Z2769 u118 118) u125 125),(R (R Z4903 u60 60) u124 124)⟩,⟨⟨(R u28 Z987 28),Z7061,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u71 Z2023 71),(R u57 Z2947 57),(R (R Z5290 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z5781 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1221,Z7697,Z1221,Z1221⟩,(R (R Z2346 u110 110) u125 125),Z3566⟩,⟨⟨Z599,(R Z6527 u52 52),Z599,Z599⟩,(R u126 (R u94 Z1535 94) 126),Z2589,Z3841⟩,⟨⟨(R u1 Z814 1),Z6888,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1871,Z2854,(R (R Z5010 u60 60) u124 124)⟩,⟨⟨Z1023,(R Z7170 u52 52),Z1023,Z1023⟩,Z2076,(R u62 (R u57 Z3129 57) 62),Z5376⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29761 ok29761)
