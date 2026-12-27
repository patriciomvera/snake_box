import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s32512 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 57349) (lf 57349)) (node (lf 2617548835) (lf 8412535036313332006936) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 9150611993433217990732) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690018385) (lf 909828290133966874) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 79791760605864921497911300) (lf 3457387) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532267570048622602) (lf 1117002666804314152) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1663051) (lf 1103478676466827296) (lf 1663051) (lf 1663051)) (node (lf 843849) (lf 909828291207708714) (lf 843849) (lf 843849))) (node (node (lf 10134659219) (lf 116557561364520) (lf 10134659219) (lf 10134659219)) (node (lf 3288702993) (lf 918834384642424884) (lf 3288702993) (lf 3288702993)) (node (lf 14027448519) (lf 7453178234893030866952) (lf 14027448519) (lf 14027448519)) (lf 2007267)) (node (node (lf 828750302635262088) (lf 1008916274136809483) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953542839) (lf 8634058111277509328950) (lf 12953542839) (lf 12953542839)) (node (lf 53332287332425) (lf 882806691430170636) (lf 53332287332425) (lf 53332287332425)) (lf 3293449))) (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 29140078370853) (lf 9150539907251877609496) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 8412724223781565628506) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564941984) (lf 7674755349754201849888) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1400971) (lf 3449251) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 1026943867054456872) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314800843) (lf 101166210785318) (lf 129207314800843) (lf 129207314800843)) (node (lf 13355992209000575352874) (lf 7453376415266868084784) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 10268876947) (lf 1008900883859898412) (lf 10268876947) (lf 10268876947)) (node (lf 12282388643) (lf 954875276826345524) (lf 12282388643) (lf 12282388643)) (node (lf 6510223433) (lf 828759097586614280) (lf 6510223433) (lf 6510223433)) (lf 7986798647)) (node (node (lf 12684894363) (lf 1008922871206674443) (lf 12684894363) (lf 12684894363)) (node (lf 1581121) (lf 8043681238323460374586) (lf 1581121) (lf 1581121)) (node (lf 12765696389844703002698) (lf 720657310145576980) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227925))) (node (node (node (lf 1409359877) (lf 3244369) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 109955995041832) (lf 56628540153895) (lf 56628540153895)) (node (lf 15503777987) (lf 9150639028225121796196) (lf 15503777987) (lf 15503777987)) (node (lf 15504007363) (lf 7453367401470543560740) (lf 15504007363) (lf 15504007363))) (node (node (lf 385041) (lf 83572212170776) (lf 385041) (lf 385041)) (node (lf 6936768500368374268044) (lf 7822239236948668891180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082885) (lf 134701986283568) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 114361558040656) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268893331) (lf 900819990092513334) (lf 10268893331) (lf 10268893331)) (node (lf 12416639143) (lf 1117015860944044084) (lf 12416639143) (lf 12416639143)) (node (lf 6107586579) (lf 8191264170624869285896) (lf 6107586579) (lf 6107586579)) (lf 2007261)) (node (node (lf 2214846491) (lf 1053965467436007520) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695665) (lf 9150503900445091135552) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832853205) (lf 909808494495481876) (lf 14832853205) (lf 14832853205)) (lf 3211553))) (node (node (node (lf 11074183301) (lf 3162463) (lf 11074183301) (lf 11074183301)) (node (lf 3288670247) (lf 1008908577555300392) (lf 3288670247) (lf 3288670247)) (node (lf 48933166948361) (lf 909804098395127820) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 936849888703545382) (lf 7449927751) (lf 7449927751))) (node (node (lf 1695919) (lf 1035911486239457304) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 8265096202707324796972) (lf 16040468655) (lf 16040468655)) (node (lf 8707854109071898132620) (lf 1103496271471706186) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 909361)) (node (node (lf 48929945329673) (lf 954865384912748602) (lf 48929945329673) (lf 48929945329673)) (node (lf 1531963) (lf 8486403093894271664182) (lf 1531963) (lf 1531963)) (node (lf 12544308436063486509076) (lf 8191020978444014092300) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 17248821441)) (node (node (lf 1318945) (lf 1026904284635398168) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 9150539933640156676168) (lf 15235375299) (lf 15235375299)) (node (lf 1576312102422429726) (lf 101165136805910) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3260715)))) (node (node (node (node (lf 548869) (lf 3506491) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 8486340027006813945880) (lf 11476967587) (lf 11476967587)) (node (lf 117111747322053) (lf 8412697198885266473044) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457315920) (lf 828752502127362080) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 83572078723204) (lf 3408241) (lf 83572078723204) (lf 83572078723204)) (node (lf 102815948431523) (lf 1117004865827602472) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979623499) (lf 909815093914058784) (lf 58829979623499) (lf 58829979623499)) (node (lf 827465) (lf 7453376411968333201450) (lf 827465) (lf 827465))) (node (node (lf 10403111059) (lf 125353386082344) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 1026920777309929524) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972619) (lf 6125057697579801018376) (lf 14966972619) (lf 14966972619)) (lf 1859763)) (node (node (lf 10404224882845061103626) (lf 1035937874786959432) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953510047) (lf 8634085132875273601078) (lf 12953510047) (lf 12953510047)) (node (lf 48933972287513) (lf 101164465717260) (lf 48933972287513) (lf 48933972287513)) (lf 3244301))) (node (node (node (lf 1138823) (lf 3260743) (lf 1138823) (lf 1138823)) (node (lf 55528894341157) (lf 9150593950447406153752) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 8634103167064992415834) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 6494001601647080685604) (lf 1859683) (lf 1859683))) (node (node (lf 42334217674757) (lf 3219847) (lf 42334217674757) (lf 42334217674757)) (node (lf 1351106279510458404) (lf 1035953265466703912) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634058124478226456714) (lf 909818392448942118) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411962059) (lf 8781560002974881234992) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14295441557) (lf 100064886702132) (lf 14295441557) (lf 14295441557)) (node (lf 837769598262853778) (lf 1008922871206674484) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085573321) (lf 891813890416492552) (lf 123709085573321) (lf 123709085573321)) (lf 140754200461496)) (node (node (lf 12684894357) (lf 1117009264881107028) (lf 12684894357) (lf 12684894357)) (node (lf 175926222913568) (lf 9150485882748046737466) (lf 175926222913568) (lf 175926222913568)) (node (lf 122610379350219) (lf 828753600833699860) (lf 122610379350219) (lf 122610379350219)) (lf 3211543))) (node (node (node (lf 2483134469) (lf 3424597) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360931) (lf 126450682724392) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933166964805) (lf 1103478674856214536) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 8781559996377811468324) (lf 1876069) (lf 1876069))) (node (node (lf 385055) (lf 819738704125280280) (lf 385055) (lf 385055)) (node (lf 8707709974640019669132) (lf 9150404810258172526636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793849541) (lf 111063023394890) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 909835982286176326) (lf 1957999) (lf 1957999))) (node (node (lf 12282159251) (lf 918834388870463542) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 1117019159478976564) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916691) (lf 5682263784414951669772) (lf 14295916691) (lf 14295916691)) (lf 1810621)) (node (node (lf 6375596059) (lf 1117015862219309152) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 8634085138372831739968) (lf 4765294659) (lf 4765294659)) (node (lf 15101305037) (lf 8781343815899115896854) (lf 15101305037) (lf 15101305037)) (lf 3195173))) (node (node (node (lf 73735) (lf 3318163) (lf 73735) (lf 73735)) (node (lf 2751766537) (lf 900825483422728232) (lf 2751766537) (lf 2751766537)) (node (lf 5436416009) (lf 1103512759985618956) (lf 5436416009) (lf 5436416009)) (node (lf 131407143526599) (lf 7453376409769309945894) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473613) (lf 1116976279800709144) (lf 3288473613) (lf 3288473613)) (node (lf 1433767) (lf 8265123224305089069100) (lf 1433767) (lf 1433767)) (node (lf 5436465227) (lf 134704133767248) (lf 5436465227) (lf 5436465227)) (lf 958563)) (node (node (lf 101715094462613) (lf 1116994971498381370) (lf 101715094462613) (lf 101715094462613)) (node (lf 11585104749883086422042) (lf 8043699250522946633782) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1098995421161226388) (lf 7231844329804901122060) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227907)) (node (node (lf 10625756967207516225560) (lf 7084324427007554584600) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 46734412128323) (lf 8634085142770878251080) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025195679) (lf 909809594007109654) (lf 123710025195679) (lf 123710025195679)) (lf 3211569)))) (node (node (node (node (lf 155659) (lf 3440961) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 7822320290746845429784) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853765) (lf 8486511196778003169364) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025212113) (lf 7453250305681208459296) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 109961364447366) (lf 3359091) (lf 109961364447366) (lf 109961364447366)) (node (lf 129205167055019) (lf 1035944469373550632) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291233317385788735498) (lf 101166076616740) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 991305) (lf 8191264189316566958122) (lf 991305) (lf 991305))) (node (node (lf 14161240211) (lf 128652189450280) (lf 14161240211) (lf 14161240211)) (node (lf 12886352046) (lf 900822184887795764) (lf 12886352046) (lf 12886352046)) (node (lf 16040845519) (lf 8781388844198808289288) (lf 16040845519) (lf 16040845519)) (lf 958565)) (node (node (lf 12550660251) (lf 1117002668079775816) (lf 12550660251) (lf 12550660251)) (node (lf 12550856879) (lf 9150611981338590085174) (lf 12550856879) (lf 12550856879)) (node (lf 66526963769369) (lf 7674755338759085572108) (lf 66526963769369) (lf 66526963769369)) (lf 3162383))) (node (node (node (lf 1335435) (lf 3195211) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 9150620972045170425880) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736542807803314182) (lf 8486529217773582450784) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6913024067) (lf 828755800930730020) (lf 6913024067) (lf 6913024067))) (node (node (lf 9887797121270329483274) (lf 3441021) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 97318390292645) (lf 1117019159478976552) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 936842188833816618) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458690250) (lf 1071964475802632260) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1237015) (lf 119855827861556) (lf 1237015) (lf 1237015)) (node (lf 1387172460461588500) (lf 1117009263874179124) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123159329751244) (lf 1071957875511640072) (lf 123159329751244) (lf 123159329751244)) (lf 1007707)) (node (node (lf 14832279693) (lf 1026940571136852058) (lf 14832279693) (lf 14832279693)) (node (lf 12953526433) (lf 8412697184591615311930) (lf 12953526433) (lf 12953526433)) (node (lf 122610245001371) (lf 7453277320681902964756) (lf 122610245001371) (lf 122610245001371)) (lf 3326231))) (node (node (node (lf 4630814725) (lf 3178841) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 954863182198259752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416071) (lf 909801899774525448) (lf 5436416071) (lf 5436416071)) (node (lf 125909316706469) (lf 7453250308979743342630) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1302667) (lf 900803497686532120) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 9150449846254446313516) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 134704134553680) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411994831) (lf 8781587038866296668234) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 18143619768341) (lf 954863185889493046) (lf 18143619768341) (lf 18143619768341)) (node (lf 136902151184567) (lf 9150422830154240180278) (lf 136902151184567) (lf 136902151184567)) (node (lf 14698569923) (lf 6272559594774731063308) (lf 14698569923) (lf 14698569923)) (lf 2105567)) (node (node (lf 1319071) (lf 1117019159478976519) (lf 1319071) (lf 1319071)) (node (lf 13356277955) (lf 9150639008433912496192) (lf 13356277955) (lf 13356277955)) (node (lf 1810637) (lf 8781370837496880168982) (lf 1810637) (lf 1810637)) (lf 3227943))) (node (node (node (lf 1122439) (lf 3490145) (lf 1122439) (lf 1122439)) (node (lf 25841543503907) (lf 1053947873035026472) (lf 25841543503907) (lf 25841543503907)) (node (lf 114912455614601) (lf 1103489670777962516) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857387704486) (lf 909818390100131878) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 5435957257) (lf 100064618266664) (lf 5435957257) (lf 5435957257)) (node (lf 35737416622125) (lf 8486511174787770613804) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214727) (lf 7231754255613330292744) (lf 5302214727) (lf 5302214727)) (lf 974931)) (node (node (lf 88520954912905) (lf 1026926277485690944) (lf 88520954912905) (lf 88520954912905)) (node (lf 102816351084699) (lf 8265096208204882935862) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967005335) (lf 7453223273088327909388) (lf 14967005335) (lf 14967005335)) (lf 3416479)) (node (node (lf 12953329823) (lf 900803493190074392) (lf 12953329823) (lf 12953329823)) (node (lf 55531042086981) (lf 9150620998433449492552) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321375) (lf 8781370839695903424538) (lf 15101321375) (lf 15101321375)) (lf 3424565)))) (node (node (node (node (lf 548883) (lf 3178821) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 9150503878454858579992) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311429) (lf 8634103163766457532500) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709890896033) (lf 101165807894560) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 352267) (lf 3252619) (lf 352267) (lf 352267)) (node (lf 8633913991695816810634) (lf 1026940568519524392) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129206375243971) (lf 909817292937314340) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 909828291610361904) (lf 1925227) (lf 1925227))) (node (node (lf 46732801155093) (lf 954857684640038919) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959857203) (lf 1116998268757737524) (lf 3959857203) (lf 3959857203)) (node (lf 6510223439) (lf 8781397851398063046664) (lf 6510223439) (lf 6510223439)) (lf 2007269)) (node (node (lf 14698373275) (lf 1117004866834595916) (lf 14698373275) (lf 14698373275)) (node (lf 1532063) (lf 7379562422871689527354) (lf 1532063) (lf 1532063)) (node (lf 12691900407449987383320) (lf 7453160227091591118868) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3293455))) (node (node (node (lf 1597603) (lf 3391821) (lf 1597603) (lf 1597603)) (node (lf 125355399856260) (lf 1008900880973791272) (lf 125355399856260) (lf 125355399856260)) (node (lf 127007083520195) (lf 9150621011627589025888) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772459235) (lf 7453277329477995986980) (lf 15772459235) (lf 15772459235))) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 1026915279751774252) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495239061920104516) (lf 909823889604427824) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1071985919098699946) (lf 936859785516154954) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10256632912558071889926) (lf 136348502523956) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1396180759362289702) (lf 1117012562409111604) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6107603027) (lf 891787498916200456) (lf 6107603027) (lf 6107603027)) (lf 2105581)) (node (node (lf 990895282853200012) (lf 1117012563684425818) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 17248559265) (lf 9150611983537613340730) (lf 17248559265) (lf 17248559265)) (node (lf 999920078253801626) (lf 1071957876316946452) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277083))) (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 1053942375476805672) (lf 26940786663461) (lf 26940786663461)) (node (lf 4899528713) (lf 1103463281961631756) (lf 4899528713) (lf 4899528713)) (node (lf 1099004218327990436) (lf 7453277330577507614758) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1433735) (lf 981868290979348504) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 7822338316140471222316) (lf 7449468967) (lf 7449468967)) (node (lf 130305886822541) (lf 1103496271203270726) (lf 130305886822541) (lf 130305886822541)) (lf 16040911055)) (node (node (lf 48930482233367) (lf 1116992772206690358) (lf 48930482233367) (lf 48930482233367)) (node (lf 1116998273120780440) (lf 7527172402059630149686) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 48933972254741) (lf 7305577262904345001996) (lf 48933972254741) (lf 48933972254741)) (lf 2105569)) (node (node (lf 14966579355) (lf 774702701744554008) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 8043735289215570313288) (lf 13624729795) (lf 13624729795)) (node (lf 1576312652513886286) (lf 7453250300183650320406) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3457321))) (node (node (node (lf 1122313) (lf 3457381) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 1008916274136809512) (lf 58827831877675) (lf 58827831877675)) (node (lf 936859236700815496) (lf 909809596355919894) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 843877) (lf 7231916403891613597738) (lf 843877) (lf 843877))) (node (node (lf 1204243) (lf 109960223064104) (lf 1204243) (lf 1204243)) (node (lf 35737416605737) (lf 9150611975841031946284) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731143) (lf 666607517547266056) (lf 7449731143) (lf 7449731143)) (lf 811091)) (node (node (lf 720660063086346376) (lf 918844284475113544) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1548475) (lf 9150539923744552026166) (lf 1548475) (lf 1548475)) (node (lf 14899888278) (lf 6494019602851450667020) (lf 14899888278) (lf 14899888278)) (lf 3178761)) (node (node (lf 15100813465) (lf 1116976278525083672) (lf 15100813465) (lf 15100813465)) (node (lf 97926681115941660810297348) (lf 8634058123372137234508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967070927) (lf 7305658335394219212826) (lf 14967070927) (lf 14967070927)) (lf 3359031))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 9150404799263056248856) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 9150621000632472748108) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690018337) (lf 7453367395972985421850) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 79791760605869319544422404) (lf 3506539) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90068884532267569981440010) (lf 954875276826345512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033081294923) (lf 1103490771094913056) (lf 50033081294923) (lf 50033081294923)) (node (lf 843817) (lf 936849888971980842) (lf 843817) (lf 843817))) (node (node (lf 10403094675) (lf 119855827861544) (lf 10403094675) (lf 10403094675)) (node (lf 4362477609) (lf 954863182198259764) (lf 4362477609) (lf 4362477609)) (node (lf 14966989007) (lf 828750301493461000) (lf 14966989007) (lf 14966989007)) (lf 2007251)) (node (node (lf 1269787) (lf 1026930675263766600) (lf 1269787) (lf 1269787)) (node (lf 12953542831) (lf 9150566945342316298294) (lf 12953542831) (lf 12953542831)) (node (lf 66526963769429) (lf 891813890684928012) (lf 66526963769429) (lf 66526963769429)) (lf 3326217))) (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 9150566928849641881624) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670170696942895236) (lf 8634085152666482901082) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005126304) (lf 909815091565248544) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1663115) (lf 3506553) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 1035951066443415592) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314768067) (lf 134702523793446) (lf 129207314768067) (lf 129207314768067)) (node (lf 13355992207350703931434) (lf 7674755358550294872112) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 117108257235091) (lf 1026915282369413164) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 981896874993221684) (lf 12282388627) (lf 12282388627)) (node (lf 101553310987325458780586000) (lf 7453277314084833198088) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2039929)) (node (node (lf 10403094669) (lf 1008922874092453972) (lf 10403094669) (lf 10403094669)) (node (lf 21475369008) (lf 8265042167208377647162) (lf 21475369008) (lf 21475369008)) (node (lf 12765696389844703002650) (lf 6272631656766815633428) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3277077))) (node (node (node (lf 2483101701) (lf 3342673) (lf 2483101701) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 119852807651368) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 9150639029324633423974) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007331) (lf 7674755351953225105444) (lf 15504007331) (lf 15504007331))) (node (node (lf 647185) (lf 774702708119928856) (lf 647185) (lf 647185)) (node (lf 8707709976289488486564) (lf 8264961094718503436332) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301387) (lf 1103512762401538096) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676909) (lf 1071971072872398928) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671562903) (lf 900819985864507403) (lf 10671562903) (lf 10671562903)) (node (lf 12416639127) (lf 1035953265466703924) (lf 12416639127) (lf 12416639127)) (node (lf 1745107) (lf 8781559980984648679432) (lf 1745107) (lf 1745107)) (lf 2007229)) (node (node (lf 2214846487) (lf 1117015860944044039) (lf 2214846487) (lf 2214846487)) (node (lf 141300197630113) (lf 8634031095177303195712) (lf 141300197630113) (lf 141300197630113)) (node (lf 14832853197) (lf 8191264177221939052564) (lf 14832853197) (lf 14832853197)) (lf 3244321))) (node (node (node (lf 13221666949) (lf 3211615) (lf 13221666949) (lf 13221666949)) (node (lf 2751782921) (lf 1026922976333217832) (lf 2751782921) (lf 2751782921)) (node (lf 4899512329) (lf 1103492968776024076) (lf 4899512329) (lf 4899512329)) (node (lf 7449927719) (lf 101166210547750) (lf 7449927719) (lf 7449927719))) (node (node (lf 927837191354269830) (lf 1053925884748972056) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 11745452199) (lf 8412670155297269645356) (lf 11745452199) (lf 11745452199)) (node (lf 8707854107422429315212) (lf 936859781422514250) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449747505)) (node (node (lf 48930482233353) (lf 981886982677020730) (lf 48930482233353) (lf 48930482233353)) (node (lf 32439015923739) (lf 8633977046484216512566) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510330671253) (lf 8781316788803793485836) (lf 121510330671253) (lf 121510330671253)) (lf 3162371)) (node (node (lf 53330676293657) (lf 1035911484024356888) (lf 53330676293657) (lf 53330676293657)) (node (lf 8338874188302428700867) (lf 8265123239698251857992) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321435) (lf 1071957876451164182) (lf 15101321435) (lf 15101321435)) (lf 3309867)))) (node (node (node (node (lf 155655) (lf 3522875) (lf 155655) (lf 155655)) (node (lf 12013838499) (lf 9150422813661565763608) (lf 12013838499) (lf 12013838499)) (node (lf 125907840344261) (lf 8634058127770183745620) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457315872) (lf 7453223284083444187168) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 900803497552822404) (lf 3457393) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 129204227498147) (lf 981901273039798312) (lf 129204227498147) (lf 129204227498147)) (node (lf 99739700883462732043010058) (lf 1103478676735262756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 827433) (lf 8781541985277836836906) (lf 827433) (lf 827433))) (node (node (lf 12013723795) (lf 125353654517800) (lf 12013723795) (lf 12013723795)) (node (lf 105564995961004) (lf 1035927976698888244) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040714443) (lf 6493992579054663139336) (lf 16040714443) (lf 16040714443)) (lf 1728691)) (node (node (lf 10404368998033136959498) (lf 1117002666804314119) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1581239) (lf 9150593966940080570422) (lf 1581239) (lf 1581239)) (node (lf 66526426865689) (lf 1071957875780075532) (lf 66526426865689) (lf 66526426865689)) (lf 3260685))) (node (node (node (lf 1204359) (lf 3293511) (lf 1204359) (lf 1204359)) (node (lf 55528894275589) (lf 8486529178191163850776) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630151028807) (lf 9150612001129799385178) (lf 56630151028807) (lf 56630151028807)) (node (lf 6913040483) (lf 828753601907441700) (lf 6913040483) (lf 6913040483))) (node (node (lf 9887652990688889487364) (lf 3375485) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1351106279510458380) (lf 1053967664244621352) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8634058123378647646346) (lf 134701315194918) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962027) (lf 891820490707484740) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117108257235077) (lf 109960223064116) (lf 117108257235077) (lf 117108257235077)) (node (lf 1387172460461703204) (lf 1026937269984591924) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123709085556937) (lf 909828288926007304) (lf 123709085556937) (lf 123709085556937)) (lf 16712106168)) (node (node (lf 12684894349) (lf 1117009263874179083) (lf 12684894349) (lf 12684894349)) (node (lf 12953559225) (lf 9150503897146556252218) (lf 12953559225) (lf 12953559225)) (node (lf 121510733373595) (lf 7453232284685629177876) (lf 121510733373595) (lf 121510733373595)) (lf 3227927))) (node (node (node (lf 4630618117) (lf 3473749) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 128649974415400) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899528773) (lf 1103490769484300296) (lf 4899528773) (lf 4899528773)) (node (lf 6778560549) (lf 6494019617145101828134) (lf 6778560549) (lf 6778560549))) (node (node (lf 647199) (lf 819738704393715736) (lf 647199) (lf 647199)) (node (lf 8707709976289488437388) (lf 7379535393577343860780) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 134703731900490) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960551) (lf 8781560015069509140550) (lf 7449960551) (lf 7449960551))) (node (node (lf 12282224791) (lf 954863182198259719) (lf 12282224791) (lf 12282224791)) (node (lf 12282290327) (lf 1117021358502264884) (lf 12282290327) (lf 12282290327)) (node (lf 1794259) (lf 5903624713299868942348) (lf 1794259) (lf 1794259)) (lf 1153055660864929980)) (node (node (lf 6375596055) (lf 1035953267949748324) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 9150593972437638709312) (lf 5033730115) (lf 5033730115)) (node (lf 1843421) (lf 828750302432985110) (lf 1843421) (lf 1843421)) (lf 3227941))) (node (node (node (lf 188423) (lf 3342687) (lf 188423) (lf 188423)) (node (lf 3288670217) (lf 954868679756480552) (lf 3288670217) (lf 3288670217)) (node (lf 5973286921) (lf 1103472078591655956) (lf 5973286921) (lf 5973286921)) (node (lf 131407143526567) (lf 7674737338654227218470) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957261) (lf 94567328481320) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 8634058105779951190060) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 1103512764549021776) (lf 5436465223) (lf 5436465223)) (lf 958547)) (node (node (lf 88520954929289) (lf 900825487650652224) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550824107) (lf 8265060179407863906358) (lf 12550824107) (lf 12550824107)) (node (lf 9003002017000365523092) (lf 7453205258689818394636) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3252619)) (node (node (lf 87046201075363972919787536) (lf 8264916047727113371672) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55530505150531) (lf 9150593976835685220424) (lf 55530505150531) (lf 55530505150531)) (node (lf 1843423) (lf 8191264178321450680342) (lf 1843423) (lf 1843423)) (lf 3244337)))) (node (node (node (node (lf 286731) (lf 3473729) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 8265042148516679974936) (lf 15235080355) (lf 15235080355)) (node (lf 125907571875973) (lf 8634085149367948017748) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345490641) (lf 7453277327278972731424) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1138699) (lf 3391859) (lf 1138699) (lf 1138699)) (node (lf 129205167022243) (lf 1053958868151468072) (lf 129205167022243) (lf 129205167022243)) (node (lf 120410416455883) (lf 1103490771363348516) (lf 120410416455883) (lf 120410416455883)) (node (lf 991273) (lf 8781559999676346351658) (lf 991273) (lf 991273))) (node (node (lf 7748434236364146507923) (lf 136348502523944) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886352044) (lf 1116994970222805044) (lf 12886352044) (lf 12886352044)) (node (lf 1712209) (lf 6494001586253917896712) (lf 1712209) (lf 1712209)) (lf 958549)) (node (node (lf 14698143899) (lf 1008918476045942860) (lf 14698143899) (lf 14698143899)) (node (lf 12550856863) (lf 8634112154473037873206) (lf 12550856863) (lf 12550856863)) (node (lf 66526426767385) (lf 909804096448970764) (lf 66526426767385) (lf 66526426767385)) (lf 3211535))) (node (node (node (lf 1597579) (lf 3293515) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 9150638986443679940632) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736546106405347334) (lf 8634103170363527299168) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7181459523) (lf 7453250307880231714852) (lf 7181459523) (lf 7181459523))) (node (node (lf 9887797121270128132100) (lf 3473789) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318390292621) (lf 1117021358502264872) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 134702523875376) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986469458690218) (lf 909835988728627270) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 30238650343447) (lf 119856096297012) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 1008926169741606964) (lf 1499191) (lf 1499191)) (node (lf 123159329751240) (lf 7453367386077380771848) (lf 123159329751240) (lf 123159329751240)) (lf 1007675)) (node (node (lf 846764701211852940) (lf 1117012562409111559) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 17248559289) (lf 8634058113476532584506) (lf 17248559289) (lf 17248559289)) (node (lf 120410684874907) (lf 909828289731313684) (lf 120410684874907) (lf 120410684874907)) (lf 3162395))) (node (node (node (lf 9463472261) (lf 3227993) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 1008906378532012072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453641) (lf 1103496267042521096) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307497435301) (lf 8781415882289246978086) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1433739) (lf 954846692946640920) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 7822320301741961707564) (lf 7449485359) (lf 7449485359)) (node (lf 121510062301325) (lf 16443179096) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407411994799) (lf 1071971067906162768) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 13745439023113) (lf 981884783653765174) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297241) (lf 7822284278442500816950) (lf 136901614297241) (lf 136901614297241)) (node (lf 14698569875) (lf 6493920523659648335884) (lf 14698569875) (lf 14698569875)) (lf 1958111)) (node (node (lf 14966595743) (lf 1117019160754192486) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 7822338331533634011208) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 7453223278585886048278) (lf 1826911) (lf 1826911)) (lf 3260711))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 32438747504683) (lf 1116998268757737512) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455598217) (lf 1103490770289606676) (lf 114912455598217) (lf 114912455598217)) (node (lf 127008761233574) (lf 8191264187117543702566) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 3288604689) (lf 102263909990440) (lf 3288604689) (lf 3288604689)) (node (lf 35737416622121) (lf 8634085127377715462188) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989323) (lf 7453115184498247565320) (lf 6375989323) (lf 6375989323)) (lf 974899)) (node (node (lf 101715631349909) (lf 1035933476740448320) (lf 101715631349909) (lf 101715631349909)) (node (lf 846779546229620890) (lf 8412670160794827784246) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14161600663) (lf 828753600296828940) (lf 14161600663) (lf 14161600663)) (lf 3482023)) (node (node (lf 15100813471) (lf 1008889885857579032) (lf 15100813471) (lf 15100813471)) (node (lf 46734412128261) (lf 9150639012831959007304) (lf 46734412128261) (lf 46734412128261)) (node (lf 14967070927) (lf 828752501724708890) (lf 14967070927) (lf 14967070927)) (lf 3473717)))) (node (node (node (node (lf 548899) (lf 3195205) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 8265096191712208519192) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 9150611997831264501844) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345375905) (lf 1071957877122252832) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 614411) (lf 3375481) (lf 614411) (lf 614411)) (node (lf 8633913990596238000266) (lf 1035947767908483112) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314784459) (lf 1103496268921569316) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 936849889374634032) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46732801122309) (lf 954857684640038923) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187603) (lf 954873077803057204) (lf 3557187603) (lf 3557187603)) (node (lf 53331750395977) (lf 6494019600652427411464) (lf 53331750395977) (lf 53331750395977)) (lf 2007253)) (node (node (lf 8043618172539877081226) (lf 1117004867103031372) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1499311) (lf 9150449853951027707962) (lf 1499311) (lf 1499311)) (node (lf 103972048137830297449857048) (lf 675621313871790100) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3326223))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 1026915279751708712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893181639) (lf 9150639026026098540640) (lf 13893181639) (lf 13893181639)) (node (lf 15369789635) (lf 882806693040783396) (lf 15369789635) (lf 15369789635))) (node (node (lf 13758734477) (lf 9060024331) (lf 13758734477) (lf 13758734477)) (node (lf 130304007577741) (lf 1116987273641361452) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495239061920104460) (lf 1103492971191943216) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726117) (lf 111063023157322) (lf 15906726117) (lf 15906726117))) (node (node (lf 10256632915856673923078) (lf 136348770959412) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1396180759362289686) (lf 1026943867054456884) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 5704933443) (lf 8781541966586139164680) (lf 5704933443) (lf 5704933443)) (lf 2105565)) (node (node (lf 990895282450497676) (lf 1026943869671735392) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 106115557171377) (lf 9150620990736868098106) (lf 106115557171377) (lf 106115557171377)) (node (lf 990912328639266970) (lf 7453367392674450538516) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293467))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 1116992771199516712) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852101) (lf 1103472078054785036) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003074083391570215076) (lf 882806693175001126) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695879) (lf 1008889888475185176) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 8265060173910305767468) (lf 11879702699) (lf 11879702699)) (node (lf 8707854109071898132676) (lf 134703462678598) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040911023)) (node (node (lf 48929945346057) (lf 1116992771199516683) (lf 48929945346057) (lf 48929945346057)) (node (lf 136351858475160) (lf 7822320307239519846454) (lf 136351858475160) (lf 136351858475160)) (node (lf 12544308436063486623812) (lf 7453151215494289850380) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2105537)) (node (node (lf 1302679) (lf 900803493189976088) (lf 1302679) (lf 1302679)) (node (lf 14161600707) (lf 8265096218100487585864) (lf 14161600707) (lf 14161600707)) (node (lf 12913153249393756454942) (lf 7453277321781414592534) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162411))) (node (node (node (lf 22541129293829) (lf 3506533) (lf 22541129293829) (lf 22541129293829)) (node (lf 58827831894059) (lf 1026930672914726952) (lf 58827831894059) (lf 58827831894059)) (node (lf 110514207752328) (lf 909811794976522266) (lf 110514207752328) (lf 110514207752328)) (node (lf 8121016421) (lf 7453277332776530870314) (lf 8121016421) (lf 8121016421))) (node (node (lf 1543675923) (lf 109960491499560) (lf 1543675923) (lf 1543675923)) (node (lf 3288703017) (lf 9150620983040286703660) (lf 3288703017) (lf 3288703017)) (node (lf 7449862223) (lf 828744803935240200) (lf 7449862223) (lf 7449862223)) (lf 811059)) (node (node (lf 828750302635278484) (lf 954873081225707592) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953559213) (lf 8265123229802647207990) (lf 12953559213) (lf 12953559213)) (node (lf 14094483606) (lf 828755799320117260) (lf 14094483606) (lf 14094483606)) (lf 3211529)) (node (node (lf 15101075617) (lf 7379517368183718068248) (lf 15101075617) (lf 15101075617)) (node (lf 97926681115943860034904068) (lf 9150566957436944203852) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1827023) (lf 7453232287984164061210) (lf 1827023) (lf 1827023)) (lf 3408183))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 7379535382582227583000) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 9150639015030982262860) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332689952801) (lf 7674755346455666966554) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 79791760605869320014209030) (lf 3539307) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 102816082665643) (lf 1008918473160097832) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829174317131) (lf 909815093511405600) (lf 58829174317131) (lf 58829174317131)) (node (lf 8121016361) (lf 1071957877793341482) (lf 8121016361) (lf 8121016361))) (node (node (lf 12013707411) (lf 119856096297000) (lf 12013707411) (lf 12013707411)) (node (lf 4362477585) (lf 981884780365135924) (lf 4362477585) (lf 4362477585)) (node (lf 16040730831) (lf 7453205256490795139080) (lf 16040730831) (lf 16040730831)) (lf 2007219)) (node (node (lf 50031738740763) (lf 1026930675532202056) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953542815) (lf 8412724203990356328502) (lf 12953542815) (lf 12953542815)) (node (lf 53332287332377) (lf 909828289194442764) (lf 53332287332377) (lf 53332287332377)) (lf 3178765))) (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 8486511163792654336024) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172895966150788) (lf 9150593986731289870426) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153045214564843680) (lf 8191264183819008819232) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 1053965465221333032) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 101166210834470) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407546245323) (lf 909823887658270768) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14295408787) (lf 1116987274916986924) (lf 14295408787) (lf 14295408787)) (node (lf 12550824099) (lf 1008918473160097844) (lf 12550824099) (lf 12550824099)) (node (lf 114912858317001) (lf 7674638242969750470664) (lf 114912858317001) (lf 114912858317001)) (lf 1693419988264583256)) (node (node (lf 12684845205) (lf 1026937272601968724) (lf 12684845205) (lf 12684845205)) (node (lf 21475368992) (lf 8412616119798322495546) (lf 21475368992) (lf 21475368992)) (node (lf 12765696389844702937114) (lf 6493992585651732906004) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3326229))) (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 123151745187880) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 1103458883646619656) (lf 1646665) (lf 1646665)) (node (lf 15772442819) (lf 909817290588504100) (lf 15772442819) (lf 15772442819))) (node (node (lf 385035) (lf 83571943833624) (lf 385035) (lf 385035)) (node (lf 8707655931444491223180) (lf 8412535047308448284716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323595) (lf 134703329247300) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906480301) (lf 130854232637528) (lf 15906480301) (lf 15906480301))) (node (node (lf 12282175639) (lf 918834384642424839) (lf 12282175639) (lf 12282175639)) (node (lf 101717107859607) (lf 1053967664244621364) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698586323) (lf 936823495189987336) (lf 14698586323) (lf 14698586323)) (lf 1941725)) (node (node (lf 6375612447) (lf 1117015861950873696) (lf 6375612447) (lf 6375612447)) (node (lf 9445602263833815416992) (lf 9150539929242110165056) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1810651) (lf 8781559987581718446100) (lf 1810651) (lf 1810651)) (lf 3277089))) (node (node (node (lf 13221798021) (lf 3244383) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 1053944574500093992) (lf 26940786647049) (lf 26940786647049)) (node (lf 5973352521) (lf 909804098797781004) (lf 5973352521) (lf 5973352521)) (node (lf 6912794663) (lf 999900283486847014) (lf 6912794663) (lf 6912794663))) (node (node (lf 1140957193) (lf 1053925885017407512) (lf 1140957193) (lf 1140957193)) (node (lf 1433771) (lf 8634031084182186917932) (lf 1433771) (lf 1433771)) (node (lf 8707854109071898083468) (lf 134703731114058) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 663601)) (node (node (lf 88520954929301) (lf 1008908580441292858) (lf 88520954929301) (lf 88520954929301)) (node (lf 1414197357163462698) (lf 9150485880549023481910) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1098999269653364932) (lf 7453160222693544607756) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3187075)) (node (node (lf 10625612834976808763408) (lf 1053925882802274328) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1613893) (lf 8634058121173113978952) (lf 1613893) (lf 1613893)) (node (lf 123710025195727) (lf 7453367393773962166294) (lf 123710025195727) (lf 123710025195727)) (lf 3457325)))) (node (node (node (node (lf 286727) (lf 3350935) (lf 286727) (lf 286727)) (node (lf 15235063971) (lf 8633941001194523066392) (lf 15235063971) (lf 15235063971)) (node (lf 112713432342661) (lf 9150566961834990714964) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457250336) (lf 828753601639006240) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 109960357789828) (lf 3482023) (lf 109960357789828) (lf 109960357789828)) (node (lf 129205167038635) (lf 1008922871206674472) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291179273090748661770) (lf 792723702625468452) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121000009) (lf 7674755355251759988778) (lf 8121000009) (lf 8121000009))) (node (node (lf 14161207443) (lf 126452897726504) (lf 14161207443) (lf 14161207443)) (node (lf 11879694508) (lf 1053942375476805684) (lf 11879694508) (lf 11879694508)) (node (lf 14966972615) (lf 828752500516749320) (lf 14966972615) (lf 14966972615)) (lf 134155586912434)) (node (node (lf 85232590957989897410068490) (lf 1117002667811340360) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581231) (lf 8486529194683838267446) (lf 1581231) (lf 1581231)) (node (lf 66526963769417) (lf 7453367388276404027404) (lf 66526963769417) (lf 66526963769417)) (lf 3293453))) (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 8634103130781108699160) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027628456416746422278) (lf 9150621008329054142554) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7181475939) (lf 7453232293481722200100) (lf 7181475939) (lf 7181475939))) (node (node (lf 9887797105876965343236) (lf 3391869) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1351104630041640972) (lf 1117018059967332392) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634058124478159274122) (lf 909820591069544490) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411765419) (lf 909834889216999492) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14295408773) (lf 116557292929076) (lf 14295408773) (lf 14295408773)) (node (lf 1387172460461703188) (lf 1035944469373550644) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1008921229322191048) (lf 936849886690279432) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 140754200461496)) (node (node (lf 14832377997) (lf 1117009265149542484) (lf 14832377997) (lf 14832377997)) (node (lf 12953559217) (lf 8265096210403906191418) (lf 12953559217) (lf 12953559217)) (node (lf 122610245066955) (lf 6494019607249497178132) (lf 122610245066955) (lf 122610245066955)) (lf 3277079))) (node (node (node (lf 2483200005) (lf 3490133) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 136347495333928) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 909801899371872264) (lf 40136939708425) (lf 40136939708425)) (node (lf 13134604253569890156580) (lf 828755801064947750) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 647215) (lf 864774700667502616) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 9150422824656682041388) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 111063023444042) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449927759) (lf 936857580050448454) (lf 7449927759) (lf 7449927759))) (node (node (lf 6715326495144419672198) (lf 954863185621057590) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 828762948696850582) (lf 7527109351664846848054) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1728707) (lf 6051198665889813790732) (lf 1728707) (lf 1728707)) (lf 17248936159)) (node (node (lf 10805829787) (lf 1053967666459263076) (lf 10805829787) (lf 10805829787)) (node (lf 5570601027) (lf 9150611986836148224064) (lf 5570601027) (lf 5570601027)) (node (lf 14832804045) (lf 7453205264187376533526) (lf 14832804045) (lf 14832804045)) (lf 3162407))) (node (node (node (lf 319495) (lf 3408225) (lf 319495) (lf 319495)) (node (lf 10920688686960707141640) (lf 1026926274868150312) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 114912455614661) (lf 1103478675661520916) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143297191) (lf 8781541983078813581350) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731785) (lf 9060122664) (lf 2214731785) (lf 2214731785)) (node (lf 1958063) (lf 9150566939844758159404) (lf 1958063) (lf 1958063)) (node (lf 6376005711) (lf 5460866824533992112136) (lf 6376005711) (lf 6376005711)) (lf 1007735)) (node (node (lf 101715631349911) (lf 900825487919087680) (lf 101715631349911) (lf 101715631349911)) (node (lf 12550824091) (lf 9150503894947532996662) (lf 12550824091) (lf 12550824091)) (node (lf 1098999269653250196) (lf 828752500785184780) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3260675)) (node (node (lf 10625756967207516176400) (lf 8633850929201975492632) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 46734412161093) (lf 8486529204579442917448) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321375) (lf 8781559988681230073878) (lf 15101321375) (lf 15101321375)) (lf 3375413)))) (node (node (node (node (lf 548875) (lf 3522881) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 8633977029991542095896) (lf 12013887651) (lf 12013887651)) (node (lf 125908377247941) (lf 9150593983432754987092) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025113761) (lf 909828290536620064) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 106507) (lf 3424627) (lf 106507) (lf 106507)) (node (lf 6862972516324592599178) (lf 1117009263874179112) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206509478091) (lf 909817292534661156) (lf 129206509478091) (lf 129206509478091)) (node (lf 598057) (lf 936842186887659562) (lf 598057) (lf 598057))) (node (node (lf 1220629) (lf 136348770959400) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 954868679756480564) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 828753600028393480) (lf 53331750412365) (lf 53331750412365)) (lf 958517)) (node (node (lf 12550627475) (lf 1026932874555457612) (lf 12550627475) (lf 12550627475)) (node (lf 1532087) (lf 9150620988537844842550) (lf 1532087) (lf 1532087)) (node (lf 12691792317210304249880) (lf 8191264172823892541452) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3244303))) (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 900814488306286632) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027736546106338197510) (lf 9150612004428334268512) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181459491) (lf 7674611236765148987428) (lf 7181459491) (lf 7181459491))) (node (node (lf 11610988677) (lf 3506557) (lf 11610988677) (lf 11610988677)) (node (lf 95119232770189) (lf 954857684640104492) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 101166881923120) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986469458493610) (lf 936857586492899398) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 84022336846697872777953286) (lf 123154362794036) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 30239992635415) (lf 1035947767908483124) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159329734856) (lf 7453376393276635529224) (lf 123159329734856) (lf 123159329734856)) (lf 25502367860)) (node (node (lf 990879889287708812) (lf 1117012563415990362) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12953460897) (lf 9150566947541339553850) (lf 12953460897) (lf 12953460897)) (node (lf 999920078253867210) (lf 936849887495585812) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195163))) (node (node (node (lf 10000343173) (lf 3277145) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 1026920777309929512) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5973286983) (lf 134699301928968) (lf 5973286983) (lf 5973286983)) (node (lf 1099008066820260036) (lf 828759099599880230) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1695883) (lf 954846693215076376) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 8265042159511796252716) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323533) (lf 12349038680) (lf 130306155323533) (lf 130306155323533)) (lf 16040943823)) (node (node (lf 48929945346069) (lf 1008906381418037302) (lf 48929945346069) (lf 48929945346069)) (node (lf 105565532897432) (lf 8412580088802280210486) (lf 105565532897432) (lf 105565532897432)) (node (lf 1744981) (lf 828743704692031500) (lf 1744981) (lf 1744981)) (lf 17181819102)) (node (node (lf 10671579287) (lf 1117021359509012586) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 8265060189303468556360) (lf 14161584323) (lf 14161584323)) (node (lf 53332690034767) (lf 828753600967917590) (lf 53332690034767) (lf 53332690034767)) (lf 3309863))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (node (lf 32438613270563) (lf 954873077803057192) (lf 32438613270563) (lf 32438613270563)) (node (lf 114362699792580) (lf 1103492969312894996) (lf 114362699792580) (lf 114362699792580)) (node (lf 130857387475110) (lf 8781559997477323096102) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 5436088337) (lf 105562176487464) (lf 5436088337) (lf 5436088337)) (node (lf 3288719401) (lf 9150593961442522431532) (lf 3288719401) (lf 3288719401)) (node (lf 7449731147) (lf 828743704423596040) (lf 7449731147) (lf 7449731147)) (lf 1007699)) (node (node (lf 101715094446217) (lf 1116998269764829248) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559227) (lf 8486457137089800208438) (lf 12953559227) (lf 12953559227)) (node (lf 14966907031) (lf 7305658327697637818380) (lf 14966907031) (lf 14966907031)) (lf 3514795)) (node (node (lf 123708011454623) (lf 1026904284635496472) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926090784102505085681668) (lf 8265096220299510841420) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1827035) (lf 7453223280784909303834) (lf 1827035) (lf 1827035)) (lf 3506485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29139809902627) (lf 8412670144302153367576) (lf 29139809902627) (lf 29139809902627)) (node (lf 8412670172896167502018) (lf 9150621005030519259220) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214564942032) (lf 7453367399271520305184) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1155211) (lf 3408249) (lf 1155211) (lf 1155211)) (node (lf 8633913991695749628042) (lf 1053962166686400552) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410416439491) (lf 134701180977188) (lf 120410416439491) (lf 120410416439491)) (node (lf 13355992209000575549514) (lf 1071957878195994672) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 10182836929063844724740) (lf 954857688331354156) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3959873587) (lf 1008916274136809524) (lf 3959873587) (lf 3959873587)) (node (lf 5436448841) (lf 828755799051681800) (lf 5436448841) (lf 5436448841)) (lf 8121147495)) (node (node (lf 10805797013) (lf 1008922871206674439) (lf 10805797013) (lf 10805797013)) (node (lf 1499295) (lf 7527172404258653405242) (lf 1499295) (lf 1499295)) (node (lf 1794139) (lf 7453178241490100633620) (lf 1794139) (lf 1794139)) (lf 3178773))) (node (node (node (lf 1089541) (lf 3490125) (lf 1089541) (lf 1089541)) (node (lf 125355869642884) (lf 1116987273641295912) (lf 125355869642884) (lf 125355869642884)) (node (lf 127007486189767) (lf 8634112179761805312100) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369789603) (lf 909828290805055524) (lf 15369789603) (lf 15369789603))) (node (node (lf 918828891447050372) (lf 136348770959367) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915460010125) (lf 7379517379178834346028) (lf 103915460010125) (lf 103915460010125)) (node (lf 1495237412451287052) (lf 909823890007081008) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726093) (lf 999910180299456586) (lf 15906726093) (lf 15906726093))) (node (node (lf 10256632915856606773254) (lf 837769595577647158) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512780695877238806) (lf 1035951066443415604) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5704933395) (lf 7674755336560062316552) (lf 5704933395) (lf 5704933395)) (lf 2105533)) (node (node (lf 990895282853150860) (lf 1035951068926492768) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 106115557105825) (lf 9150639005135377612858) (lf 106115557105825) (lf 106115557105825)) (node (lf 999919527894007962) (lf 7453376399873705295892) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326235))) (node (node (node (lf 11074117765) (lf 3473755) (lf 11074117765) (lf 11074117765)) (node (lf 2751782949) (lf 900822184887795752) (lf 2751782949) (lf 2751782949)) (node (lf 44535120437257) (lf 1103478675124649996) (lf 44535120437257) (lf 44535120437257)) (node (lf 1099008066820014244) (lf 891813892429758502) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1433759) (lf 1008889888743620632) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 9150503889449974857772) (lf 11879702695) (lf 11879702695)) (node (lf 8117504253868195217548) (lf 1103503967784779846) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1076488969238724782)) (node (node (lf 18143619751945) (lf 1116992772475125814) (lf 18143619751945) (lf 18143619751945)) (node (lf 1116998273120780440) (lf 8043681236124437119030) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12544308436063486623764) (lf 7674512144379207122956) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17249018081)) (node (node (lf 14966579351) (lf 954846689523728408) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 8486457146985404858440) (lf 15235342531) (lf 15235342531)) (node (lf 12913153249393756454942) (lf 909828289865531414) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195179))) (node (node (node (lf 79790579942186610048679940) (lf 3359083) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90067113590792198824411146) (lf 1035937872303685672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114362699792520) (lf 909811795379175450) (lf 114362699792520) (lf 114362699792520)) (node (lf 6913040425) (lf 7674638261661448142890) (lf 6913040425) (lf 6913040425))) (node (node (lf 1812111379) (lf 112159514787880) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605713) (lf 9150638997438796218412) (lf 35737416605713) (lf 35737416605713)) (node (lf 100949364644900102929465414) (lf 7453160220494521352200) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 679987)) (node (node (lf 828746454143238280) (lf 1008916274136809479) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581245) (lf 8412697182392592056374) (lf 1581245) (lf 1581245)) (node (lf 14899789974) (lf 7453250294686092181516) (lf 14899789974) (lf 14899789974)) (lf 3227913)) (node (node (lf 123708011454617) (lf 7822239225953552613400) (lf 123708011454617) (lf 123708011454617)) (node (lf 112713432342723) (lf 9150593979034708475980) (lf 112713432342723) (lf 112713432342723)) (node (lf 1826975) (lf 7453250302382673575962) (lf 1826975) (lf 1826975)) (lf 3424567))))) (node (node (node (node (node (lf 286725) (lf 3473723) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 8412553050711841521688) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 8265123246295321624660) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332287299617) (lf 909811793030365210) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 110511187370117) (lf 3285391) (lf 110511187370117) (lf 110511187370117)) (node (lf 129204361732267) (lf 1026932871938015272) (lf 129204361732267) (lf 129204361732267)) (node (lf 50032947060803) (lf 1103492970118201376) (lf 50032947060803) (lf 50032947060803)) (node (lf 991333) (lf 7453367404769078444074) (lf 991333) (lf 991333))) (node (node (lf 14161191059) (lf 123154362794024) (lf 14161191059) (lf 14161191059)) (node (lf 91880723694654925561987088) (lf 1008906378532012084) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 13893198023) (lf 720650713075810312) (lf 13893198023) (lf 13893198023)) (lf 1859795)) (node (node (lf 50031738707987) (lf 1035937874518523976) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581243) (lf 8486511180285328752694) (lf 1581243) (lf 1581243)) (node (lf 66526426865737) (lf 936849886958714892) (lf 66526426865737) (lf 66526426865737)) (lf 3195149))) (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 29140078338053) (lf 8634085116382599184408) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412670172896167501956) (lf 8486529214475047567450) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1153045214430625952) (lf 8781559994178788212768) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 42334217707533) (lf 3187075) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055082509) (lf 1117015860944044072) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634004080183119200394) (lf 909818392046288934) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307900137643) (lf 8191264192615101841456) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10268876933) (lf 100064618266676) (lf 10268876933) (lf 10268876933)) (node (lf 12550824083) (lf 1117004865827602484) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573325) (lf 882806691161735176) (lf 123709085573325) (lf 123709085573325)) (lf 17181909236)) (node (node (lf 10805747853) (lf 1117009263874179079) (lf 10805747853) (lf 10805747853)) (node (lf 175926222913568) (lf 8633977048683239768122) (lf 175926222913568) (lf 175926222913568)) (node (lf 12765696388194831515674) (lf 7453223277486374420500) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3162391))) (node (node (node (lf 1409392645) (lf 3391829) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 125351036878888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 1103472077786349576) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772442787) (lf 8191264186018032074788) (lf 15772442787) (lf 15772442787))) (node (node (lf 385031) (lf 83572212269080) (lf 385031) (lf 385031)) (node (lf 8707709976289488486540) (lf 8633895976193365557292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 134703463465030) (lf 114912724082829) (lf 114912724082829)) (node (lf 1067481769849749676) (lf 909834882774548548) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671546515) (lf 918834384642424843) (lf 10671546515) (lf 10671546515)) (node (lf 12282388631) (lf 1117018059967332404) (lf 12282388631) (lf 12282388631)) (node (lf 14295916739) (lf 5534689831825006821388) (lf 14295916739) (lf 14295916739)) (lf 1941693)) (node (node (lf 2080595991) (lf 1117015860944044043) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 9150566950839874437184) (lf 1597507) (lf 1597507)) (node (lf 15101305045) (lf 7453178242589612261398) (lf 15101305045) (lf 15101305045)) (lf 3326241))) (node (node (node (lf 7231862348606289805445) (lf 3277151) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288670245) (lf 1116994970222805032) (lf 3288670245) (lf 3288670245)) (node (lf 48933703852041) (lf 1103496267310956556) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029808136231) (lf 1071957877524906022) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731789) (lf 1116976279532273688) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 9150539918246993887276) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 1103512764146368586) (lf 1695823) (lf 1695823)) (lf 202317522141232)) (node (node (lf 84122774184073) (lf 1116994971229945914) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414197357163462682) (lf 7822338321638029361206) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1098999269653364884) (lf 7453178237092054122508) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3195139)) (node (node (lf 10625756950164884619280) (lf 1116976278524985368) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 42336097181763) (lf 9150566955237920948296) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101321435) (lf 7674755344256643710998) (lf 15101321435) (lf 15101321435)) (lf 3178801)))) (node (node (node (node (lf 548871) (lf 3408193) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 9150449835259330035736) (lf 11476983971) (lf 11476983971)) (node (lf 125908377215173) (lf 8412724220483030745172) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401054597152) (lf 7453232291282698944544) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 900803497552822404) (lf 3539313) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 102816082649251) (lf 1026937269984591912) (lf 102816082649251) (lf 102816082649251)) (node (lf 99740291233317385855918090) (lf 134702523777060) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8120999977) (lf 909820589123387434) (lf 8120999977) (lf 8120999977))) (node (node (lf 12013756563) (lf 126453166161960) (lf 12013756563) (lf 12013756563)) (node (lf 105564995961004) (lf 1116992771199516724) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040714439) (lf 7453223270889304653832) (lf 16040714439) (lf 16040714439)) (lf 991349)) (node (node (lf 10671579283) (lf 1117002666804314123) (lf 10671579283) (lf 10671579283)) (node (lf 1581215) (lf 8634103147273783115830) (lf 1581215) (lf 1581215)) (node (lf 53332287234073) (lf 7453376395475658784780) (lf 53332287234073) (lf 53332287234073)) (lf 3326221))) (node (node (node (lf 1204363) (lf 3162443) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 9150611964845915668504) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 9150639022727563657306) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181492323) (lf 8781397866791225835556) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351106279510409228) (lf 1053968763756265512) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1679437) (lf 909820591472197674) (lf 1679437) (lf 1679437)) (node (lf 129207851638955) (lf 936856486981271620) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 954846693886673028) (lf 116557561364532) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11363716796102272647188) (lf 1053958868151468084) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 114912791199944) (lf 101164197281800) (lf 114912791199944) (lf 114912791199944)) (lf 1007723)) (node (node (lf 12684796045) (lf 1008926172627337306) (lf 12684796045) (lf 12684796045)) (node (lf 12953526449) (lf 9150539925943575281722) (lf 12953526449) (lf 12953526449)) (node (lf 122610245066907) (lf 7453250299084138692628) (lf 122610245066907) (lf 122610245066907)) (lf 3293463))) (node (node (node (lf 4630683653) (lf 3539285) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 900819985864507432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852103) (lf 1103492968507588616) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307497681093) (lf 7305676356389798494246) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 81605370723245044590002182) (lf 900803497418096664) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 8412580083304722071596) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323589) (lf 114361558278224) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943847) (lf 936859779073704010) (lf 16040943847) (lf 16040943847))) (node (node (lf 1253401) (lf 954863182198259723) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 8043618185729653817398) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728659) (lf 6124985642184786214924) (lf 1728659) (lf 1728659)) (lf 2105583)) (node (node (lf 10805829783) (lf 1117018061242564708) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 9150620994035402981440) (lf 5033746499) (lf 5033746499)) (node (lf 1810645) (lf 720658409657204758) (lf 1810645) (lf 1810645)) (lf 3211559))) (node (node (node (lf 581639) (lf 3440993) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 1035933474257109032) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 134702523645972) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857387704518) (lf 7674755353052736733222) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 3288473609) (lf 9328558120) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 8412724198492798189612) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 828739306377019400) (lf 7449747535) (lf 7449747535)) (lf 974947)) (node (node (lf 101715094462601) (lf 954868683447631936) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550758555) (lf 8043735279319965663286) (lf 12550758555) (lf 12550758555)) (node (lf 14967005383) (lf 7231862344203410636812) (lf 14967005383) (lf 14967005383)) (lf 3318163)) (node (node (lf 10805829785) (lf 9150359763266782461976) (lf 10805829785) (lf 10805829785)) (node (lf 42336097181701) (lf 9150611991234194735176) (lf 42336097181701) (lf 42336097181701)) (node (lf 15101321423) (lf 7453205266386399789082) (lf 15101321423) (lf 15101321423)) (lf 3391797)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 9150485864056349065240) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 8486529211176512684116) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345490593) (lf 936849888300892192) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 221195) (lf 3506547) (lf 221195) (lf 221195)) (node (lf 8633859947400709554314) (lf 1008926169741606952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410282221763) (lf 1103492970386636836) (lf 120410282221763) (lf 120410282221763)) (node (lf 8120770601) (lf 891813893100847152) (lf 8120770601) (lf 8120770601))) (node (node (lf 46732801122323) (lf 900814492802809900) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 981890277923356724) (lf 3691421747) (lf 3691421747)) (node (lf 5436465225) (lf 7453232278088559411208) (lf 5436465225) (lf 5436465225)) (lf 2040053)) (node (node (lf 14698111123) (lf 1035940073810214988) (lf 14698111123) (lf 14698111123)) (node (lf 1532079) (lf 9150639002936354357302) (lf 1532079) (lf 1532079)) (node (lf 12691900403601361141784) (lf 828744804740546580) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3260687))) (node (node (node (lf 1597587) (lf 3375437) (lf 1597587) (lf 1597587)) (node (lf 125355869642914) (lf 981879282806915112) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490512067) (lf 8634112177562782056544) (lf 13490512067) (lf 13490512067)) (node (lf 15504023779) (lf 828759099465662500) (lf 15504023779) (lf 15504023779))) (node (node (lf 13758472325) (lf 3539325) (lf 13758472325) (lf 13758472325)) (node (lf 130303739125901) (lf 981879282806980652) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 1103490772168654896) (lf 44535388872717) (lf 44535388872717)) (node (lf 1062978719843958954) (lf 1071965575314260038) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10256524826167014998022) (lf 123154631229492) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 65424633159703) (lf 1053962166686400564) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728595) (lf 7674737322161552801800) (lf 1728595) (lf 1728595)) (lf 2105589)) (node (node (lf 990895282853200020) (lf 1117012562409111563) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 17248559281) (lf 9150593969139103825978) (lf 17248559281) (lf 17248559281)) (node (lf 999920078253867162) (lf 101165002588180) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244315))) (node (node (node (lf 11074084997) (lf 3342681) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 1035927976698888232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 1103512759717183496) (lf 48933166964745) (lf 48933166964745)) (node (lf 1099008066820260004) (lf 7305703377987562766374) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1302663) (lf 981868290710913048) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 9150485875051465343020) (lf 7449468971) (lf 7449468971)) (node (lf 121509793800333) (lf 1103492972668338246) (lf 121509793800333) (lf 121509793800333)) (lf 16040943791)) (node (node (lf 18143619768329) (lf 1116992771199516679) (lf 18143619768329) (lf 18143619768329)) (node (lf 136352328261814) (lf 9150449851752004452406) (lf 136352328261814) (lf 136352328261814)) (node (lf 48933972369429) (lf 7231790286609372577804) (lf 48933972369429) (lf 48933972369429)) (lf 2105593)) (node (node (lf 1302683) (lf 1117021359777448042) (lf 1302683) (lf 1302683)) (node (lf 15235326147) (lf 9150503904843137646664) (lf 15235326147) (lf 15235326147)) (node (lf 53332690034719) (lf 7453232285785140805654) (lf 53332690034719) (lf 53332690034719)) (lf 3326247))) (node (node (node (lf 1630343) (lf 3424613) (lf 1630343) (lf 1630343)) (node (lf 58826892337187) (lf 981894675969933352) (lf 58826892337187) (lf 58826892337187)) (node (lf 936859236700815496) (lf 909809595953266710) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071983720075411622) (lf 828759099868315690) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5436219409) (lf 105562444922920) (lf 5436219409) (lf 5436219409)) (node (lf 4362477615) (lf 8634103141776224976940) (lf 4362477615) (lf 4362477615)) (node (lf 6375989319) (lf 7453151213295266594824) (lf 6375989319) (lf 6375989319)) (lf 1007667)) (node (node (lf 101715631349897) (lf 1116998270033264704) (lf 101715631349897) (lf 101715631349897)) (node (lf 12685107373) (lf 8634031089679745056822) (lf 12685107373) (lf 12685107373)) (node (lf 14899888326) (lf 7453232280287582666764) (lf 14899888326) (lf 14899888326)) (lf 3547567)) (node (node (lf 12953329817) (lf 1035911484024455192) (lf 12953329817) (lf 12953329817)) (node (lf 97926681079912863791333380) (lf 9150539935839179931724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967070879) (lf 828753601236353050) (lf 14967070879) (lf 14967070879)) (lf 3522869)))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 1106053) (lf 1106053)) (node (lf 29140078338083) (lf 8486457120597125791768) (lf 29140078338083) (lf 29140078338083)) (node (lf 7822338331541218279556) (lf 9150639019429028773972) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1013431976714698912) (lf 7453376406470775062560) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1269899) (lf 3424633) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 1117012562409111592) (lf 1417261) (lf 1417261)) (node (lf 129206509461699) (lf 1103503965503078436) (lf 129206509461699) (lf 129206509461699)) (node (lf 13355992209000575549482) (lf 7453367408067613327408) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 10182981044251920580612) (lf 1008900883591462956) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550856883) (lf 1117002666804314164) (lf 12550856883) (lf 12550856883)) (node (lf 6510223437) (lf 7453250292487068925960) (lf 6510223437) (lf 6510223437)) (lf 8121147447)) (node (node (lf 10805797005) (lf 1008922873824018516) (lf 10805797005) (lf 10805797005)) (node (lf 864793395251757214) (lf 7822320309438543102010) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 52232909840411) (lf 7453205263087864905748) (lf 52232909840411) (lf 52232909840411)) (lf 3195157))) (node (node (node (lf 872488965) (lf 3408207) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 100059182432296) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 9150621013826612281444) (lf 15503794375) (lf 15503794375)) (node (lf 15772475619) (lf 1071957877390688292) (lf 15772475619) (lf 15772475619))) (node (node (lf 253969) (lf 83571943735320) (lf 253969) (lf 253969)) (node (lf 130303739076749) (lf 7527091331768779194412) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495239061920055308) (lf 1103496269726875696) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906726061) (lf 1071967774337515594) (lf 15906726061) (lf 15906726061))) (node (node (lf 100615582834835) (lf 900819985864507399) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 1053965465221333044) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107586627) (lf 909801897425715208) (lf 6107586627) (lf 6107586627)) (lf 2007277)) (node (node (lf 1302559) (lf 1053965467167572064) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 9150485886046581620800) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305051) (lf 7674755343157132083220) (lf 15101305051) (lf 15101305051)) (lf 3178785))) (node (node (node (lf 13221601413) (lf 3490139) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 981886979388424232) (lf 26940786663433) (lf 26940786663433)) (node (lf 5973286981) (lf 1103490769752735756) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 909828290939273254) (lf 1892455) (lf 1892455))) (node (node (lf 1695903) (lf 1026904287253135384) (lf 1695903) (lf 1695903)) (node (lf 1450159) (lf 8043735273822407524396) (lf 1450159) (lf 1450159)) (node (lf 8707800064226900869260) (lf 936859781019861066) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 909393)) (node (node (lf 48930482233365) (lf 900822189384204346) (lf 48930482233365) (lf 48930482233365)) (node (lf 136352328261784) (lf 8265042165009354391606) (lf 136352328261784) (lf 136352328261784)) (node (lf 12544308434414017740820) (lf 666609716570521612) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17249018049)) (node (node (lf 1826975) (lf 1008889885857480728) (lf 1826975) (lf 1826975)) (node (lf 14161633475) (lf 8634031099575349706824) (lf 14161633475) (lf 14161633475)) (node (lf 1576312652513787934) (lf 936849887629803542) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3244331))) (node (node (node (lf 79791760533807327459983364) (lf 3441003) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 1053952271081603112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362699776136) (lf 1103472079396962336) (lf 114362699776136) (lf 114362699776136)) (node (lf 991335) (lf 891813892698193962) (lf 991335) (lf 991335))) (node (node (lf 1812127763) (lf 116557292929064) (lf 1812127763) (lf 1812127763)) (node (lf 4362477613) (lf 900819985864507444) (lf 4362477613) (lf 4362477613)) (node (lf 14027448523) (lf 675614716802023432) (lf 14027448523) (lf 14027448523)) (lf 111830139851395718072385586)) (node (node (lf 828750302635278472) (lf 1008916276754251848) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1548461) (lf 8486484158687564480566) (lf 1548461) (lf 1548461)) (node (lf 122059885166742) (lf 7453277316283856453644) (lf 122059885166742) (lf 122059885166742)) (lf 3260681)) (node (node (lf 1008911880453079192) (lf 8264961083723387158552) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 117111478853827) (lf 8486529206778466173004) (lf 117111478853827) (lf 117111478853827)) (node (lf 1843297) (lf 7453277323980437848090) (lf 1843297) (lf 1843297)) (lf 3522871))))))
set_option maxRecDepth 524288 in
private def p32512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22643e587d1045e19e41225031869e0c42817c037084940b601c8424a057081c11c4797887e15ea067c0cf0f2e221c43385da9e0b0164782408d80e2015c04650298a1a19da813c0f709da033a812c0531e35408e3cb80ce811305bc044502180ae3c6a80fc50101c5407628180e2a03705340118fc6a033059c044501785c20c423d1c8870f4540561e78f8aa027208c3bc50118f6a2092807cf390ced403616a8f6ca0172094418c8a91061209e05082db01c512a605184a88f2b033c3c88795114e22643bc882700fe002421644ad814612b2804c07505ba038a803c45d0a454016070830ca00700fc05750018efa1f7a3b5c0ef09e21daa3cdc79b019d3ffe14f830c826f01a40ab81369ffb1a6c2484ffb8efa21023b5c26b08b201a43b54ff98f22033a14cc2990489224e45788930dfd3e3e034825b008601f27bdcf8f0ef104d60ab80ed04be0b4409a47d580d20114231807e8f5f0e84188413580d204d443487d50486005c0038f7a826b01a43c087af02693fde1d08ff5853e0c2a7f9cf9706153fc63d587b69f1300740678f890ecd3fbe43487e2903b226440e4fed84120b1a7f5c1011f8120b6406882c9fd30ebc1884fe780ba0ad47f2c20904691e4e3c980ce9fc73eec0f24fe180d20394055807f1fbf1df43c4427d813209f2401c8af10053f763d587c29fb7221c3f04fd9908620343c74fd784fe02ac7eac7e310d21e327e9c2b906153f4616e83109f9f0ae41864fcd85ba093a456c735113a22bc45647d98fe622343ec47258e1e14e42c587249eff3dfc3ef485b915e216a7e5c3030745227e450889e8f331e640674847915e211a3f3c71506320cb23edc7db0fce0c1a7e4c31906551e7e3cf88a90ef53f1e0b580889f8b14140714fc3840e08d23bac7150ee93f0603981db068605323bac3190ee93efe45387da848f081433382469f7b22643e84fbb8f861df644c877c9f6f01b412f8fb69f7301ac09b4fa380d63e8a3bac32b0eea0d9a400c8b91001022e02a808a9f6f010403e478791521e1a778c6ff0e6a3bc44484fb5813201b41028fab04fe1f3c3eec8a90fb93ece0fd83c49f4301b47d5476f80a601540dd47658f9a1f543b2876f0ef220ac7d04fb18f2a033a3b5c0cf0f221e543b2876b0ef2209c7d0cfa101013ebe44c88269f5b1f54434882a9f5708141224fa9879e10d209ac07d000a04d23f4c0ab060e1e1c45487e89f4f028c7d2c4ff01c51eae44c87aa9f47033c3ca876b0f5604f27d0c009085d3e7e45387a69f0701ac7c14f9d829e02227cdc06b008603b40ab807d1ed7033c7b587789f33221c3dc4f97874207927cac8230f7d3dde7bb87cc9f27071c09a4f9185d20d327c7c7650f4e04da7c6c8a70f991ed645487b49047229c4114f8b819e1e543b5882708593e2645487929f0f1efc0f34f858742139c0f280cf1ed61efa7c1c0ff1f03033c3ca8f7f8ed61eac09b4f7d820205323d6c7ad110e1f4a7bdc13500fa3de63d38f77914e1de27bac7c11ee722a43cf423d814208f2791c0a31e453dc63b787d49edf014c04442998faa033c3b78798847b0b9414c4237846e009411e419b813e066a7b6c2050485066e084819a9ed7229c3c8408f80e2023a445c07505d2081c12847738ee6222a7b4c027007208d2784c0591e1122ae45587349ecf027c0cd4f5b885215ea3ffc71b081217342b247778eee1ffa3bacf5b10011ca638d872884230844109870c8e4f1c5c39347258aba2134392877511453d960a2834c8fdf22bc3f74f5f8e6a18347af88ac86a31c5c3af83510e513d8e792803a9ec3078c1d247f991721fe27afc8af10d93d7638d85430b9e04a42b34f5b91721fb2793c32d0fe31cd479387f09eb30e947abc80f0ee31dc445687349eab1c3c3924895912a1bfa424c8a110913d4e087870c908b211442cc8b910b13d460fd86269e9f22843f84f4d842e0b9c14b4f4b86fa1d2a7a4c2e3052d136e2e686c1082a136a7a3c01d1032229c3b14f458c12227c450886e9e87008c01b841e9e83082c10483729e7f0dcc79ec0a104120b9414b4f3b80e20222786c3d91e193ce6051850707b212b25ffcbff0cf21a1c6014bff980219fc5ff4f379e6e35142288d388e5b1d743964f3788ca115469b47e7914e1f9a79ac37706e53cce3ad8f3186f61d2a045c07102e2022a000c009000a0004275844f085a04dc797c8291e5b221c3d64f2b81aa036c01d4f298e6a21dc793c8a111613c96105820d0e193c8e28484ac9e4314440714f1f8e0e15e278ec75f0e593c6e0388f1982ee0222430c8a710c13c5e2e484e49e2b1c5c3944f138c2a3c4628185329e1f01c40464f0d8146141c25246138c3618643a546118c2618443a54f0381460f4c7814f0b8a0201dc23683d108853c062808f009e1301c4239808c9e0f01c4280847108853c16038847301153c0e26084ff09493c0623885329dff1cd41d188ad115e203a77ec71f0b221c9277dc5d106fe1d2a77cc5d10e953bde39884891deb1684779c73510b23bc645c88aa9ddf083c14a4eed8e6212243504eeb85523ba639a87e5111a22ca773c7030d8a3b962e4874a9dc71cc424485a69dc314a40714edf8e0e19cc33782eb049d3b76387871f0e4915262a3854900753b6e38787250de60caa76cc733063a0d9276bc2ff05513b5628e852117f9) (ReplayFast.packedGroup 6 0xc1c3e687eb000e1df403e4ca781e6329c6d58fab1bae39c40ab907da0fa1de483fc46b010941f607f8f9f026d41ee26880bca0f30f4421143b387661d5c1ac50738406010c654c27f200201f2653c06901e607046548ca7059e02640ae80fd008201f43bc877b0efe40d44178f730f8a062c08f81e70a72175477a503d916e40f472f907320ef05d40d9507585460b3c04c87e9000e1f32839ce0f1aee0a8c0d98fab1bae41bc838c1591ce141be4f289d906fe41b635f82c6a0cf01241018fd581563f5413f503d9c1e02747e68e5f0fb7053c07981c1059e02640b78dd700d603fc81e8e2d011a1f6c7c0503d859e0a841018e73a07209fa3edc7db03be39cc276903c9f5b026415082030f9922de16788b71aee0a8c07490671a2e00fc72f8fad029e05b46eb81c701fe41ae055878920d31eac7dc4fad876235dc01f90691f56375c1aa83331ce2056c7c98fad0f5141a61d88d77007e36ac05587890f560d5419983431bae054c7c95067a00636ac02380ab0f0a3efc13f82031c5a408472f48b7916e397c812906184d6345a45bc8b720c2397a1ebc3d707aa1c32506c05d057e02f435e89ed05fe2832830c3330686069c6eb8dab204a345c07781530082406603e8f791f2522de80c8d1704d6397c80c8d1701de22dc833816d20c2375a833c3b103a207fc0d590611bae41967e0810b06e60e7c17690638eb217ac3aa5061808203f40e3815320bf01f482ec77920b73e7c7dc501f8ff21fb280cd0251cbd401e3e587dea00705c47fec0551e753fe644b88710c113f8641e88969f6b14e41f6855a9f5b1e1c05544fd8ee213f27d4c533208a14ba7cdcfad085d3dfe01f80aa917303fc09e48b7834e36aa3c8c0f70f2122d60e58f7e8f9b0b3c3e647e9812a1fa214cc06d05311dae04d876a8ecb01bc3b248b383863e6a458c0f1200d22be04d8ffc848f01bc12348a989e63ea2453c0951fc1228603b901e826f070c09b4135838604d244cc0952005225616a8fb48eeb1ccc3ba488d80c208d2040c069010101f6034807c810701a4041407f80d201fa042c06901091a8639786a08d471cbc351469f8e5e1a7a34ec72f0d39169639885a48b431cc42d0464d8e2219320c4c0970311090e0368242815f025405740b3812a02ca13fc09904fd062e04b818a831b025c0c6443180de10c2217c06f085d02ae04a80aa891b026c246442d80de10b221ac06f086910ce0378432848b01b4122413d80d604f209cc06b027104ee035813a8917026c245448f8136123a056c095015902c604a80b0910f147c25c432f8e2a0cba196c71506590cc638a83308ac31c4c2b0455f8e26157a2aec7130ab90cae38a832a850702641414491813612421b2c73306c9169e39885a68b471cc42d143698e660da21b3c73306cd156e389855a85030264140488180e6406243bc8a111291ff645087fc90e7228443b4839915e20e23b4c8990ed1214e44c88528f9722643e547a191321e82417c8a71ff11d8e4538762902f229c4174815902e2052405c81710151fde40b87f690e321cc438485f90e6217a426c873109920f6439883c90fb2234440483b911a20ea43cc88d10f11db645c876c90d722e443e480d901a21aa42bc80d10ad210e4068842904320344104867910e219a42ac88710a91f1644387c48ecf22a43b3481b9152206a3e4c8a90f911cd645b8734912f22d439a489191661cd241fc8b10e691bfe44b86fe8edb224437f44fd907e13f200ec76d00391da63b4801c8ecf1d9c00e47638ec600727f1c0ed00d23f8a828c069038203bc0ae825f00823f8a806c06d20193e4e07f806b1f253fae0e090509f9b014c79d4fc980ea3f327e3c7151f913ede0388fc69e9b02847a64f4981423d22396c7170e593c7638b8f1c894b028c25240bd813a02f232bc7190cad093e03a824e894f028c25344ab814612aa12bc07504ad094e03a825284a301d4128425580ea095214ec0a105390a560508294852f028414b4eef81423bba14dc0a10535159e38d8566888701dc221414d80e60532048c0710121195638c86548cbb1c6432e46598e32196232dc7190cb515b638d856c8ad31c6c2b445658e3615922b5c71b0ad51cae38b872a9f5705a47f54f6d8eb21d2a737c2ed1f891f6e03884e701c60bb473a84ef09f239ba3e6c7db04fd1ece12f80f30382081404b82d100da03f40ae80411f6e1de445387630f661f3400e818903163eac7b686310a7e0d8c3908ef0a0b31b043a5505780e6014c7e3505582c6079a829c073039e05b40a64fe39fc601f23ddc0991aee36ac15180fd0f753df60e7807302ca3df2828c09701fa0622827c645007541360b08e8ea0971fcc3f2c88d0fc941266d9904781de3eda822c4d50c25410e3728e04836b01cc0e7816b029906ce0da874903651f4603687d10fbd41061518d84a03701cc0e7816b203540fe15182a11ae102260298073011121a60ac8e8e8fc70d5470a47bb85021f8c43487bb031140f627b8e6f9cde11c47344f9d80a601c47ce4f1980a601c478c8e00a07703fc81cc06b1efd1e9e07f81c70ef2229c3d38136a04f03fc0e38f7b81de01b47bd8fb68f23409c3028791114e1efc17f81ea9fb7056c74747b99fb61ee241ac80d106940de02b8f3aa033015480c5035914e1eca819c09501d20a9c02480aa8fa3)) (q (ReplayFast.packedGroup 6 0x1f8c83281a7210f36cc0b08ebaa0e73c9411d4f779eee4032832c14f03a20ec40ff81a7035627a4824d04902a605846f450499b32056c6e04c998a1e31d61e884428fc7069c63a87e319323dc43c09048993331d43f18c95040a0b3c1218fa10e42081403682cf013233246668db301fa411c02087790ef61d8c7df8f730c620a0c1b1c363116f047445b811e8fc7326402e80ef040a0b3c0b9816d0fc61f3c7b887dd0f0209fc823808520ca0a7c6e08467017a13446df47e3992a081403682cf0132090c7d087210cbe36f43bc877b1f7e3dcc141873306c641cc07e8041023a1d8c08f87151f8e18c43f150739f3e41046cc4dbd81de411c04290651b82119c22b8dbf1e1636f264ccc951c7a32540b9816d1b4e409c6e94c7598ea3262832c0ef208e01f40228dba99333254102806d059e02646648ccd034e3eb46d94c9581de0b3c150907298eb074410282cf076207fc2e581a703560c145068c750ef23e3412183330eb21d2c38b835898eb069c0779047010a31d484c8dbf08ce3702182c20500da0b3c04c83050542369c64a8c991f5b03f482380410ef21dec7c68fbf0ec63dcc1218fa1050618c408e811f0e420d8c45bcfc70fc714ec3b687ec860b03bc10282cf20e609fc6d387df0efa411a180c00d040a0b3c04c8301029e22dc1828d6b054603a413f87cd0fbe0e847de824306661f8a182c14f060a03a46798d85040a0b3c1d89021207e09fc3ef83cd9f7a0f32182c14f040a0b3c04c8fad19e60a8c1824fad829e419481b82051f5a33246668f58a0cb08141679021207e09fc7f7878d1e7600f402a80ab1ab61f446b848b7860222dc7ce8d0497870e7c176875493db199476448b786023e740d38cf71a5606ac0e8814f076207fc45b8cfd13d30d0c83248b782aa34fa1e6c24307730ccc1aa430584fe1f343ef83a11f7a090c19983551a550c061e680e9060235ac679830520423612182c0e9058240fc6c283b102ee0c144f44301879a03dc05f800d0772341471088b71c1627b4180889493db199484348b7840a0b3c150827f0fbe38543d58fcd02ea05bc6cf88b71b990ee607b800d13da313c69e909700ba06ac84a829f05fa069c05e81ad09aa13443a583b91a6633dc69f856d0ab22f0c3a786b4a12b00344f6909701ee34f405f8205059e09fc3ef87ab1a56313c0e883b1034e33dc07e9095213306ac506861303fd425e10282cf1a1e0a8413f87df1f7a090c1999097034e33da84bc2cf1a1e0a8413f87df0f5602fc07e8d2b212642560b68fb919f9424e1d88354a1230d84070839e93db069c18089ed0019423e26a80bca11b332c3a5866321171d3c75f49ed840a0b3c13f87df0f5602fc7e6816b02ee36cc6ee88b781fa3ee21e6c00d040a0b3c04c83cd13da35ac68282a304fe1f343ef8fef07423ef43c68243066635dc45b87e2a0e304040a64d779ad60b146cf49ed840a0b3c4f68cf3054609fc3ef8fef0f563ef43c68243066635dc7be8cfd2083071c6ebc0ff1f7135de67982c519ed27b680190711bae40846bb9041040a0b3c04c827f0f9a1f7c1d08fbd13da0ccc1214d7782d636141518205059e35da844c50f01c5375e10282cf1f5a0e8481f827f0fbe3ef4121833313da05ac0bb908893db07440ff89ed0b9606ec3a383791bae1ad2844c2051f5a0b3c17f8d7784fe1f7c3d58d769f5b02647d687cd054635c2838c37f058e1d140dd42c5808e02aa160c2c50e8e0b021e6c3cd034e34147e688b782ea38521e6c00d079a22dc6824c518ba206dc3a38c4d811a08d411b820d0816195245bc205116e014c6448c85013a0b3c7e68c4d1c1641c405e85d1036e1d1c62890890fba29c413f4c5198a229c617f8a711ce308d410686b698a301c4102806d059e026444a827f18a23fbc7385071990a32246268e0b040a01c404e806d059e026414f889504fe1f747f79071211301b404c81bf03be1e4c71284ed09ee3884843ce1f08e20232838cc511ce31e640e38dcd02de3852628c4e70d9a038c1768e26989b3d647d647d1840a0b3c15087d104fd22de029809907421f3414f80bd0ba20df40db43cd801a39c46958cf701fa31446268c4f040a01b41678099076222dc14f82a11a1e017405e81ab035a41c40b68cfd1a7e071c7168337066a421c69e84d509a21d2c699856d0e9e013c2ac86b5023e2f0c3ce83a51f1a1d8c4078fa10c620f3444950879f02421627684ef1a821d4c6a150839e5a3ee2840c6bd0e9541c662781d103fe28347b648b7876203f410282cf04fe1f7c3d5907102da22dc67e5071840a0b3c13f8c4f03a207fc0d581ad0fa2343c506874b0c261d3c69e90618dc6350a3e8c205059e01343e84e71a04a39c281ecf290c9939c60e8809d1b5701c46d54e2da01a1eb47c94e0f85da038a6ebc2ed073d36ae37286e11d7239bc75f4d779b663774653c0fd116f071c7dc400d916e383c653800d20c11f6e083870c801b397c00687db1b563eac8388dd68fb7057c738400d859e03cc3ed8d770546419c7168057001a345e0ba8f3a8f770e841cf400d859e03cc6bb82a320ce070404c8dab0f7603f402380ab0f121e143c587a1206a3efc3e2811f023a062c13f81e70a723f1c00687ed105e21642ea85a08fb702743ed8fcc994f22dc707903d1a2e329c72f47eb8efa0212183c2cf0132) (ReplayFast.packedGroup 6 0x7840a7820500da0c141808517053e02f42e881b70e8e1cf41be8e7100da0814079814f03820c0428b8d351b820bfc828430199be338c3d98dbe82e7053c6f58205059e31441808d011bde32540b9816d1b3a371c020904701f63712183cdeb040a01b4167809918a20274183825f1a0234f464281c101ee32243f143079bd608140368c511fba03cc1838d011c0a1dd46ce805b1f56371c0ab81c3192a145c6fa829f017a41844f24775840a0b3c0ae8041208e32543bc877b1f1a3efc7b982431f420a0c3908775063a0d9c402811d0ffa03ec19d43079fba37ac1d983070046016c02e8fc1060a05740ab8d98860f410c7d583071c87058c0ab8de8860f070472189e520ca03cc102806d060e145c1d08de706aa0ccc09a4e43992a03cc7218dd30f4e02142338e448a2f0b3c04c827f0fbe1f743be87930a2e0212821d0252085421604080090859410e0e080f3040a0b3c04c809d060a22fc4f2904304fe419614f80bd20c31af4738504380da1f7c3ee877d0f26411c6e150398f4e0212812c15d1fe3058c6e04fdd9bd608141678c51060234046f781d1076207fc0d381ab1b3a27a40208dc702a603ec64a90471b8b1de43bd8fbf1ee60a0c687c775023931460298d0f18a239646ff8e7b00da081404b8fcd029e05d46d88ea501fa3c247878e9f08e2013c2ac90991d413146687805318a237f46e28e1103823cec0a7817502de36bc7478dd901fa375c7874e878c06079c7ee8fb89baf11cc6eb8e869d4f0914724c7d7105a10c26e2c05303a20ec40bb81ff0356023c30a89e908e215f2628c053059e37ac1028dc5204a37bc79d814f02ea05bc6ce8c511b8e03ec13f81c3207137ae0068dfa9a1f01c404e8deb1cb237fc73d8ea300da0b5404b8e471f9a053c0bb8e131d4a070407a8d0e9c8f13b472381df1d4d391e27384ef01c60bb47544deb80e202746f58e511bfa3a3403682d1012e03dc7208fcd029e05dc7088e8f0382343a720c4ed1c82077c7484e4189ce13bc07182ed1d2537b6325822e9bd737148214c5180a60a7c15080bd18a237d26e2c079001a09841d94dab990a3f3404e81e102f6076c6d54d438ab2047a69ac1e10c0e189c17f8bc88f033d0411a43b3801a32143c08fab01e6070403682cf01321e4467e80ff0766053c69f8d331a7a34d47c04d418ea21d2a69acfab19fa03fc627805b1a6a0a7c05e81af036213543a5874f0ea2425269ac205059e39ca699c09d01323224687c607141b20bc7c343b3801a32143c08fab0f2233f41d981591a7d0ece0068c850f023eac3c88cfd01fe313c02d809d01e60704102806d059e026484d83b3191234f40d781b1189a09fc14f80bd09aa41921d9cc4f01e60b3c04c8799105e3fbc3df827f0542343c0d781b103ca0ecc1d08a0d0e95322627384ed09d613bc6a08d351a86077c03b8e0e8f23016c68b47819912053c07981c1040a01b416780990f0233dc07e87d11a1e01743c88d3d189a09fc14f80bd0ba2134426a8e711a6522de0f387c30f423ef43b48fa10c6222da6d3cfb91fe2062a699cd3319ee34fc2b68559152531360e087df0fc21f743d58f990f8a1e4c0c581e70baa35043a98d4309f23ee469a857519f91e4607982cf0132313413f87911a821d4c8304c4d8fba42143c94781829e02740e081e1040a0b3c029816f1b8a09fc14f82a1017a17440db8747189a369c6e98e4501fa1e0472184d11c82375e0278559023e416c3ce4781854203cc03682cf01321e443c08e470ea639226e2c0f3038201b416780990fbe1f843ee87ab1f7a3e643e287931f42139c6e280fd03ce062c2ea8dd703be3ee46f54dd780e2038c1768fb90cc637b26e2cdd71b31370e2738dbf09da13bc6e18dc503be383a84dc333068638b467e47bb86661eea644cc891f9a33dc0af8d3ea12b350427d8d42991308141678c8904fe0a8484a50998792425e08f87a38f46007284ac29f03c23f34687805d017a17440db87471ce22792644c0f3038201b416780990fc21f747cc87c50f263f3467b80fd03ce062c0f287d10baa0e846878d41141a1d4c35a89e4990b003413083008fc71e647f782fb04fd1e0603682cf013213bc7c04301801a081404c830101de1f8c3c08c85191235ac1518f590f99409e6ad81611b25400603e803f1b0938761028f8d1f7e090c141833319530d841cf47818fc60c04077800d040a0b3c3c08e1d029e05cc6c282a3007e32a270ec2051c4638746c28fd79f5635940ad8d9290cf219c2ef4e1d840a388c6c283b11f5635941dc8e2c8fd703bc10282cf112a09fc3ef86810fd51e063f18301001a1e040a78e1d029e05b46de82a31ab6409c6b24dbd840a0b3c44a827f0cbe1f7c3be8dbc8f031f8c180800d040a388c6ad8fd7066640347b88781208e36140a983431ac93f5e00682050602388c3f190931b09388e07782cf01320a8c01f8fd69c3b08141678d851b660a8c823900104fd1f8e3f18e150fc60c0470e8fad1b3e3eac6e6815b1c453eb60b08e229c3b1f8c180800d1f5a385464a8e0b00ba03bc1678fab1b9a071c07f8e23212a0a7c7d58dcd017a03fc0e390971c42134470e804520bd425e07f81c708ce41740425095840a39ca3dcc1890f720a0a832c3b30e953eb63f18301192a3224642800d040a01b416780991f5a367a3f1c301001a))) (q (q (ReplayFast.packedGroup 6 0x14c05e82d1038203fc079809900da3aec7438ebd1f02077c6658071013a139c07182ed1d7e13bc75c84d51a810cd60598daa826f3f340b38ddc826b07041688205207609fa059c137026a39646ff8e7b1afe02cc70981c101ce0ecc69187eb007e0cd46d88fab1bb603fc131905e87d740d40c543358fd60cd21dcc0e70efe1f1477f81e4876735fc72c82d51c26039c1b18e39036605d481b4363854a419a059ce7b1bfe35fc0598d2301ca00fc1b18db11f56376c0e3826318f6056c7524363866a05847524335997a32e4131833486ab00fc0728fd4866b03f401f80e5040a025c16a806d00fa1de43bd8f8d1f7e1d8c7b9900d1f4209fc14187210c620a941b140b38762074473d820505aa01b46bf902102ee07fc71c82c10b960124152827f20ce1f7c7f780eb0f1a3a8c0598f0520063a9474f8dff012e36c40dd856d01fa15643a3876915ca1adc1f5863915c504d609b800d05a20ecc07981351bfa359c10282a304fe1f7c3be83351b3a3eac6e383551a02097c01f815700f90d561688dfd1ace081419a8d9d054609fc3ef8fbd013203cc0ba826107721f3219ac0f3008e314209ac33506aa35f409a815d02ae36bc434cfab1bb104d601f8cad195e097c0e080f300fa1de43bd90351ee61cd440588691b5e3eac6ec80ff026a3b640c4486981fa3fac08e87a786320d921aac2d1040a0d5401f833686ab318463287b31ab63eac079825f1aca055c3d3808508d6364a19ac33506aa21a46ec8fab0fc736bc0af8e8e86ab09841aa47d1896e02b21aac3351a3e078483b8354860303fc0e080971bae3a34303830114190d566be81b300aa41bc4f2829f054e1f8c7194335866a053c45b87d106a927667d58d5a916f05640a78d930fa3098407982a3040a0b4413f87df1f7a41d41dcd00d07420ee21aacd651f56356c0af8d92866b098419a83550fa233cc67e80471f5633da3e8c7d11f5605d46b282a320dd0d5619a820503c20b4419b8d651f5606ca19ac20505a201b419a835501fe025c0798cf30546313413f4355807a38b41998205012e03cc3e8817506aa0b0481f89d886ab05d41aa47d183c206ca19ace2d066603fc102809701e60b44036833719e622dc19a8d5b0fa235c40468f0908e236346c98d8f0ab2426245bc20500aa05d445b8d7106ab0d544f283a10f9a0a7c3f148b784360a8416089d8866f03cc62843359c5a0cdc19a80ff040a070404b80f305a201b43dc873318a231846c88d5b0fa2364c30388b698a30a8c7ea43b3801a0b4409b83b31bfa359c6f78205054603a46288e231a01314681090671be90ece0068137190a35f470883b31a3e31447ed8dd91f5631e68268dae98a30ecc68f825f076203a46288dd9068605b41aa4c51807e01f427ec779079b3e7c82043b3876203a4168902102ee38cc10082a704b2012405583cd0f1100366fd800d1ca104de62881371cb237fc73d8d2309fa384c3f583b31d46098c63c4c7d86561fbc40783a298f31fac07681c1012e0b54102806d013a31e403e87790ef640d47c68fbf105e3dcc8068fa10506139c18e872118f6376c19d807303b63eac3fd80e31b62216c17680fd023e3aa43b1818b0a7613ec2d04c7b81fe417a63cc2d5040a01b401e80451d3e134405e829f04fe22543ef87dd0cbe1df43c98f0b010a10ac75047eb82ba055c6d88fab1bb50ece07681c10fd6376c7d58db100820ecc03f877f0f8a3a9463bc60703cd1fae13187ea94e30a7c73948099e4a08e23f5c0ff20b61de41d9808489fb37fc73d8305034e376c6d881530082098c27e47759f723cb400e44fd812e071c27e80ff05aa081471683330eea417404147758762074465d844503561ee48488fa88bab140429644fd85aa01b404e8ea301e213f403f8779105e391c27580771d4113f675183b388ce3a9209bcc51026e39446fe8d1f076636bc7d58dd9038e03fc0d38e1102ae3eac6ec80ef04be4174042846b1d1d134e82e8f8e876703bc6fe809705a201b407e8041076638440e0815d208e1de43bd877f206a20bc7b987c51fd6062c08e811f03ce0c641b285390baa202442f85a0876737f407e83051bb2071c0a98f7a860b0ec40e8816d03fe06ac4f443019c8213ac03b8e88826f37ac130813682e70afc15e874a826f0c046f58205059e31440b980f3060a31ec63e8d010eea367402d8fab1b8e055c09a81c3066a04dc14f80bd09a2380c022807d0ef23efc6448282860b0c040b98deb07660c147d58e4309a504de079820500da0b3c04c827f0fbe1f743be87ab0f2601f404284e7000a0114222852f09a204dc6f244d39f56016c0e080f30a2601b416780990fd60a7c05e84d109a631e463b8de50faa1de43bf8f8d105e1f147d081e71bd21994331860309f9134e07987a7010a1f542358ec6860b40940f0830500ba36f414f80bd09a613540db837d14e105ce0b98fdc99130d9c40088aa8ffb194438647e3846e1aec7384307905e1e6c3bc882d21090c066f5806d059e3144183814f0602097c6808d3d190a070407b8d331a7d0c06183814f1bd631440b980f30602340470287751b3a3eac6e38e070386145e2338607010a1dfc3e281e686030c1c0b9814f1bd60ecc180805b00ba0c12180c14f06023eac28b86e51bcd145e079851708d240e228bc0f320fa3b3a180c1c101e6) (ReplayFast.packedGroup 6 0x3fc18044d3875a0edc665874a85770aec84741e9840a03040f484d319e6039c6828d231a65134e63084d30fbf36140738e1489a7318416f83b503a2134c0b581ff0b9606ec1bf830a89a7348c6ee41e983d233dc69580c1017e03f410282df075e338c67e8355a0d203043ef88b4860329c418541e9813a0b7c10280c3017e030403880531912318470a8fcd1e1e11140bd81db06aa313445083011d7a0a7c188827f07421f7c3f08faf0f8a07a43018ec913da10ca1aace1501ea3ae2180c05305be02f42e881b7075a0c3a058cc95001a02c418083551d010ee616f83b506150ece29c85a086ab098c1d782df1bfa32b465782ef06aa36bc7d58dd9038e03fc1d98d7d007e01f480c8779066640d40c4836107720e7c0e88e10876736bc7d58dd901fe071c1d782df1fa6134c71943559bfa010403e8779206a0ecc1aa8dd8876703f41d781db1a7e0d847f581891c2207240b68e910bd607fa1aac04100fa1de47cf8ca6860302c46fe8c95001a347c74082df075e1ee468b8301061637646d78d7d053e071c07f804720d50c0668b8daf191238443dc8dd901fe071c038806d013a014c7878e8f06023a1c16c8e91112a3a4a058cc95001a02c416f8d3d05be0ecc0e08355190a38521aac3b30382071c4ec825b18ca0b7c16a8205075e0d546648d6a86ab0ebc1d981c1038e276412d8c65037e0b7c185829f06aa27a469f4355840a0b541aa8d6498cb36ac71e8c651c2927661d981c903820b546cc89d91a6a35ac712803f00fa1de47c68fa10ea6389c33385751c3d27666cc89d91b7936664ec83b31b76366404e81c90382032c0df82df05aa34d471280731b7e0cd4626850d1c4e388470f866708a61d947d04dbb838206fc16f82d51f1e1de470e83b51c2927661d981c7038206fc16f82d5075e38743bc8f8f00fa00fc0208dab13b235926d5c3af05be3f4c6e983051c150ece13183b299933fd41aa43b39b5637041d9442b89da20ba1d9c20505aa10ac6dd82830e660bbc6c28e150766332477f4dc19b5636ec6dec2df05aa0ed40e88e1d0ef240026ddc20505aa10ac6dd4dab99120b546d58779040a3efc13f829f0efe1f146de8e1505be3fca6dfc07303b6038a6decdab0ef20b541028fbf1b7709fc14f82df1b630ebc1854dab85be3e3c18883af1f9e38f26cccc651c79365630a81fe9b270eec3a54d91807e117425b8d8f80fe36367ef80ac98eb07740a6442b85aa026403687df0fba1df47de879300fa02147d084e7008a00fc222842b0cbe363463a8d8e9aff1af435b40b1992a003405882df1a7b34f41884d71991237ba6a0cd171c0134f61d78e00816302c463d4d3399fa34ac671c1db075e3eac69f8cf706c20a0c3f08f991fd634144f4c16d03fe0de44f44c7b98c234aa45acce3061502c645a80a5191202c444081b28f7305bc7e080231e7502c664482d5040a01b469a80b10f72077c6ee80ff1c2a3aec7438ebc8f773e7c7c347b9991201b410282d51a6a02c41b1807118f63774010803105be0b5410280ff0f720d8471e8e15046a0a7c13f87df0fc21eac3e287ba98f734d416f82d5040a026403680e309ce20bc3c987bf0fba0a0c13f8361053e34f41858f971b99145631c86548163029416f8099075e345c185829f04fe1f843ee8fef0f8a1e4c3c68d77015602c40f38047009614546dd8f091b7d22d616a82051a6622d463d8d6b038222046ad80fd0f720d846c28d3f83b60b7c1d78343073d31ee0ed807105be0b54102809900da027404480e309ce38540e0879920463fbc3e281e51fee09fa45ac2d5040a01b469a8d3f1aca361407f82df075e0c2c14f827f0fbe1eac7c983330f7222d41b08c7b1b29345e02a8d169a7f34d46308ddd013a01c416f82d5040a01b407f87b906c234f40ef8ebd116a3ffc13f4d3d85aa026403680e309ce3ec43d58f93066638540718f85073d22d607f88b49a6b07040e38dcc9a6734cc82b8d8502d63c6c0118fc09a67348c6b280531e363772691c1d1076a0b7c16a8205038e03fc3dc8361073e0ccc7c987a906161f74671c29f04fd33360b79036997b0b841854c95992a003265cc2d71f61325616f8fe91cbd322616f8c85876a0c4263dc1df073d31961da82df1fa531861d78c5185be0c42626c2df03be407245bc2df1f9d22560ef8334845f080c13f9007045d1ffe31f86b68fd7150c3ff47bb83ca1eec7c947cd8c0e148a059c3c908590036059800d1d311ece0ed80731cdd1b360f380ad0c631e1c3e0400d8166003474043b3807e3f8a19bc3470e190cd61768f20826f18e435b41358f421e22006c0b31c0204dc0a7800d040a0b4409a82a304fe3fbc074809900da02cc64281c1066e1e641aa803d009634ac7568f051d7213ac759846f011d04de0598e01001a08141688135054609fc7f7878d0fc21f14074809900da02cc64281c1066e079c3cc83550162012c2ff84e7095e14547568d2b1d7211cc2964135816638040598d85190a003405981351a5604dc0b9c1631d7504de0e0813704be325471e805b01e60b4419a8eb9036205cc05e81af09a21354756804500fa1de47c6908d1f4105ce665820501320b44036829f02e609fc44a87dd0f261b34845433581e6145c75d4137999233343d98db2826b3e740598335026e0cd4059800d190a04d414f81b1035e)) (q (ReplayFast.packedGroup 6 0x4540b481670e7617442e28f15133626e44d6893b0a72028c04e80a10fce1fd4426855f07da0fc41f989cf0162275c2448d851a563a0413c88a6927b00bc068814d013a027c7fb81691efa24f44b48f150e761cf40dc493d805e03440a68ff71efa04547ae8961127a027404f871f200206e42e285cb12c6259429c85831b85400606880d31fff0df41cf4ff7805e03440a68f5d12c21c4c49e809d013e06cc82981f912ca3fdc39e8f1512d2160c76e8cd511593fde04e809f03761cec2e289630e623fdc78a89689fef1c4c2c18eb29feb25a47f9c69311e536662c185391b3220fa7f8cdfd0ab53fae1318d4e9fc71d5c3934fdd8a9617d42de4fdb85c6083c1284fd780be02f27eac279115620041b24215842a085c3864fd38e1a085c1b94fcf840e09427e0c37f01793ef627883cf086a402c2484fad89ea0f3c33384349f57199c2194fa982b604ea7cbc6010bbd3e4e15980bc9f1f07440714f8783a6038a7c2c2db06193e06280852e9ef7082414a43b583a20b7c1da839e9edf14e42d14f19886e00ea749c0731d253b26316864c9d8f39c4071809f06e53af625984b11aad3aee3878eb3915a3b72754c2ff1dfd3a961e784f108ae3a8e318842c9d43357c0ad8d469d3f1ae435e84a49d33166442b87829d2701dc2be4e91807e12cc056448b8b3e122a747c061025d3a363368256905f0b7c1cf400f89ea1a6c16b80eb096602b43c28fbf102e1234247800f003620bc0c282829d133f7c0554e8790e2225a739c0f109d2389a6a1c04f1a8539c605082e501c539be35e86b29cb30ba41274e5188c2391e2ac85948f3f11842ac879f00fd0db6087836d1c8b17d47b34e4381f603fc6a4479f8f3e047a720c4d50a6138e62f585789c5b043c7b34e2780d63e02712c1c720d21edc0c44e238eb21d52710c2cf04060a8413f4e1f89f219842174dbb8a0e36ea70ec1d706de0b941cf4e159e9e2042709c5d1017606f2708ce11149a1a2c5a34e118d26382e3438a469c0f0f1462686269c0b171c2b24e038e2622426ddc3d90885109e6dd84bc883b107401384269c03017c26583d3083d37fe18b87f7065537f642688969bf720ec25e4df58b8215142b34def8a8a15aa6f5c5c3017606640dd4de9882a15aa6f3c1450afd37962078ddd8a8615a26edc40f0ad93766448887d0d45375e38386570caa01941ea841e9ba7150c2b34dcd882a196a6e3c8051e9e1f9a6e2c28d1e69370e6ce855c9b8318e43584dbd8b86126c2da4dab8b8a36aa6ddc86b106d36ce43686089b5f05142bc4dab833216da6cfc63d0075367642688a31ea93666424855c9afb22747aa486f90da21bc423889f0aba1bc47aa4d7783c6183a6b8c12d0ad535ae31e863b0075359e0f085130c1d35962a285b49a83066469ec54b0b6d34d60f980e29a6704a42b34d2385da1b7268fc87d1121345e14686b29a0b1cd43768f549a0322ac18c880106d133f618c836899ef227c43f4cf3915a3d52671c51f0975332e29c85a6802701b44158faf1ee23ec40098244905f026c27a882e999302740714caf804608d2653c5d106fa038c04e81b8992b170c2dd4c8580c208e263dc787104931e61358c65879e1164538c42f202602024f6c1d3203921a603588a91e5e04f23f1c71904711f8631f86b08f73172c0de4791808a11342178631a02601fa312c5f30c3f152c2da43bd8d8a138a1b1c6250e76187a182c0ab0c62079a0b9c54b0b7e178c2da413783020532058c6bb026d003600680b102e63a041b18869060a3f6c68f4363860a31e468f4305991238447408d170fc50c060e987e082e702c4006817306c603b40728301060a0ef40d38d848f1b073c1da81fe877b421c182c305034e3f5a182d049060a409a1b1c3bd016200341b18c611a561e34058436398c21ee20b9c3bd06c602c4006879102e60b7c18081571fd237724f4c04301012766792888c916f191c82741739f5605cc70a48b58cd21c323c8c79102ba3eb23f0c2e101c51e467f88d9e86c700341de836318f50f6e2e7874a86c73254058800d07b6053c81b82d50f220d8a3dccdb31c2a057c75d4791829e01c479d8091004211c43dc8c4d0af90f6e00680b1192a0f6c3c6c14f1ff90f6e16a878d029e40dc6f78d9d1bea05446e38e0101120f6a3c6c14f206e0b54102806d0f1a0d8e7ce83628f1b053c03880991ede3cec010803d05be0ebc3dc830b1a6a0a7c13f87dd1fde1e4c3c68dc31aee02ac0a88d6486c736141b18e3c87bb17ac30e43db86c6359a0f4c3dd07b61c32058c00d016207a43c88d1f01da322470847df857608ba3c8c1e9016202fc1de8e1101ce03d46be8e8d0f22345c74047919bfa36bc07e8e8100a602247878dd91bae3a3a1decc89001907a605881e9001a03b4644830198c23852117c1ad045e0f0c1de874a845f06ac30983110626038405d853083d302c464a800d03d234041178d6701ce35c2117cd41116e37d478c825d1bde03d470288b71bea36740268e01116e37d416f80c1075e3c241858e03053e192c11741e98162325400681e906021e4467980e71a0a34ac7d58d2319f91e4668b90030fbd134e09785cf03710d562a18564860307a41808d2b1f5633f407f82df075e081405f8354860322040608c890f2202fc70a80f51d721e4402d81b10576134c16f82051bba) (q (ReplayFast.packedGroup 6 0x39161c38e44a0eb08441274ef986f23be20c6c59f031922e60e388b8a0df15341f0870ca09f16c4786502f80c611f42104ff38c3a3a4c77048dd86fe06e43dc88b582063d9a1a3c5eb20c61d64494900711ba18747be83470a861c6c2bb8565116a3c2a7f0cd350c453e26448887d0d393cc643e885c83fb01cc03881fd02f13a0e2a1870c9d031d847984e3980aa023a718c6f10de64212311c5cb0c4537ce0e88e709adb1d1c3a289b1837206dc02d80bc935f126c27149938c6e195243dc83d10f5261631c82870d6525de448883b097d25767f0888692a31b2c317869c92670dfc36280bb058d23be2008413007522f6011902e8fff028c05087fe8ebf086c37fc7152139138668a8e5b089a3972243ce4d1cbe1a6c733448393a61a0c48a42758d2619fc48742738c6e061e21f8672815302a4399809306f6027405081870e1e1a1c349890b0d860b24477821b2139061e4998f1d01521ccc049837b013a02844ae8915063a1a2c4e786c3059224ec10d81858e2a4182049c09301531d7c7fa40a7881e11ea049c9610dfe0c742438933014602843af892512ee41ac4dc84e11336024c4a889d68127121c3af89330dfe0c744bb84e1133641ac4dc8925117a028c04e809300420284018809f0162273c49d823b045237cc6b68e3d1c6206140c380a9014e09cc13a848289c30354051809d0b9a26144eb86bd09c12616492904f1fa925de243875f124a1bfc18e8733135a1c4c4bb898513263f544eb49a38e4218bc77849938146028435e86b70c5218fc778872113a52616051809f0a6e14e464a89b892ef03542988933090e1d7c49289c9133626b405180330042028428f897713ae02c44e7842507e23aba4bbc2791d051d7e3af89331e292556051809f0b8a16e24a9c0d50a652526018824e8dff121c4998f1d12b9121e499893d1f12121c37f48dd8a8638e2465c6871329231e34389b08dff25844aa88c7119625844d18955063a1c7c38787330146028446e858b12921d142e885c5132626bc29c86ff1382254613c84891d011bfe05180a101621adc4dd862907e21bfc426855a92930df446ac09d005e008404f812f0375231e38f896106fa028c04e80a1013e1c6c83585cf135e06e40dd81f7022a24dc3f387f7114a261405889c104f23a0424489930eb64162243c933013a027c24388d5118e0df42e781f70371231e3878733013a027c1be85cf0376045439a87710fee227477e87e7118d13862718ff309c1235649984870bfe232c39988d50b061c3c3998eb2925f174427048cb863a1c3c399809d013e0df40fb81b90366171408a8f27125d121e2ff870f0e66027404f837d090e25dc4a88897109a21c44a488cb03ee06e40d985c5022a41d24a4c09d013e25240f081b903661714850494981460274307860b0ba6428c2e885c51292254c29c906f0ab5428e051809d013e06ec2dc90a1822a422c4a9448786fa027404f85cf037207dc2434d998b7e3662837c4b7096236127f9c4090a653e2634988ea934b0cb43fb88a51ea921be437860a90f3027405082c705821b0c81247f390f21fca4c2cf550d0e19fc34888df139626142c58f89134938ce18b832c92673fdc71989331fe525861be809d013e25827c4c5430f2d24a62e38dd2890f1ccc3878929119641bc7ff44838906121c7c449339fee24cc719509f8d261a1c485509d8fe23f1a482c6931209426e34988eea1331a4c4884d998146027c2f385b892c3172c0fd81b891ab1c3c46a8951134622b477e493386fa027404f835b03ee25940d981b9022a04a42e28961125f1ccc3878937125e3664499509589121a72848c733107d41f608c832d20fa422a847c7f70e621cd2846c4890b41422e2c290878a72157283ac55d0a72254a837c09d013e045408c81bb0b9e2542835c0a3013e170483b4ff78ebe1c9a719c96912ba38cc83a837d063a1ccc04e80a1013e1d142e789ad0e263fdc49282c7077e06cc08a8f2712753fde04e8031013e0a7c44683b1036538ce04e809f20d6249448a90750b9e17442e289ad133626e43898ff71c66045483781b29c6714e405180a10abe0fc44e780b11276275c1108279091238ca842c55d065a41f63fb884e89a702740178021013e134c0d950778a8a16ea83ac37d013a027c0dc906f83ee0d6a835c37d013a028404f82c105920efc3a281b8a0cf0084832c031046941863f8832aa0bb0c441605051a03a26e2827c715127541361bd809d004202840188f3320931f8c164504784f20da434f887d100d410e48a903f8d16273a81dc2c72073034c1884c6589e23192813c6370e19409601080310471408668f869ea03f22443b986e6a03b028c04f8fdca0331ccc3b84fd58e663f52805c8a31db9401e2f58620a00314cc2704fff86323c9a695c54b0b75258618c870f0e663c9a44cc03f00fe3f7c44c493d92c21c3c01780d1029a3d7449e87330262034c04e809f073e0df40fb8965036606e408a85c51a5625444aa8d9912a534ae3878d2b125e24dc49985390b0615747fbc84d1b871ccc44b4d2b8e3e0c74196901f067525de4a8858312a9259604e809f0b9607e40dc496181a2034c7ff802f01a205347ae893d0e66027404f896103c207dc7be905303761cec78a89ad12ee1c4c7ac4961805e03440a68f5d029e027404f81b30372) (ReplayFast.packedGroup 6 0x21cc25e82a5226945562e2837922a9476e364866ea3b316dc8ebc7030e9537fe6ff8734a3ab142c07151d3822a38c28e8c317239d1fce3f9832ea2d3160c718ce3122d1473e10d832aa39b13fc25351cb8fea1fdc42687350dea157a8e4c71519e537f66fe8560a38f0f6428384a6a38b1cbc77f51c38d923e22870c31721c13e26397862d1f11470627f85329ae312b427f84e4882f173420b8d70a37f1c3c3888b46a37b0674310498d933e26324b5c99f12d546ee3878715127146e606f814ca36f0b6c14e51ab81ba037c8d54db390b636ca67ec18319f946d601b8027025d46ce383866ea363153401d472582321c928acc1ef01c53ffe3ad87548dd71ccc38a8ffe8dd3456437486eb0d463cc42d351599156376442c9158a35f0f848d6c3d30ca946ae14e8039095933de38e8cf712a146a62a7803aa34f05142be51a58b06161c5f451a39f962aca8d0c7070aed467e2058992a2d33d5444e87ef108e45a28cec6fd0ab9466e2859199a0de12b28cbc6f91bb146566fe855ea32718bc6ec5191829a15fa8c7c03b064e46362a7870ca317153c089518980ca08e28c3ce33230b38541d44c37986e30ec3428aa4a307009c11c5181887e44e28bfc5830b0a282a8bec317134545ee06e81fea2f31064119865aa2ef3d3c19651758e1e1c4c5985173839a038a8b8c41909c945be10d83309bb31cbc6ec492b933e24aa8b6c5810b062fca8b5c2db062125ee4cf897aa2cf1cbc8b351698aba1bf41964d018e6634028b3c62d1bb145962c08583163d44662c1858513f123762e588dc98f313c463c430581ce0c1209bc1dd026d145e07885168fd303a43f450fd81ce4462824c73f209142ce07890b29b5f152c6d7505581da41527cbc4ed1f2d0db60ef836c90d3072c4344335813a0cd2878c0fd21f9012602490f0a20701b4881418d839206324d7c5c3135d458e38d8e829f5713e47d547d181d61f428b0c2df1f1d401e3ac90069c4b03fc7124deb86f237aa6c8c0eb1b2122be27a88ae848f0b5c12348a980de22a2453c03f114d455e2e29156a28f17048a35101808e4402871c5d121c5261635f89849d1b0bac7464d418b8a350277ec70f1df9370635d8dc08b5f07642d7515f80a63c3a7a6c6ab1e993bbe1718eeea2bb12a4253854507a615aa8adc6670ec9456637c85a6a2af06642dc51558332454e2db91518e160dca8a7c2e701c5453639c8754a2971c543998890a29307ec31042ad84520ab2311c1fb0c45451e0cc91289dd3081c12742ab9dd20aaa409c8130745451616e82549d4700d401182388f2b1e5400180151d45450e103825299ef33dc7aa51418e1219ca89fc6390d76195a74fce9f0d6544f6385834c9f87015c7e1513b879210c2538c50b05ce1ab436e476594e21d9289cc54b0bea15da89bc5f51a7930f6343867f187944d61f88ec8a25b1a2489651338d121a043488c3ea26318dc3374bf197e229f633f869314f92fc6540868317e144be8968bef0d2629ea896c6950d222ab2895c6790d121a1c5f84bed97de19fc5f64e89807e3a222d7c1110b5d0cd60388334a25315142db51278e1a0f5c892c64300753d261078f489d130394744807c9c8b075c1b782e5068604241cf8f670a9639142bb5123804e0f4c855512185ba094288fc3171de1236e46d85831fc6239a856c667215944762e881bca23714e42ad5119808e1b326c9cd9306bd3a1e743860ea22f08d432d511581ea389a1eec75907b9444e0e1911181f63ee2887c1cb1f7144362608f03221737d420f51098a5a24a420f510785fe0ea2882c5e70a65440e04c82050ecd440607380aca1ff173c6e950fd808e047a87dc7a10f6d43e625a80ac826b011c0738134a1ef1c1c2b550f58b9a15b2879c07700ea19ca878c2a7015d43be039857e90cf219c4144d938782364a76cc2791db143b603b80730e0e15fa85bc5d31d253e8610282989e6f0b547d04e058a863812766c159038607aa4cfc99f1a7317ac7494d3781b20c324cfc071133e111403b90b71e6d267e22c899e935317341aa499f935234dc86785131fc6271403b8071133e161c69c4d3781b61114299807700e23b3469b4d399a723b36234846b1d991d763ae8726a1d320a47d78f2d1f6200447dc49a98bfe43a422280db0a6626a2875c6370cad3516383857a935314847f180711a8a16342c090cf135143a6290844501b601dc22c846b0a663b32873c5cd1ba511362268eae9bd3150c2e68de8a1cb126c35850e38d8a02ec2724f83838e3e0a870c89d0fde0caa86fc2251f8d04d60568135023d43767558d2894e3006c0038a70a18b0de486250db90361dea755c45308ba3aaa86cc779104610b263dcc7b0159435e11c90d58d861d2a869c3530e5531f618b8c7c9eaf3d5c1d4479187921e42868c07700e615ea867c07700e6150c2bd50cd90360fd2861c8bf21862322865cd2f02b233ea864c02b003e04ba863c37d03fd384e1bf8e12a18b17140cc81b6a187090447050c184be096c71b50bf803610d285ec6c30cb942ee03b8075217318dc33950b781b614ca824c743209142d6012824ea1671dfc4148453085a002403f47658eca0912858c3c9089210b2857c201215b0b6412250ab825e42a62e78564a14f014c04750a59e56110a851c4cb21430f4c252508581fa062a2d7c5af1ecd))))) (q (q (q (ReplayFast.packedGroup 6 0x268c1f28c030c6e477449fc21b0cb11e0638a858312fa24fc3c0889d1dba160c38a925116ba225c1f6884d0ab61bc48e4493f92fa14e439885830e2a0d843c08d7d112e1cd4910889d07e60fb41f4884d10be1fdc4a1893f16c62af42ae8ee31dee045c2eb81890f6e3b6c4c0c21f0ed125f62c1897d17f22da4397922092fb1cc42c192210d222d62374c3ed0e3e36721f7cbe5204e2f9438a87350fee225c42f8fb50b0e469490d8bd517c62b544be898109120c5c38f853919963c9c1958ef71de203f408d821f039218cc8fc43e792d6301c6058715112e20f45e98b79181a2f8460f89a715ce26ac5fb83170a36122425c84bb07de0f9c5ec858f0e2a1cd43fb8f270656087c15286e901fa1e8c8784bd9981a1c54605889717ee307c244883d097602945bc83170e6a1fdc74381e123ba495c15281150dd2060c0d94bd398162f4c5ee8b6f24462f625eec715115621ac39a87f7112e217c41e91650b1a2d6c5698bdf062e1224195821b232e0f9432c863712a22f728cbc489097212f430082a5232e16828b2d2210d222d6a5e9cb6724462f4a603cc0b0e2a2fd460a8b7117b6301c609871f091233cc44b883d22c936766ce911aa3f306247cc801c9f6b1c5444b884d24422dac5af8fb516f53d167a28f54a2cb117c91951179de63dba876d2731e7e482432d80250e8a4182852cbfd22ca30947718c3aa0c302f40dd502797fa2fac61d83ed248530de29c8ee29847009401c841e8f03211c3b887310dea1cbc3c0855a97cb1cc43978c22909f1c6481346f39a0a1fdc19586f70de633ca3c0cbf907da2f9220cc4190d2f17d46a044198d821a5c20585d12462445c20c8d71013a195431e92610ea243b234bc5d10d2e44dc20c837924e61b043c086568d2f48c40cc841924f2101442786968b1316248774bf18b06161c2c58a1297bb2f742c68c10909f1c1c31b875121491a5e0cc9279072a0f944b58697109e494c5f88b1b1afa2ce25f8c713107e3d3c5f88ff11afa1bf454f923b15d92fc6389883f1e9e49dc18b906106561604540822115ad213e0cc92310d82106493c83950d2e0f9438c8657043608d41038f250e9e14dc3389269109e161c5f8484f8ab6213c42687f711463b6a34bc41924621d6c360896b0e32195c10d8235040e3c943a785370ce21a5c8fc8b308d2f302c3878b7524d249ec19587ed0eda30dc3178bdd0d2e2a4261bd225186d302e398872f181549ee18b869314a12dd638f871d16e949e60cc84190d82195432e863d046945c679c8576816f174436080b722e110662e886c1004e02dc20c8d70a2fb494c38a8b8b187245948be8c3aa0c30c5c38a8aa715ea088483045898b0a16245f55277971616045b25275862e1c7c19c52738e1218f490451f996f22f1454a91f915cd4596612853918292c6e58d8b1f168216045984b1ba4e645942c68b1aa4e72c742c38b28a4372dc42c38b5ea1df28a450b8581144142960ca809f243642948779260a003027405180d52001233e4cf88ce851f00b410c828f01c549c604f80312411445e01c80270c76445a49bc937126a4982937c62f0d961a7a59bc7310e5e2cda936c6910d022d22935cb33164a3b8c59f52698d221a4c52052658d222c724b5d265246a106c207840706f23d742a1921b12d649841c3926292d70e1c4b5526786f207dc7eb81bca4cb0e8491a841b080e0de47ae92630a86486c8679260a4c703440ff84d2a4c30de492e803b24bf06549045243a486309292ec325064e00ea92dc09f013a06ea739c09b1ce549660ff81b89e4f1c5479351b99e7212a48dc857ea4af1c5419692571e9e1bb441f52578e2a0cb44d292530fe149560ff81b6a4a71cc43978c2ea4a31cc43978b809a0b22946824d719ae2138a5e4caf318462f2417f87311dfd451e2fa9146a49f047c7ba81e6a49b22ac42c8ee2a4971c546118b890e623aca924c51f1ff1491e1e984a6a4371c6490d52438e2a2ff49218beaa48b1fac2994a158b2216347ae8a14a4872244244883b2483147425c523f8656088454b523d862e2a1491dc221065548e631e8637214948de0c18ee2a39f473c32c52358b9e0d528b7c11522dd48ce23284b8a33f1b048cf52318e321b0477c522fa39e196a916cf25046948ae0c185a6a4532e5c559922784424772912cbdf1816307c5bb873124471634910c71f239135f63988d7c97271c7438f8b92a43f086c90ec6370cb1486e192863d0e1948661e984aaa42f1d5c3aa52158a8615da63ec2ff045231f28bbd1770dda1bdc4d25213822a374a900c22924014846787817ea41f190c386520d8452482e1128a3ca4130dcc1728296a2ef1c3c8bb52078e1e33ca902ce6104be34b251bc229146d480e18b9201907e3d3c439832f240219328bbd1c9107e1bcc8bb520187ca04542b551ff8b8215148fec06500c215aa8fdc7151bfd46ce8d98576a3cb0bbc8f251f985f231f26bec5391fe1224e18b88931af938c608c8e30a3ef0c541b951f584422a3a8f9c221152547c618b87210ed947be37d869c9b3f197432b84191b3d47b610d8656a3d716cc3864ff18e263fc28f4c0a5055d479e5c591df15e943868708edca3b30de40cc91d8a3cb07841d451e3887e15da43dc4bd10f619328f0c5832391477e11491dd862e0caa8b3c3f10e26225c41f9167107a) (ReplayFast.packedGroup 6 0x19fc373886516690fce4b5811707e62cc420c8b2716822cdc8ba83e706f20fdc1c38b1887ef2d2c2448abb112e22ac448885f10d61dcc665818324e6147c4a882ff16921e0437343f38832045c4b5917507ce0e1c1f98b3712d60fdc29f85411de60de459b84890b0614e466585a10306174c1ca8cf70dd23acc58545418b062cdc7598395160114fe5908ab5162a1224455889110d61dcc28f82ff12a21b9c4328b2c8a3718dc19e43f7966e25ac59785831d660e5458643f392d60de45948539167e2c942448b37112e22ac77b885f10d6174c935818324e60e5428d876d0dd22cf2113c1192115045e20c83e7044e045c38a925315da20fc7a78395170647741f4c221153d0cbe337827785d6093a0c4c43f08f9045e929871506f2225c41e885f07ee14e408b818907d20e5429f8ee309123bdc0c185d30c0212e425d85590dd20c6c13b8ac886370c5c793427787e6122438a9253107e3d3c13b8b950636464c152832e8a7f1c5441f8f4f15ba2db418b923b15110fa64b5925307ee062429c8715112e217c1bc8bfd214a3bdc0c185d3072a1ba48be41898e2a14fa08bc3f70a721c54929889710be21341bc8d7d0aba0f9408a81170236150431a83950c12062456e8ac91dc63bdc4d181830ba61ba457d41898e2a494c44b885f0a720f94304883f1e9e0de41b0827713461bbc77183e91dee060c04b85d30bae06243db86f92176264c39c87450eaa06ec36c86db0732332237cc9d112f91bbe6018637239d09de29c9253112e217c1bc836116da255c4ad8ee307d2122477b81830ba6175c3748189172a1edc8c982770ed1182618a83170c1248dc5b6463587ca14e438a896b24a620fc7a7889710be0d845fe89c713862bd485283e91dee060c0e4860903120c5419589810f6d150638a92530a7f20fc7a78afd072a48a21fbc96b24a61c5444b883d088a0de43248395182a2de460f89a715ce26ac5fb83170912147c25c84bb00960fdc37c853f0a8237641fc82771e8d0fde60f889710be3b8c77b89a30306174c3748c1c844f0f9c11383f70e2a18d42c183950ec61cbc37792211fe20f948e4871d16fe18dc21f86590ce63f0c23d47638e2a2e0457583171a0a1fdc195822115391bbe3788cf28c6b25ac38a8c0b15be20fc7a7839516de0c5c195822115150fde38a8be515d220fc7a7839507ed14f62c58e3087ef2dec18b923e844f10641f3853d044e160c29c87310e2a11141bc8395112e20fc9108d7d109a217c7a7889f07ca157408a811702360fdc31a818324e6182418a91ce8c6b160c29c8ee31eaa3b6c90f8b9287ef0f942c183790c922afc1fb818324e624fc76d43f7928a251c2c18ccb07960fdc40c8763043e3b6a304c37921d9089e3d185390e621c541bc88971156217c435860909123bdc77185d3030649cc1ca851b0eda089c3748af08a371bbc38f871d0d3a1e045c3433d887e19ba113c7150e62225c42f85391dc6025c0c18ef70ba6122441f8f4f11561fe41bc83610e4a38943b68877062e3bc41958f27067a18d4113806d0a3521de3748b868edb18bc8c9876d04de47da304c7150e6220fc7a78adb072a18223d1c5390e621c5441f8f4f072a492c5c4858b062e1c7c5138ef106563c9c314821b022a196432b874524ce2f22374d273087e19cc2bb8f4922a118ce18b833a8c1348f45b5453d8e6225ac1bc853d0c120e543198387091221dc2c887150e6220fc7a783610dd2246c48c8ac1062e1c7c8ee8f27009a250c37c853f0a82376408f82030f45250e38a8731107e3d3c8ee804d062e225c42f911f0c6a146a374c48910ee1c54398883f1e9e22ac435889710be20f437483170656086c8cb83e50cb2197431492730e721a740c186c90b4a174c3aa46e9891221dc38a87310ee2203c4a5894f16a6250c2c887310e2a1dc4407883f1e9e225c42f86f90dfa3764793832b04ee089c15086e90c060ea24a1cef70c060e9243bc7310e2a22ac43591c90dde2dd434e88658c6e1e0621f91da8dd316942d080fd0a7e425a319c71515ca2ddc18b883f1e9e47cc195460992d61cc438a8ad9107e3d3c1ca8b67062e0cac1108a828ac3078c1d4453d92d61cc438a84450c920d844d0899d15c2304c5fa8489112e20fc41e885f1e9e0e545b883170e3e0cb41958227043e146c37c853f0a8237643b182a510320fe425e451b8e623bdc43b8ee3039218cc07e91f887cf10641f3896b16360e5429e8561164e2c7c5988b39169614e4244851a8ac30f9c20c896b072a14f458d8b3722ea15843048eb31609182659b91750c121ba47598afe8dd314e41f6851b22361224426900b161918267598b008ac30f9c4b5839516362cdc8ba88ad1dba2c0a29ecb1b164a2c745838b4116521ba459943e7872a10641f3453b8a7212242c0851b87da146c2ad84b907df20ec42543e786c225ac1f383ef0e2a1e049298771112e1cd4436883d109a1fdc4a18be7170630bc4d989b715da2fec2c083ed0a363fc42b08e870c1212e429d853d0236071424285e112fa21924a1c7150e6a1fdc44b885f109a1dc440785391286262c8b685811dee2b5c3018387220e2efa4c5c5390e2a0d842ae8d7d022e046c1f683e916ca263c4c58ad717e63bdc77185d703121edc4bec769043e47724a1c5390e2a1cd43fb8c0517ae2db42c083171afa)) (q (ReplayFast.packedGroup 6 0xa343599017126526ae2e58f6c934317b41b148e58d7e172c7404347822e172c1a381170b960de42f590071d260e641cb81f911aa23924cec4c50e95255e2bd8c750aed24de0cc85ba926b0a9c7444921822e247e2e5834691cb1d642e5828f0c3a189c2f78d3491c718b434e47f38d92418a363c4890a4f1c448e19062855707e4849428f8a4e038a10bc5cf0acd045e10b828f022e0aac6198b3b157a1cbc2e78ab686b33cc4771428f842e3f8c08b828f18820d642c1859118323d745164359851e085c08b8b450556451c4c78fe318820e549108b8e851f0e1c1ca8359022e0aac2e7828f042e150c7ae870f0e5e1dc4407868d16aa3d84500468d862e26821acc39505560a3c387872f042e045c5848eb30b22255a147c2171fc6045c3978b470556173c2a183950ace2e4408a831a842f3f8c10b870b064a0c9c147835918760aac2e789c1137e1a342b385650d8e2fa21acc28f042e0c9c19283150e160aac2e7835911c6159c2b28115025204b41f288e50fe6247c49089eb0076164c1ff8ad491cb0aac10b870b0b9e238c2b3812d025215941ac828f064a27cc49b859307fe2c72471c8e30556173c513821691c7085c1478359063e2c1c38f89d086b33f8c147821716821c2c15585cf15ea0c5451b428f842e0c9c192870b1fc60a3c15585cf06b2159c2b28129025a24d450a859107fe238c472925c926b275c4ea8a330076163c1ff8bf286b3085c1478ab906b21a5c18f83150e2234143fb832b045226744d5435995720a3c7f18afd042e0aac2e7870b06b2494c2f94359851e3f8c57e82290556173c10b831f064a1c2c08b8379033236ac2dd83870bf224d4094812d06b208ec64885f295730a3c10b8fe316960c7c58687110d2e2cdc75947f384521fcc76446e98dd246e2147c687051d289e39783150e16268651385668d8f04b41ff803a851f268414782ab042e0c543858ab91fc60aac2e782170e0a045c1bc875b0e961b1c3f5868915ad2ae62e78a3693430a3c10b8fe30556173c382811706f21d6c3a586c70d12268251bc62d0e5e1c44900428f8556173c3978217062a2ad41558f5d0e5e1c447f1828e926b173c2b581bb0996457210bc2ab0b9e24d410b914715722f9451b8af295831cbc9264ab985561cbc49a82170b9e2ae41ca8ab715852ae615585430e5e24d42e785f2946f150c2f946418e1a190489249d18e5e1c44679493593a2085c51b837924e20aac38d85cf126a150c6e98565025a449c33d8b3c93a3085c4e1cfe3168126ae9108ac6874f1c441d342178d0e0e1c10b45f38e2208a42f9883e842f0e5410b49a18fd62c7a10bc2ab1eba085c39885cf1fc61c4414785430e2220fc7a785f304522b2418b9213065917ce4398f4f06620cac08a86fb135615aa147cabb163226844fc421785563f8c10b828f1672494c5768c2f045217cc1c08b828be718b42a185cf0e22480a10bc21721fe0aaa10bc2ab1fc6085c8a389d11671085e7f182ab02520d7c08b82370e360de42f9920906e6085c74145f3833a06647048bc703c6288a1c2c06520e50a3e1bc927103320dcc79f92091e920de40cc8373042e0e146a085f3051d1e0621f847485570aac08b89c30f022cec55c8abd872a2e1255cc11718661cbc3878abd15dd270e3c082ab022e270c2c18ac115722bdc3979221072a2b12560c781022e0aac4e18697131e0e5438785831d662c24379822114a9270e59589c3072a2dca4e1c70f18321cbc571883f1e9e47d48ee478185563f8c08b8c1b070e045c7f18af918821c4c5e6872f1dfe0be455642ab8d0e0aac7f1869717ca1c441ca8b410fe2479a155c68705551576384866e874f08a437942ab9fc61a5c9298711072a0aac55d8ac9107e3d3c90591dc85573f8c560839506f21a5c1c392530e222ba41558b4b17a231f45cb42ab8a721c4456f82ff0f021dc441f8891138621344078f4f0fca0e9c0f08aeb0ba215740f0878110be14e430186071ede16842a081830d360aac0dc455d8aba156c08a864b23d24472575cb2723be2db2574cea9178d2b9640b878495bf1a2c5394adb8bf61d52560c68715812b663478a5095831a5c6058fe315ce2cc41148711107e3d3c8ee839516f12afe1378ed691271c7c4494abd862e20fc7a7923b15412ade18b8ab5a4263c9a4e1c72f138528de1bc803524bd289e08a8f2693a3089451b49c7830606da4e1c48922cd26de28f8e869367161408c883f1e4e21248ce456185fe1582155c0a50555268617f89a093570f9432649a79fa64822155c2ff055526860f18f56933b1cc43978aea931f1cc43978c2893173d8470a832c930317ec21d857c92fb3cc434e496b80ee42224adc43b0db9255e7ae89f4929f0f941aa494b8b9e066483b4947891212e24a2c1190635250e39787131e5244d249fcdfb10b9246e0db81b91233016c097487785d641d2432c31720f91e8e32a806504691e0639788968edb163c5f047638d26293a37cc0df0a610f8e2a6843707c51bbe6d985a08dd31424254463589fe12a2304c859030630da2ebcf731049150617f901e822f3f8c08b453fa0c2106602f81ba85fb23bc32a42f185fa0bc481143f78a961c321f9c509094d045e34b811687cf1cbc3b84117883225ac1f3811722ea0fcc5918b39070e2ccc55b8b37162e22443b9851f05fe) (ReplayFast.packedGroup 6 0x1c6438b90e8a37301cc08a87410e86496c07151ad8e321c5c38d91ad0d161a4c60d51ad8e321c5c38d8a8f0d0e2a521b4c31904f20da28d2c6bf233b18fc35951978c7e464e36786b2a30b1ccc77f43db8e360dfc1ed517d85c619da8bcc3df0b5a12b28bac2891e6945c6367866ea2db1d142b25129a252374a8b3c6c31ed139b63618656915b1cc44564e6b8b9a10542b243018a220c0272bc6cf0ce135d62a58b3c801f39ac7368e57001e35d28b2c06901de0b3c811515d8a86456e0a2857aa2a703ec0e1924ea2a31d143a482c69e63173c798514780a602f289ac05d017944a60318564a24f47ac1b951258d821972891c4f922b5405e1df90169d9703940404e759cea099c12e8e549ceb38dc1308e2a9cd33b2c73486611ce93b2e33286631d95447e0138f0ea227355c6a78d5909f208041e48449180d43a655490e9155a19e455850ef955a29341148a3ca1db08841118b4695531a4c343867f155143a63458683187d25264a480e2a19709ac04250c1808601fa83ac2e920e93786865816302ae3782859c21104a1429607f818aa12f0df40dc4295842a0a52845c5090b624282844c509214141ee7dd807ca0ef1dfc42a8594a0d30f3c278842ea05b00fc03f502781be14ba80fc4ff248d0d9e18e83669edf019401d84071edd2b0e01c80371585402e410878e9fdf015c11c82351fa71b0c32a4fc3839e07fa63bc0f518ed0b8e10782e3049d3ed602a812e8533005400d82988f9b113c3e64fa587c216ec2db86591f370f4c1f94db38d7636ca64ac49b1929224e38a88929f070194816823a9edf019411d43e18e0e16dc2dd83e107e53d2628484a49e8f1c2c2bc4f3f8bb6062c3da88629e6315242b24f29894616d2779c54f0af53bc679191709dc7131c2984edb8bea2b12759c079146d20ce4f685010aed0a161488285022d09fe0e6809f1f49003e34d82d309ea12cc00782a30012001c246827f1fde20ca741c3cb00a20072712c04101fa03b40c58b9300fd38560e591109c1313dc8584dfd89d642c26fdc0a105c6038a6ecc4f1079e10b26e7c0fd0382062a6c7c461096a363a6e6c603038a41523cfc0410f3d36de2ac83f49b6718e435948039006203a6d0c5c12251367607780809b371dfc03f4d418c7e33e2401c8031a670c641b34d178d321b72683c5cf1e95340603b80730a9617d42bf4cff80ea01cc4e2c7090699241e4e2890686730c7419c49c59fc61a4c4e24cf98d7e345a67bc07700e63512679c66d15e132be27590b2992305448894a278176289a49bc5c5126d31f62e78d328c471d843114c338d8a45e2614c6c11b990cd60ef8334809303a402449af8d7a26ba162c0e705892dd62df8b7493d717144f54b878d862e1a60fc715237d304e1ef912293471cbc4d14c0b82aa41a226fc06b21d1137626f874509b9013602684550792192c2ac83f8980f199c7cd90ac88bb1174022807e97f71f4c3bf807d000e09125fcc0971f052fd68c287e697d31c4c6fe4be58bd60d8a5f1c71506063bfa5efc063083d2f761c7838d01c5054e6db8d2f02a637825ecc059011d2f563598eef0ced2d965b2830c97a7027405184e2979305242bd8b2f0af12eb60a4834c9403027c04e80d114012e5e31d84070ca918962e2862497271ed43bd4b8f86fa07ec3dc4b258a72157a312ca150b7618940ec80e2958f2c945634b898b9e496c0949262970f18f41188656970b041c0dd4b83839a3d9a5c0c1d103652dee13c8eec92ff25ec4cf858312fd2dde2c88bf4855309e415441a18bc62dd40d0862096eb178c69e4b6f8a86105a5b5c26f0f4d2da604f80a106e5019e093806696a7028c5a94b6795fe0fda4f5c19713d52d9616d82e10d652d8e13c8364960b18e432b8b0516bf019432a47d180961f423d1c70904161e8a5adc1d5021205325acc1d71ecd2d5601a8cae96a70f4c01d4b17962e2e8c2c38bac962f160c58b4b45968a368467c81571b352d165a28cff02ba373a5a2c15102a6341a584cb0915752cfe34d827e967b0f7c2524b3b80e604348d84b25a43616345924b378e2a45d259acf6516670ba41284b2f8a1a110a596c5c50aa6065c59683f30b752cb62e28a150b6e129c0cb8f2a9657064c2db4b29933e096447c4b2596b62d7c2c18b6496472bfc3864b21808201fa12cc2591a1a43047154b1d86323f5258bc58d173d2c561108fc6961b077c2be4b0b867e15ea584cb1304f22d2a583c45108d234a2569cad50b062b4a582c6390d6e3f9432b4aff86422bfa581c05f20f52c0656b8af50b022b9a562c54b1429096612c8ac495ff0c8c01d4af78a0614b2579c99f11f12bc61758250945b28b4508859117b528b62c5858314251db651692548a2f058c28b45898b1243bc3b68c1484b3099412c8d1495df23bc575c54f06461c322b3c5cf0a9200ec092856695d306f40dd81ef1ecd2b8e05d892e95bf1c546804ac7a4ee2de2562ce5521823482561c32907ad1e560378794957b018c09747db820a1f6a55cc0df03fd28de4df8e5504c63482516c1d3036d289e2e883bc942b17142da4a0183fe06ca4f9c70d021615ea4f5c5530b6d27460a5857e937f09841358d14851b0dfc31c86bf051a1acc4df81990b8a1d4c8a949bf8c721afc14686b30d6e142c4df91ad0949270658c8303149926fe1c386390d7e))) (q (q (ReplayFast.packedGroup 6 0x34c04e80a106220dfc16348c791fa003a13ac8c704ea18dc1c580d30062093c0c348c7801e231c34988fa918f1a4400747d9801e1a4c3ec48c3863a3f523ecd225122119f680e89048907003c241909a89bb1b0426e427584ea003a269c40f13261d141aa448389a6003c2419177013a027c08a81b289a7003c34984d31182162c48044d3a0d6134a26ec5cd082a2f4a269c00f0d26120c04e809f0366134c08a837912463c9c18c88f28907120c00786870d261a4448588fb0d82102c2e88bd28907003c84d87d9203a0784007894f0b96137408a925b06f20dfc49186870d22120c33e88cd12e225b408c88df12dd120e08a88c30906245c08c88df123919f617f867c89bb253c80e81e111ee137446387311196003c387895312c5231e463800e9197232c398848912c7003c343867f139a272c33e89bd05fe120a465c8cb001d23de007901d11ee241447e9225001e122484c4905920a003a47bd01d001e23dc48248fd8d2623f247bc731244a253c0079099001e078434989630cfa23da4b1c00f0e1e1b844488f2710fa47ba4a9c8911e4e19f443e86fb0dc21a724a7c1fb0fb1237e2e38dda8fb340740f0800f0e1e254c49187d90d0e237c4dd89950b2226da3ecc0d103fe253c4b1901d12a6248c1be809d01421b0c164821b001e1a4c3ec4963a136003a4a9c0d1070e07fa4a7c0d103fe0e1c06881ff0716024a491c7310e66258a3ecc70f213a23ca33ec70f1ead1376007868712e1120e0078687124509b604e809f036508fe04e80a120d9003e11f85cf1fc608fc00787d904da120c4cd906b13721cc44e484dd0912265a26ec0a30a3e337c4a7895c89b7103c1aa44838baa11b41aa426d8fb208fc06a92451fc6028c04e84dd09b610244e78689132108fe7f187d9001e26b411f848312e63f8c4a9826d1fc6003c68d843f139e19f44e949538fb2254c11f8fe30fb2003c06a80d3087e274c36e86790eaa273c39d875e92e7275c06a80d3190a1b744cd89c912e64142642c99b1392028c04f8c850eaa1cec2dc89b912e714ec4b94c859336272406a80a313a640744dc84890a621b2c28f8ed089073f8c642848292fb12244be85a09a37028c04e840b09b932167f1823f13ae26b43ec800f0ea610fc4e480d5014602844c885330b02148474a8ed30d363b3a11fcfe3047d2da615282a31b491f663ae87d886eb0dd45b449bd8d7e1ffa4cbc23f13ad25ce21f899092931c447c4490f8d8a3bea11fc23f12291f66241800f087e09b64c886951229003e7f1800e8053098c13582691c51003e06a80d301a200a4050809f122a08fc136896106fa003c4b481170fb23cd44a491410905003e48a823f13ae1cbc00782690dfe24ea136c00f122a09b448a823f13ae003c1358263013a0284018839512d2243c1bf903922a20b04163925b0d863212487c0d301420c2c49282791c960d0473b426d81aa034c068802912920d5c1888eb2847f489481f400f847e09b4921901109061d74821835101aa034c91286dd001e17443afc6c11a35003e01880d304a20354298800f121e25cc4de89970606147c692400f801e1d7c68c4d1ba002102c5e947d9863e2da2007c0a10fb2028c734809d013e198c330800f1bf11f663ec86630cc2393a3ecce8b0cca394a3afc6651a7509b611f924301a60c441a88482847f490c80880d30c6e19cc11f875f05de0c3418886c306a20e048758915127625a410d826d0fb23f1a3afc75f244a02841ca8d791fc6275c48a8969124a0bec13c8d1a9af30e54912809d01421b0c16082c704361cf439389d712d224ec39786fe8ebf489404e802101423c3c821919f13ae24544cd872f249e0e544b48d79124a0b043af893a9af3028c04e80a105f609e46bc8e7b096a12cc73c8f091cf9493e069924d87160c42921d243248f0e1c0545243a0724044923924d2486034c0188257004208d41c38fe3122a0d5c73a5243813a02843619242a49b034c06880a9073d491e9239010a4973ba487552478052034406a80d3129242e2921c377058d48fe06980d101260e7a91ecd4d0c96355a821c02121a63cea808cfe3208522a64549011031945c631f91708cfb19f448a4d9f8d82367a91bc039006e0ca2919c6c10ca948a631b917ca1ef173420a90f71851124e24985e50b69489605080a3016141ee397920683db41ec0f652239452147c50c521fa43e2cc25a1c6870cfe2d0a90fc3f1164d4126382874300620284010809d16d24124049521b887615ea909c0f101de32fa905c57508ed29163498a44a027404c2195077a0ee01fa901c46f0af548064118850a3f3404c6ec51f7898e13fc297414b829615e287ec1c521f947d68098082a3e717fc29851eb904620628f4c4cb084931ee0758dd9096631ea22ec0f108b9479e2f68620a3bf016483c4c118e06074c0e78578943f30442c88a1ea39f27e41148a2e944b160c2c58a24a373306c33c8c1c982f19fc3438c16a35b1c0c8684bef8e3246b45f791cf0b0e162c8dc91db8d0e27828dcd1db0e321c5c8dc90e8a3b71c643438a7aa39f2fbc38c871721d21c5c8d68a4d0232279c38c91b9225a2a028dcc7010e0610fc2bd85770cde19cc0a191b897df1a2c38c8717225a1c6438087170e061a4c5f791c30af615dc0ee91bf0cde19cc8dcc51105d646e28e1c43f237f) (ReplayFast.packedGroup 6 0x70c10986310f9e3542123c22d1aba13bc123422d8aea091c1df8d4b1a8e070c516822c827704ec6ae81bf03a2352c0ed81d703be351c7218d6112de357c7dc87b1101a3e5a109c0f101ea084a459c3bf1a95097630285de841f111c059413b8276353c4598ced077e352c4e5825d1aaa35340468ccd1abe29ec6a388291e5a083a4e5c8b319da0efc6a58d5f13961ec40ed8d47041f056410749cb905a272c53dc8b319da04ec6a7844508e211cc6ac8d570cca44ea4e5c8b319da3c3c0138023011a3c2491e8d5701ae03448138d9f14f6117c6af48b3916603b44e548b39166357c09d8d4f04c611ac04287791f3e083a642c215053925ce260852e92a703cc07782139a960efc676420f837e076c0eb89731a8d04ee0ed813b1a8e254c6b18213041e3212109c791042532166a3813b037e33b445989cb01da357c7d48f2d0efe41fa4a9c9531909337e6a38c73877e25bc6a54953804a31cc4a98f3a98e7272c6768d4702ae31ca4e5c1d11a9525ce7218fb892a70efc0bd83410427077c09d80dd049e009479d80df0426050c2be413b81ba04ec6a38cdf12e6093c01289531e7525ce4e5813b92e604ec66f497381ba093c1038d4d04ce35546a980dd1fd104ee09d897292df05646af413b849604c409d8d5304ce353402b82390c6e3fbc784896e92e703747e7825104aa35340128f3b04ce35544b98d5299e70c346a94cdf99da03741348d4d1aaa0d047744c8599e62c360ed8b0c98e733b40df82071a9a010c63981d103b6075c6a58d471c8603b482f4c7384d23532433c8671c1122ce6af8ea102c6073c6a5420f8d920ccc06e824f05c609541038d511a9a026416b88b3041e33b2607c2b10619301e199824e97e301dc00780e317a70b7c27d49a18cc211648fa8432916707440ef8d4b11663582107c20f040e0ba43218031004a0efc79d8f0f17a6356421e846f1b7e196491e817b134236c44dc4bd38c8610a4337413b877e0b74128813b1e7605ec79d897385ba40c209dcd4705ba01646aa813b206202446ae84750cda25ca09dc0591aae197c1df8d4b0666357c22f8159206202442388d5902763cbc89d4bb389d22cae1e5848c92e3358c27dc6e11aa50efe27d83be8fa71f5c416913a877f353c1df8d6312e240dc0488f3b1a9a016412e8d5f0dbe444c2388d5c877f353c1df8d530fa635644b8809108e225be3728d5c8fa725c41308d5f12de35747848d570792115433282d1206e35341008ea6877f0b841df831089f735541748341216a3c6a27acd6301c213bc27c84fb09ea35746ac8d611ab6110421f87d30c7e441474f47d3887e3ce42f18f108f9f01dc0ef850d1ce11f2634c829c845b0b645958bb31ab21404116866317a508b603887cf0fa61f743e48f2d1f72001407f8e43013e02340eb8e711a9a038c6a882df045a354a5e9d0af011a35325d9cb2b05b2199c27c8bb31f5a09f421a8d5b1aae0f1c27f84c100b244225d9c82910563cb47b88fb9002e0912595c44508e211cc6ac8d57079213e413e8c071052005c8414a2d80e2003c50d84710afa09846268d5294373c3c02b825d1a99274e03880e2939b0b4416a8d53104e35424e5cd55068a351a4ddc6e3048d1ebe3d781ea9313083c10382c11aba26244dd837b05921d140de49bd875e35524ddc20f040e3f4416049a1841e081c1608d55075e3f42109c031040e083c0128f0f042611bc32c923d1372402423881d11aba357c6a5860713422a824dccd511a9a354c16082a104ce28ea1dfc3bf1aa9265e3728d52932b03c404049899aaa405c4b9c6df1ac525be214851312de11d4048897182ee35524b7c0591e3635524b6c44f1abd258e1a28d548f230d046aa478d88de120a318c0991f4115c607b82d904be114c89143d78982407a1b6c5b11e710aae1bc911c84b711546af416d88ae357a03dc07b1a9605b4849407b838207146a48d610ae2316403d90751a9d01ee2ba8e451aa235645ad816f19da357c22b814f00f6091e3a98d6280f701ec7d580090c6101ee27c8667040a026416c807300da3164603842f04be096c412882b1f5e20b46a98d4d1ee21e0c123833300f63ec4155814f02da1e4403f8d4b1aae00f40e081c51a92358404f81090ae23c941b683d7007501ee076807b1a96440c07c905285572d6c6a481c11a960aac3c6495382de355213ec667079213e421a422d84060a84116827d129f371c699492385722c0a485c72f121516262c48a2d17e2164c2c68a1a923b162c2c88c0e922f3864681815b1b9524462e28b2a92171cc43998bb2920b2204479c8f319a5240638c902a8277070c09d48fd80ca109244cc0e5113123ee02f87190e360f4c8f448f78b062a82479cbef18dd23ae5f78c7291bf1c0419e48b389f622ca466c4c7238d232e71384df118f006421647d98fb2098c12e8d0c8fb338ac1348d148b531e8c11b44c984ba098c68840298b5200a426485a90052342a33ec559089228422d4c26704d2097468944c984c23422241c0591e1d09d626485a92111003e007909f04ea19f4912848306f2232a33ec67d0e62003c13a88c70e1e22ac43587d90d26034c479830d001e1a4c466827911d5233633e84890146028477686e11cf5232e4b28116918f09d4007802100621a4433f88c7046a1b0489290eb0816262213ac2750d86)) (q (ReplayFast.packedGroup 6 0x17842ce859f1ab61ab42564139819a358c0018d5909ee04ce3a98d6081930434015802f02760b646a989530191043612d80cd89f60b7c0018d5900da353c33380f9005600bc09d810d019a084c4a980e31aba354c28184ff1aaa35846ad83af195222a2066c0031ab213e40368d4f0cce006c6a381c7012e01ac06287990f363dc4416848f1aa60984066410d8006356427c806d1a9e199c00d8d47038e025c06280f906663e8c0018d590036351c07c802b005e04ec10980e31aba140c27f8d6110d2356a036c03500da04344a991211aa504360c1806d021a00d414b80c8821b000c6ac801b006a13e46b182eb021a095a064c01b1a8e025c0e380f9018a3e8a036c1830006006c015802f027601b417582d90036000c0c1806d05d60ac46a381c7012e01ac06290231e5a0c2c45c406d8aba19bc38381128007080467680030cbe0324199801b1a8e0314015802f045a353c6aa8139017e072c0e181c7026635846a58d490a1a0ec470e91611aa2354c102825f048a3e343bc806c827308b46a7820119da098c01b802f0056008c00d80c9018a000c32f8243040233b41a183330276355409c8d53075e0e7c92e88a11aba084c3188d511c3a462a09cc01b1a8e35541008ced0006197c06280f912a6097c09c83b11a96055c8418bfa8273000c26f8669018a090c32f820119da03241a18333006e008c015802f006a04ec62c813886870b7c1728d531aa2254c12f8630845b000c0648333006a19b47e489708403000c21f8201003608b42a785788487139c001802b005e04ec0718e7105da13d2100c01b19bd04e68c7839e80db01b404240038036351c07c80370272110c1008d5d08e233b475080030196030c7dc8f790685000e01b8139088608046ae847119da11b46ab804500363a842228d4701f200ac017813b048635840e58fb900063cb4077877f01c6354c04182dd1fd5090e09c802b005e04ec44a8bf11ac5080609c801b1a8e00ac017813d1ac208040e18d4b22c226ec6a94201806e04e400d824319da3a841098443088a351c06280f91f72000c7398f2d1ab61dfc1008feb0109090e36f8d631396265a09ec54f0036174c2bc4003806e04e422184450036351c06280f9027a3ee47138f2d0006366a09ec01b1d4104e600d8d47018a03e4273850d0a0e14046b08d5b1aba072c04d82131c4e351c6398ea119d9032600d8d47018a03e406484e70a1a141c2808d611ab635740e5809b04263e8a064c023027a03247878cec819303246a989530036357c75081391e5a1dfc23590ca827b006c222813d1e5a1dfc1218ced0192354c750895321950d0e2368ea10faa355a100c01b006a316427784ed1ac63584746820106460db48bc8112848711c46ae86e50192354a003c081000e090a09ec01b1a8e04f40e18d4b077e33b409cc01b1a8e03e47508138827b006c6a380f90279032616f80c8861700d460342978666094a086c3232315006e00d810d04b70bb46b1410d97a6006a066d0bf215901b62358d5e803700bc015813b01c603346a7810902160a5c00d806d04c2354c6aa8d3f075e3cd4185406d819a353c14b801b1aa204246a4810d00da356428685070a1e35842de8d5b1ac607242cf869b06862a72036c51d1aba03346a7829700363544273806d0212352404b80c504b6358c288850b1ac2356c0e4896d2029096e10284e70212352406290ad0cce1f5c318882d0392096c6b083cf0a12356a28ec2970036354427380cd1a9e04246a480c5005e14043d985031ab2358c6b08667039218c214bc0cd1a9e042408682130562357428184ff0b7a0a5c6a482131aba13fc6ad85031ac2167c2808d630cea353c1098d5d0a0235643338a9a852f09840c6cd5318c2355200dc01b00f6355200dc4e7019a353c03681091a92025c06290230f323ec43cd8f991ee23ebc41a82971ac6063428384ff1ab23574333825b003642b413084919aa6123e4de831084b7139c4b6842e831b04246a48097018a139c0668d4f00da408c7cc879b106a0a5c6b18fb11f5e03e401a8d5b06860a741b0818d1ac214346ac8667079e096c21743439ab6358c2738097018a01b43cd88351f621df47d786991b820d0c2cf8d610a1a140c6ac8d5d0cce0f3c217851d09190d0e27380370046124424783cf079612bc6ac8d57084211142378ced0686098c042429789ce03e401a850f0a22142c6ac8d611ab6167c0c683cf052d0b6627380e285ab1aa438642b1805600bc09d821301c614146ae40cd92c6033214bc49106c21f22100c0351d1a1aa457540c5818a1e4406282cd019b00d412740c9805600bc09d80e2818b04ec01782cd018a00ac07140c59a9e0b646b1850b1ab6143c6ac83cf0a22358401589cd1aba0b546a882d11aa6033406480c7018a0b3407c80350daa0a5c14e82b106c20dbc6a68d490402167c0c687b70f7a1da440680430bba33b430288b2939b0b646b1813b0a0a27321a1c14f1abe3a840b18d551a960d0c849407b868601ea50dc25f1b39272e287813b05c2003c4e949b985c23f124b7c0ed02c601fa3e7c2d7167d137e3708d62848f137c216422da23e1434597822d1a9e19b46b186df1aba003c038813b1e1202346fd9009243a48f44dc422d848e08b46ae850d077e352c09d800f14361f3c16689d28f9f2cbc32f85751a8e) (q (ReplayFast.packedGroup 6 0x254e282813a922f3f8c5a586931495232e2f392168c3b14bc30e48bb8b861b0424b840509c522e62828532916705dc04848a98bf21b547ff48698c4a128407188358bee2442415c6cf0fc21ae435f8eee8fe318fc321829c8fbb17342b247d78af604044ab4219852608623eac379033248223e9c5cb0c4d1f261a682e921650d6624483590d391ef635e8ef880db1aec036479b8bea36ba3ccc5f50a9636f23c9c04b07ea402c056421384261c1c64a47918e2a26ca3b5c1c303cd1da60af8c768ecb057c6a146e382ba3892354c5ef0ceb1b643aa4631881644922f4c5790aee052478c43078a120c1a2efc59510a2214c41187c3085a032c06181e68bbb13dc301842d240216522d7c8250ef610b4061807e8ae309a4325808321b60fe228ec4ff094913ee2588ff889eb1184273cdcd1f7625ba26fc15f18ee3dd46a144c981fa1e7a245c4f3091512460dc805b036d123e030805d0375114608391b0819b44cc066444b8bd2244221ac6bd21c910ae1b785ae877f35ac32c43ab8e2a3bfa1a1c4c91a3209a4717430b86fe06da183c3d309590b9e1b181e11eb10b66289836285ab0e742f587590b963fca168c0a300ea0bac8ea42b189fe131c2544299944a287a14bc0a30a123e1a141c52b1e2d09f60ec8f6682a7054c13e8d9702c233ea13ec15b02aa33d2131cde1122d09862a18e6a84bf412c195425b881243d212bc6c30cb5091e89f8fa4848b1fc4913424381fe369a116c21b1d91084e24d8d7e831b1cc4389911682db1b14571413b85da3e3a09cc4cb243104ce0eb8b80821b03d421540cda2562fb2064c05f16a501ee35e87e080271c9c1ab40038006084c6ae4003819a000c6ac80770a0204ec0078e0e8007004c0658002802701ec6a78665031a0b440868ced04be254c0b6876480070324039801309e2000c6ad4013831a01ec6a782d1021a33b412f89530cca004a001c0031aba0434676813b1f4e05b40c6807b1a9e0b440868ced04be254c8918d6305ce19946a88f370fae3e3441687790862002450d40c98852063403d8d4f05a20434676825f12a604cc32f80c91ac6003c09c84f71ac222546a290f28193063403d8d4f05a2254c0644133831a01ec6a782d112a604cc6b180c989f20322099c18d00f6353c168810d19da097c4a9866508b21dac6ad8a711aa23cdc7c687791d420212001c429031a01ec6a782d1021a33b412f8953027615c4001845309d6358c0998d5101420b9c07180731a8e091445d822c826701ec6a7810d19da063412f85711ac610a400182ed048609146a38dbf013e35240e48132848b072c099424380f6353c04c84eb021a33b4229818d05a2097c4a9822d80d20c1a03dc07b05d603360668d6280f701d409d82131aba3e9c6ad822d00f63562116c2131aba01d409d8501045901ee1098d5d00ea04ec03d8d610a0608b600780e280f7084c6ae8075031a254c0868ced0276003c07185051ac61984169876b00f63552109c18d05de265a03dc07b0396351a102c453132908060218081a3f202020abc2e112d5053606c8fe8827311643b2410d8272197c086814d1aa5043609c865f021a35640668d63001e01c409d86e51aba141478480e31aae0bac173844b0792353c6a882611c923cda09cc10d1ab204e46a78665019a358c0078071027605346a986e504c235742828f0901c6355c173844b1aa21f4c79b414d821a35640668d63001e0efc6a58071027626e417080c5062235740718d5b0742084c27584510a220f3c6b0842f038a18144148faf0f8a21040f58523029e3af409ec0591e7504e60668d63001e01c409d82eb15e2038c2828d5d13121b94679410d819a358c287800f00e204ec70740cd8dc2063200ac2db181d001e27581c302b2113c00380151195001e0ac844f000d031628582e113a5001e0e18246800735646a782d100de084c27386e31ac6142c2888d5b1ac2026c1e7896d1f16000c09d81c50396352c6a383bf19da3764415882d1ee21e0c0428007029e0ccc0a6406d8c72196a00dc4591c3d000e62c8037000635640368d49021e044400d84e709f213dc2788d631ac2356c2d882d50959006e015802f027604f46b0813900363c846b1401b827212440018d59021a353c333813d1ac204e4066801b1a8e0314015802f04c2004c0e18d4b077e27b467685711ab904e60868d4f0006356409c82ed1ac6199c16f82e51aa6354413086e31e6e35743eb882d1f5a09f46ad8f031aad04e612d806d1a9204f46b085b11ab616740868d4f000635643338fbd0d360b946a8410d85d200d43c8824e819b00ac017813b0426038c2818d5c8193199c130801380260a6421a406d80da03346b1802b005e04ec17082b101c603346b1801b1a8e071c04b80031ab201ac06284e70a1614143cd8d5b1aba20b4064406d819a358c00d8d47038e025c0018d5900d603146a9895302721e6c416806d0a1614146ad8d5d01930f3c4b6842c80db354c4a9801b1a8e071c062809700d604e43cd880d0f261f740648d55066604340668d630ea635840ab8d5100da353c102801b1a8e03346b181c7018a00dc09d8c590e9e17842ef859d0b3e356c25684a50d321a941418361073e0ec41d58d4b0e9618142618d5c82af006c6a380cd1ac6354c3a98d6112a6071c062809700d604e43cd880d006e) (ReplayFast.packedGroup 6 0x36613183a906a619dc3fa80d91226242433d890c81b300b400f87f50472036403a8071062200a2437c11502f11fd633b826307520d4c3fa89130cfe24323fac6930fea23d413183a906a646ec03a8071227e00a44ea82ef23891fd600f802d046a33dc361807307521a4c437826306a61fd438c91bb01b601dc38686550a6e102c4cc857d0a9635d42e989b50ea61ac477b89d48cef01dc03a80730afa351433b486f8e1643423fac26307520d4c347c98d133e23e43478685130d1a3e4cf90bb0d1e260a053c07700e2029a306c37f01761b14165447782f2359c23b43a99fc60d5c131c89f0752098c86788d284c7233c43789070752098c03b807500e601c42be881117da174c0f08115125a15ec89e894d1c661fd4438847d0a261832437c12917d90ea639583a912720ea444f88c510de233c483486f8752227c45683a9113e23142c1807700e615f45f685d3022a21ba456c1e1102223121d4c89f0e5601cc038892b022a34e40be807700ea239c46d83a9115a1c7c38e88c911c233fc33bc7530ced22b668088d70e62481a1d4c71300ee01cc1d4857f1192152c76e88ad11ad25060e281e6919f01cc03888ce92571cac03b807500e624ac2bd8d01227a26d44ac8731063524ae74991690bd6241a467c1f902fd227e0a7807300e200ac00f90cf025e054a1d4c07700ea01cc89e857e84c70ea4131481180e601c40bf426380e601c4131817f119d098e039807104c50ea6395898d11ea24ac46790cf03c2267c4bd858b10220ea44a0481199fe267c03b8075074a204444f86731eaa1c744c3492b8e5626340398071137e25ec4ba897f1256474c0be497592ea267c4a08d390e5626344df81e111ea25fc1d4c92b1dba229440a90e10752086c1778b28937f07844cf8d7f128226fc5f64d7f80ee45724dfc11511ea01d4038892b230e26fc5794b2980ea01c45944d79a19e43224bac07300ea44f403b85eb1bcd23d647a8fe30d2625d26b2c29306e5106603184189ac71afc6e287050e121d2c3a78cf890ef1a245f5455d8e121c2c33988770ab92fb6038807302f91486290851f17391bf62059232865b2fb419686f70dfa46526b0c0551e1d357e04f91729abb1d843104d099a1244b4897868b1501108e0d981171ecd10862118dd321ce1d1487584208847108c20f86c121d5356e7ff839e827f015c09f8f0e967b16b42848b3c827f081c09f8b329ab31c443898c1a815f13a425985231fb202ba6aac5c70ad9354e6a28fee9aa315642ee4ced99da15a21fcc559009e0fe2335c5530cd52bbe3cb854d235119ae2a8803a827f04fc1038057047218dc7f742838d8a0a0a09fd037001e015c480820700e204fc8a190d315de43a209fc057040e01c4007813f08de354c6a888ef0cd624045754d53840e44c411c413f88de04fc10380711aa904fe007846f040e015c038813f049e450c1758d53205504fe11c813f11dd355e51e82ff14e5355676f857a95df19445774d538ca219ba6a8c057205525f631786cb12f92e4e6e78b9302b9353e35f864705161aca6a6cd4d1ba207046e44d4d838e070c6f84b2f965e3c7a56ac5870b062b526a5c059084931f62a58578842701c40c185c518fa084c6a68d4f014604ec2fa85b70e0e352a5b4cb690005352e6a586b29a9f17142dc85bb0e0e1d4c35c4d4d81aa12842dc85bb112a1c1c35c4c7d8b8a01c40508c7d094216e42dd88950e0e10d43588d4b8e8e1afc3b7900320c13526797904082bb0104076815d00f9351e5f6832c94a7294c52d858314a134fe05d86c51ae134ee28590a09a4b39ac3838c289007060c4014ab58e662ad268dc40b0a2915962a18dd322ba33b41e885649a33160c8434d1389021f8636787e09a232bfc01d864722c51bfe39986fe84af18dc12b480390060e92535c69314d534361ab817a9a1717ac80381d1178517b62f6814a9a131a1c8974b2f965e351217ecb8705f933d667a87c29a0b3c3459e857a9a07034c57f8f9099f7025c2cf84f3019d33d63d5904092a70f744a990068f5b1eb44944b778b162dda679c1411a891eb65ba85e323790d9e1b3836520821eb479b4ced824604ac01d4a2583822892415c63f10551b8e0e086e289eb011427a400781ea001a66fc09922c9333607790ca9953074c6ca4b2d806a2cb20d0c5cb03412ece2588bb2932b11a44ca496b8ec225aa63ec0711be5083e275820e818b028c06244938b7e124a63cc63f1cad31ce072902c98c300fc7654c5982d63f0a607c4ff1dc5302e0aa8e148d531d643544c078b82359228ac6bb0a29066e0ea819a97f703ec60546258a961892379c7150de52fc63878d0497db1c4c8e54b2d80462cb20d0c73d03412f4e0778c78970318ec91c4b4b8642483a59fc5c523b12bc635886b70a1e453a571c70f0e2a2ce253dc46d0ba9292e84290fb21e128b60308f62944b039c0f34a1f85463dfa221c671088525ce27f8972932b010c13489949437075c73843b7875a0edc3a549ed8b623c8a4e9d0dd1d690ba6174825489f714e444b8d7d10be13ec2d049cd8bea170489c91c71ac9256e8f18577071a256a4e5c54518f9271e3b085cb06fa381a4dec5c91ed926ee36283da9367172c7a845a38a72421c2d18997822a271a4c4c43f236525c621f921492db0f944c9496b8b9645224b1c71921a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c05e468595421a146184aef892202f484b4ae98a9620d214cc2990d0a19ec48e89e082ff05ec0bf81271e1d2b2e894803a924f1c6c2a4892695570e6c0714a87a05e11e21c9c3910726038a516c34d072236fa05cc4ab081a02e46b8495386fe0b222b5c9670ad517960ef80e2849b1a1c126434b8a220b84071424d8e4643a43918d09049a10fc2f591a10afa0d2c33945b58eb2254a249c5e50b6a124c311849d09424732126c24d145925ee12586728f231b6c555424d87160e5434987230e1e34245548a631c2229b4399824d13c216440f18791136e2a3c3f58a86849b1a4c007843f1eba05148d38a8f1a8a45a4339866f022a0934125851112f623fc043817895571b640714a7799aa4722516c6931541286e3978aaa940b1a4c54749d58a9a190244dc5d11135271e0a8915292730f94702487389461ac2403c37f100b02ec2e881b88fbb1ce435946d383f6258449c896a8da317443ee46a38da21b4c071464d842a0a6a156c62d100a201c43987e510fa193415684b50d4526fe38d8d0693730f9408a8ddc92a7254c3aa49b58bf6038a4d7c9af136a12cc2588d80936b3ab425b8d84935f361c75c84b51d5d26961c5923f0de9267e2fd867480eb01d40dd49999ece425a4c6d1dd1c66086c08a89879c264794306498386fe02ec574436786fe0d9a099c1331785007e00f8d5e8cd7007c3354953803e254a4bfc01f19d925ee00f8aee8acb007c2b24975803e34424b3c01f1459257e00f8d0292b3007c57842fd803e0bf2434c01f10d1253600f8a1a9273007c4e343bf803e0efa14bc01f052d114600f84509263007c7f04641803e19022f4c01f0bd124b600f8fa68193007c064492b803e26e209dc01f0275249e00f8b229227007c6b5490d803e463a484c01f1edd241e00f8f309207007c7e2427f803e09fa419c01f10650c0600f830091ff007c8ac4625803e189247cc01f16a523d600f8b668acf007c2b3428f803e0a3a478c01f15fd23be00f925c91db007c6cf48e7803e23ba470c01f1be5209e00f882691b7007c7c348d7803e39c2469c01f1d8d233e00f91609197007c66448c9803e34d2462c01f194d225600f8894917f007c62640e3803e038a45bc01f1dc100ee00f803a8a93007c2a448ad8b921a7e00f869e88ef179c23b48a3878233e244fc6c51e65226e00f80bb1c26438c513827f0375224e1d1826f05de24ca437cff10de2481a41cc01f0d522f72408cb1717510a562b78294853b0b9414e47dd86fe02ec51381bb090248aa3d6c63f17a91e6e35e91928e4b3f8c68443678d8a02ec1644339863a1c7c19c8edd0676162c1b346f5803e2f72376c0a503651ae68b88c791e1a20aa353c63f0d9e1ae234fc95320c51a3e1bb8d628ab71c2c49b4521803e19ac794803a83fb16fc0fe4477a2ae2cfc353915487ab1c341e0c01f116d07f600f8d9912a60d3a06dc0db0d2e07f21ddc5f518f90e9e3678d40869f179c71141fd8e623f8c5f3869314ed054e367875481b7007c39980db1732257c3988ba10e5e2e9c4548bdc81b71ccc06d8b10829b1afc3a540db8e66036c7f18ba881b71cc43998ba10dee1bb40fe8b9f02a6151450280db174616444d28f55022a22742b4883907ca17d40a641fd8e661cbc5d3873117421bd4376855503fa2c5c3798f5504362274423855b07ca01b45d283f1074e2e7456580bb135d07f63988733174216fc3ac853d140a0e843cd8d0a82a71cc43998ba113962e7a0a6c7310e662e842a2872f174e301c6de8481173a148425c40db8e66036c5d48731174216fc3ac8a050a7a1eb45cf40db803e1cc43998ba10b7e257c4a988ca81b30a242e880bb01b20f541ef83bc81b3007c1bc803b06de2e1206bc01f22aa36ac144866a814f1d5436483650df61a7a03bc63f0d9e45343594075970606f2039c7311de901c61a082e2805b100c3ee401f9fc6007a015c3c907e9007e0168d79005600b445f807300e2054c0a6801e805b00ac489802d00561a3a016c01f0056036403b807101ae0f041a78af3077611f40538513005a241c2e589631a6d007e0158075003e244c28980d900ee01c406d88cf03fa0d3c57988ed11e211ec18b8477014e1a3e343890888ef0f9447681151a8e23fa06dc0d9120e0e2c867802d91e223fc38f8583216e3d1200fc02b122623b445f802d120e16448678d01003e23fc48180db0e4900b606c802d07630e2c1ad40db8e3e23c203ac68f00ee01c423e402d8ec20df47d9402b805a1a4c4c6401f81b201dc03a8073003e15ec1d8913c803f053c03980710056007c0978b44805b340469c80db005a03641a78907219e204449c892d124e24c42c18edd113a228c42388711a32446c08a83e500ee01cc0388476902346ec34989b5211e036434988110fce0e1c4b3481181b2036c0fb807300e221ba06dc02d115a0d6a016c89f1a7200b448390cf01ae231446988e70b06171446b87310a7222b44648edd1126226c31487f924ea43cc86140d781b207dc408402d81b2035c1d880d90eb601d4038802d0fb1035e06c838701b234e43ad837d01b6035c03b8071005634048d68f670e96425c720847c805b007c016823501b20dec00f802d0fc6435a456c38b01b1098e2e08dee81b3098c06c8fe306bd1fd6275842c8cef167425243a98b3a062a1a9c6c307b5) (ReplayFast.packedGroup 6 0xb8436e4b7b96660d325a7c5c512c52cfe4898b3e93ff24a4702817316ea178c1eb89fe967718341b382db1909125e30f9137092e065c01d4b2d9f8e2d3a591c0a1162f027481d4b058e321b0c4d542d5a10e446c08a82d49603028404e82c895c3457c68a4ad5967615f2569cedb238e44e255bc0f100fd2abe11291dc954b18348b58366953b29640cc891a95270b248db82ca950b43dc6148a83825a049448949b58902187a2fec5fd1369271e07a89c6906703844194a3f81ca28fa532c637164526961c389a481af255406b4a1f81ca287a12ec4ed04b91f3607a87cc91db24c447649b38ec226ca52cc037165924c631d893094af1c3c6ac4a558e2a4062529c72f2041294601b8c128ae3010c2b849a189f226820f6c0ed03d920ce06a8832947f012c6c74a3983923cfa434c54b10d113260b084c8821b0714086425d838a0972433c4f710cd286e38a91f08f9b13ac3e649cb81363a0a3cfc1610f3d263e35d8b0491a72c045698ad50b1a2b82437c06308491b4621f854312ad134e1cc839711a50f762fd86f4867307ec2e58b8f0206425a16ac3e50da100961ee867f0d2600940bc8a5705aa1a4c269802502f21c8c5288a3f14b2294c43742d589a60b5419c44d3804a1a4c343832b82f22952012c687004a0cac269898f13961a1c269872f004a30f4195898f0b820ce40bc8b1689a70cac2e7802502f20ce459484d293ff06741b144d3956e2d0a195c0250d261a1c50d802506560f7447b432b8656009434384d3174e3062269c0250d261a1c3918aa117e23842195c0250d261c8c54e8e10804b009419c84d306550096195869307ba009419c817914ca0cbc08b402586720cac8cf869307ba1c640bc800f0e1e22ac4358ebb04e610fc28d832f05d615743648117049e009401a8207243a19041f2854b1472160c5498a8313fe2a2a51cca8514722a945308b7b152d09de13982770a350cae19c867f0d260f740bc8aaf0e5e09341958bd487bb172c19c800f07b92fc62c1922097ab1c7c5519206971b2e34579843b130211f40b58be487bb2bcc1ee4b73857202f254ec71f244241ec39881fd153927fe244895c93fb27fc2c1859113f90cae2078a57155e1cbc195486f8e5e21ba579c52916e62e32195c70f0e6a0c5c3fb8af306552e9e38f907a973f14a437a4a05887614c212dc11504b523de349868711ee28125cec5030a0a356a5ccc5030a612e36691906296e710fc2f590630f6615f2197c43f170e18dc19782728e0b1c7c38e8b8c8abb1c142ae4b7181c636fc2fe857896c30c748234a658e661cbc53249ff93fe162c5b84b538a724232594c5cf1eba2c5e21f85430fae374a583cae90a9627ac8c84ad98ba62622548c17915b22dca1f7c3ef09790ce619c8a7c913b0504591476382f219fc5b0468d801e173c39286c3170e2e645cb856686732a443b183390b9e1a4406d870f0ee222742a18f5d0d1a27c477e92649523247c19c47638d221d8a4f1cb071a5a116475a433993c618dc19c92690d22036c736821b02f21c3c34987fb9bfe293a19cc3390d221a4c53a433995221a440bc80db0cbe1c3c00787710e6a1fec44e880b0d260ce4408c5cb0d3d0ce63918ac7022e0ce44084a91a4d2278c34880db10df1bcc10d886f07ca4872537cac3083d1d8e0bc8762946b26cc5818b8e93c71c8c6844931880a48ca2b5cdb301620b7636a84a4857b3f6c16e428f962e42e2141c6c30e32102c4de82bd0505092e10d86f282f305e4125824d8d262e9a125c24b24d205e6126828f02f20b562e784da82f30a3c00782d513c6093414789310816003c209840111e228d42b58145130229bc0bc4a358d762d4a0bcc56b15460e2c51a828f028a2604498800f22ee2fc408a88150de205148d3846f02f207841d24931851e003c49882d587360b52498c93113c715ac5518693152238c44f14931849a14542b5828f028a26044988a6fa0c60e6c36e49319262086c2b58aa30de528d63498a6e92630a3c0a28981049a003c32c8f1f0de317f4555456b851e092e1268719001e18dc21f8aeb2172092c473921d1fde11ea29ec6c116510a3e53e824d0e32003c31b8aeb051e150c5a5853d080e2e7229ec637243a19548b3856a851f28d4348869314ea0a3c3788a78851f1a443498a75051e14f45ea46f18d22036c1f285831fe21bc48f0428f828a093400785eb0d520e6c1ce828f0af21a7c3a28dd6851f17ac3ac828f126128d612686370e1e195436186910d26036c51a838b1d522e7a30fc5f50c3d2bce10d8af297db172c3b08f4a97bb1b0c7404b5396a644fa548c67f15212f5634889da973f1a445cf4ba78cfe29225b3c03916cd2bce32c865d0e0e45b2551c6930cfe2bcc55142fd8d860bf24f1c67f13c529be33f8a6e974b23c47b24b67806e009c7b486c316cd0b7612882dd05852e8e070853094fb1a4453e456b8e32003c32a87450ad52e7e3498a68973b18dc20d89269733008c20d8b2f172e1c6400786550e0e15aa5c2c7190c722baa5b3c00f11ce244c32a4b538e32003c31c851515d60bf43868413160a3f946ba850b0d652d16237813f21712cfe4789162965f003c32e86570836244a3d1c7090f452ca6007865d080a23b23d1c7a30cad2c8e31d8b2e962f04fc23d4b1187fe159a57fcf5d151d2bce2c18a9095e3)) (q (ReplayFast.packedGroup 6 0x3d2210fc78b09e6026c07382c52046079410f827105e23baa572c3cb096a122c57280ac8bcb140c2f241138e0e1c240894cb99bf62d1a5b4cb691a01026604c8cb89c7f244c9194667816610cc75886671cb508fe1bd823e9b1738fc74e82a71b153aae8778ea721da483455d4ea7955a43b457c4ca78066329c4ea4dad86fa1c643ad8dac9d43395c5d342f985f20aa274fc21b227d2b3e17d82a984420aa48258b14947728ec53682fb159d3a56010808e9abb08cc118803a93fb35744fe8b790b0a2e2a749c0ed01093a36037809b09e23ec2745c1bd0372040c7da4b45968a264a741c06500be2a4a73ed19b201d11de3ac84769cf7103c0364e798d361b9a739d1ed1dad088e1118a5a9c9f1d847274e71a3da3baa727c7191c9d39be4f782791415277e21f87d693bb27e45a085851661162e4ee85910b162a324eec9dd0b06277a6aec9fd140516fe2f185bf1ab939ae2b78f24857f01747e09135057e18424cec21b0dfd22c627484b11161231e7cf882309ee231c88744c389862672734c2870591395e070831085830b8c8a282c09ca72ae429945498a9215a2727c6c11dc9392e3728ec29c93473c4f74e458a2240a2721ce5d09ee39924b4c96913ad38c638a8b1c94770c0c17f8a3a92bf104c200895f11cd38a601b80bb1176260a70cce191c5138be46582ca9c531b0c0368a929c4b1c64383863b1bc123b65c3803b046623b26f0c8f11bc200ea4afc149175a257c1284e238d8608cc70ec41b0cb93866361863d0462196a70acc411b1e25425f6c6bb17d923160c188c492b3141c4ac4dad8ba24162271c4e30a692da60018b69054e36b25d6c3231759241e70389069c1f173c09684190ad1381e09684110ad1126624c8a269bff05244ba4dfb8cf22d226f9c6a31cdd0ab613c82ad06d100ae8f5802a9623028404e82c6920f2c444834d8981760dfc2e88e131bf606e2697c28b06cd22667ef8c608ceb362444c8d2e886b1af42e88379086a475c6f94435833210d2290c5c513d6148224ac49501c517e62fc86749bf7040c55e4df99be2259a6b8d1b5157a35c26f9c49b126d37c601c9182932f1f9c4cb8d32933315fc4cc8f66943708dc03b462b8c56286a685c6cf190933ee31f8c7d8d9e465c21f917c95331a4c54c4219864a08622fbc3a71a15050e0a185f6893b00cc24e42198c8e086244dd22518f9151e1bf889a893f191424f402d8a8e00b205cc0270171260e2e88982946b072467d489d8c6e22722b8c76114690ab611482ac81b3028406c4521969e1482231c4630ae101de6d3807695b71d6c56d4d87837a040c5ac40778e4605e401290e91b0e1b3c31f82e300ee1acc39f9074953b1b3c83144938b8a2a72225c9610b96124c2254def8d0e1a4c51d45f78bee15f26f3d23720dd2d3e04f80a30b7125e61bf8b4e888f111c4bc4de182921f22033c0b500cd02be07580ae970b48940368b851bad25fe2a1897e9bb717ac4b54a838e0e2a0c2b44bc98a86101c5e48dd78836101c59f4af18b9e008c096807493332bc44cc457f83f6172c1be8aee8883275401d870b088215fa4ccc1fb0b960ce44cc4dd18b8a372e36187191e65372614985669b8f267c37a4dbd86fe36f2582c37f160936f638c89aa937f1d6c4df4db18d8643aa1a7c6a90d9e1f841a790a09b5f1b0c16549f38a9e27ca6d3d13f0049358e23c87249aaf358c6ab4d9f954e279c2c28a948f3718fc3cd8d9e9b4b2eac2448bb49b47400c23e4d9f8c7e01dc38646a781420274069905c80ef01dc59e86a69b371b3c6d94d99a44a35e26cbc39d15553656511848914312b5656a85769ac70c0c6b14d8f980230ac2448c409b0f31e45544d8597822f442448bc69b031a2c57c4d7f891e41826bcc6d70daa038a583cedb0bea2c1a6b5c68b1511359e54a868b18352dce02e8b72842b085414e4bf797fa2fdc2c28a189ac70bec568443d94ce1a2c5dc4439887210f221ac49b0b8632542dc87070e9a10d26afc4ff0a61356e28a80249ab30e347bd4d478a56147269fc5d11a7d342e3ac86cf234a054c1438d0a94a71b2c5294d4190fa238a69cc53900e534de17f8eea9a6b1c4481e4d2797723b6457c4d198d6e1ac436b8f7a85bb0b7435b4b07a38e2c1a3eecadb0daa1f72688cc1b0b0a30d2685c5f1073d341e399872f1779340e35986b50c8a129224fc49f140b1b54358447f940a11fa102c043040934065b48da290e7274c05083c110e600ea24bd01d092d33fe5f98bd709122f9a225c44b01c5321631f8e6f1dde19c2618cc850c41138e8e084e292d3249413c896898533b546184bb18d2230a256dc6d515b52ba6398873317611276574849d0c4910f621e863f1d3d33de1f88a2099db14c423a4cd58a123ffa0f4c1e90af533262b9834c92f3028c04e89af12f1329e220855c990b140c29749579e72255c01b8ef08dd31ba401b84aa98fb18e435d8958989b18fc4ead18d13aa00ea2c9c59313ce16344ef45938b26163c5534c3d8a1e3ffa618cbd70a3e2faa24ec49d01c5114e2298d1498531a245174c199cc6056c6ea4c139826198c3328eb6982739743308e6688a739742298e6093a71acc35a80a307810a967158d73054a3932226c5010a65111e4e98447089a34b2603c4150a692fc65448489153d2f5613c8a52888f3aac2238d26974f) (ReplayFast.packedGroup 6 0x244c05b8e6307a2120c68a846b036228dc53a8a790b061cac54041b1861a0384170844282ff018c081817f025d00ae02681b11cc2398c4098429005604a4509402b836239842328d151cc6204c0158dd5085201343038e0d033a37dc8208f2d0efe14a6639852888cb204c6b0442988b6119c72d8d15040b018c787402b9cc606c473084651cc606c4730802b1cba204c2aa804d0aea39943008a130b2a059442885e71c1900ae4098e63036239842aa804d0852113c2a18a51020222ec3038e0d0116069c0b28f7d1a2a35cc468802b007e058c0968e5b111e397c4788c89040929462a18f5a93534104498c19d1bed22ee73181b11cc2113c4098555009a284c2ca816710aa32bc68a4833a0823752015c20f009612dc0154813825206c491a840f0c3a062439590e88c3b04f491a46198cf219fc51744098c921c92180c45d09620f2c866877a83630c0429a84090c32397c2228e5b079615540268355036235cc02584b507ea206441088230f0637646398e5d0c3711c468a46198602357a204c3011abe10242398d15088a0c0453d8e5d1cc6155472f86191732399230cc3cf009a17740b18e0d0a53069c6b944098a6a0c0618089a886a3059c7824301882a102439242cfa08237da0d4cbf91ba9058e22b8151879e13c486c8c72809b053c0a88e0d117639840268d151cc630640b081cf1b523df40b181a903fe0d442c48543106614ca0d4c1511c1a22ec730804d1a2a306473181611b52058c0a781010352328c30982cf033a2dd430a8e650c3637dc4098d73007e03948da8abd1cb62b9472f84c30a390b3e30c861b0c2a38142a184cf106618720b1c1511c1a013468a8e6302c236a40ce83011caa0544706804d1a2a30640e788bb1cc2058c29488d71c9a0b3c30a8e650bfe398c0b08da9102635cc0728069029e37dc5ba8a351cbe29446a3416382a238340268d151cc605846d4814f1832073c0ff838b1ef9013645d8e6102a2383449886151cca398c0a78f051cb6058c2388e5d1c12209440d9003206e36a40268e2a92cf400c706493182a2383449890031b5124c673188bb1cc2053c7828e5b02a2383408a81551baa073c6ee89310e7617444b38e5f174624b24b3ce63102635cc0a784b516ee3c545fb4931829e04540a88e0d1cc605546ea81cf218e316440981bb07162d6a409c1511c1a3e7440981a71b5123b636f8e6691770c04335481390263452449cd15007e144c1e983d11cbe39742298c7a911f29441e88e5f18f63972102c0a31cba018c651857712ce0f5410284af1f3513be8128df8815f0a7c057430182a232247064163829e02420afc4ef09da399c1808e6482a3053c0b18d1502be37540a88ffd1b511e4e25b879282bf223c6d4815f1cc5223e0b1886591023452409c1611cc5201607f8dd48ffb13a472f42059caa38ac1028fdf00911eee6fb908b1cbd081668a8259040a38aa335c6e51ca9179e430825c8aa71eec648454788d6398a0b1c1631cc512661b78e4c88ef06ec1378cfc832f065c2a98c94886b10d408b434386863a8401444058c5e294a1b8cd990db902de05b8e1306fe2014081809f06e20d9c4988d5c86e302dc709837f100a040c24c809f01761c6423b8d5d080a22ec513906f06e246ac71644778c1a0b6c23b8310816f02dc2a384990e3218e43ed4499893218e461992251aba34bc01d4499880a12622a3cb05016e0a342f38e290a8d179e1bf85d1017606ec05b92250e3218e447681111ea502de49880b703f217443af80bb06fe1b0c38c8b8711da04840dd8197032a043c0888d3f0ffa2a4a05bc6c31b7a11dc2e8875f1572179c2a384ad102602dc5c3866b106a07fa409c4770ba21d7c65489eb1025151e23b8ab90bce00dc013840507be07fc06e90ab0a8d204e6ae8aa48bcf05b4513840b0a6511de2e88719113d0e8e2e281990d1d035e6fd886501ae2d241d18c430e5e0eac5e743a390ca2ac45e740d790ca035c61c889317762f3c1468afb05fe11dc6d986c90bce300c28f86e7111e20541d145e788ee36cc4498bbb0e9e48c223bc26f10ca2f3c4498bbb051a2bec17f86390d76204c3f28e7281af2d244328bcf0e2a172c4498bbb06f23074616819908ee3aa457d8f5903c212442f380d688ef224c5dd872f08ee310a60ec73110ca2f3c1d58ab186062ac25cac7151eb20eac39a81e105de1fdc709916f0c192abe1bf8a318e2a1ccc4558f590e6a20040f08a30912721945e78aaf06fe2d2438a87330dfe1cd410d87f710163d641d587a703c20bbc13789970e8a0b0a401c803022a1f9c3f687ef1002203c44987a69007174405d837f1c2606ec0f08802955f2bec6808b48865b1c4c1964a318fee265a432c8651d5925e674f86fe90cb2d241c58b951bfe1d6c55786c3137e30741bd8719135630e44bc8c2d10ca28c40fb8dad18061c5418e8733112e147c70187350dfe3c9c41e87731016086c08a8d330f4e060c13781b30586029417784bb0dce120434d80b118852abe61f8aaf0e224242557cf4f16920e2c5ca8aaf15613abe38a883e97db1c645f64dff9bfe3ab61c38bba9bff2bec5a4871507162e54399883f1e9e489c55845bf83f616fa680cd010dfd37ee61f868b156134061108ab08fff150c6ff85788d4703b450642f18ffe1a8a162ca89164e088456e42718b62))) (q (q (ReplayFast.packedGroup 6 0x1cf40dc804b1cba113c27580c3818622046ea40c383861dac12e87be8097018c237857502fe04a4047402b800a001c72d80090bfe013423983511e0a022c6ea81291c1a1dac3e187ab02fe0b3a004c0eb01ce398470681f91e09001e00380e501ce259c68a40079cc6001c6ea800910ca37dc02580050bfe0134230829b1b2228fc63984af1cc2397c3bf84ff0f8a289470686151aea2dd478685768013001c6ea83e5000a17fc0268ca3033a069470680091cba112401584af096e12d47308e5f1102345427a8c731cca1de43bf86110b62208c3e2863503ce1a9406586668057012c026829b10c900260ce8e0d000e375402580050bfe013400484af015a1e2c3e281e7038a0592004c19d1c1a027c02580050bfe013400480ad0f0a1e2c40b87c503ce032c0e28e650a1a413c4a688951cbe121c5954009896e12d4730802b1cbd001e00286d30096013400488290f16001c3e880ad1cba398425784b51cbe3c342ce802b1bee071c121402b8a02413c0ce8e651c1a13d430d852e801300142ff804d1e5a1f14820876b1bee067470640078792112402585ff009a37f47048431085a37647308e650cbe032c27c8e5f0c2a399c7068305053e32f472a82a314e23932002c04d194600242228005000e396c015820f095e131c6b9804b0536345423888811cba37541e480c3015a1e243c28faf0f56231c70f90411cca399c6fb81a50e9a130a061c009000a0134222820f095e00ac2638d73000e396c025829b1a2a11c472e8e631102375406180e721623834414819d1e5a0b3a14dcc7301ca3632107c0051abe00aa0afc4f9216100ae731802b1102001c004847b02be35cc68a8e5b034e383427a81658aea39920afc02b1102001c68a8e5b1cbe013451f4085859a038a015ce631baa397c0038e5b000a0024222804d005611c472e8dd9104a20a43c38f2d208237dc0ce81a31c1a35cc02580e721f100ae6ea8e5f1a2a001c72d8045001211140268a3f1ae6069c0d18e0d1bee13f44b74007800a0024222804d08e611b468a8e5d000e37540158e5f02a237646b988291e5a068c167402b9a2a397473184431abd001e00280070982357a003c009000a11b472e84731a2a11140268e5f000e068c0a88d72800f00ac0048005001e0c6c7068df7038211b472e8e5f09e211cc68a80ed1cc6111402680071cca140c0ee80e3059a1e52003c29b1b9900160158e611cc6083c72d8063000e181c70681651baa398c00280091cc2001c3038da31c19001673080071cc6181c70685190009001e1078e5b1cc200ac003831b1baa02142748e5f0146057c335431b80c605960808164810b001c0028e5d010a071c4984005800a39940e9820f1cb63984004804d08de143468a800f01e2038c1668bf9126102167318e6100121114026800104ba1de40428ab71a2902168018007841e396c7318e61001211140268e0d01ea021423788811cba3754275800703860b3412e87bf1d9a1b941d081b084bb208c7cf842d00323ee2042cd151cc238340028e65041e396c7318009088a01341028d73034637dc0e08c770f861eac0428832840b03d4026803f18e61dec3bf87870f8a02b47488a25095e1eea042cd15000a39947318e61009a068c6fb81c118ee1f142ba8caf1cb900167318e61001200146ea88811a2a08140428e0c840b00ac0028dd50202083c72d806302cb059409740858c02111402681c51b9a145c3e18853063500167308e630012111402681cb04ba34540428f9f040a3ee4706800509cd097609885d3041e396c12e8008810b11140268084840b0134102408581e218043bc8851010a0c6e349859884bb11bc2be420f9cc639842148e65041e383412e8dd5110213d468a425d8c02097407a804d101a1f1c3b5420f926210a47328e631cc20c6c6ea84ed0c020f940048445005601340e49041041e1ec47968e5d10ae20343bf85990bb611742ce859f1a2a397c0b88f390f02145414c431b91020c6c68a442988523834801800907ca10a470684651baa39840268d1508ba08143bc442987ca00242148dd508cb2204905442983863984731804d18ee1f043c387d11ae6068c67a8df6841f3524107431b809a069c6c88d7283630c4472a4009805600247318b1b022a00ac0048e63194a1624793831b062a3d94563400983621c8c73180091cb601347888e6108b6358468a845d0ef21dfc4118f9f10aa083c2cc8e5d0c0e15d470689a91ba906c63918f150e721cec0d88d611a2906c67328e630012396c026804508c206c470684290c0239840d384e2885301347318e650012396c022846103623834509859902ca21446ea82059f3e26a20d8c6031d3225ba004c1b11cba013473182051a2a115c21484af08863984275846501e23834004882d0f0614a2004c4af03623974015804d1bb210b472f80091c0201fc6c68d7288cb13ac22b87cd10823ebc3be842d001225ba221c04d09a213046b981631cbd10a60d88e5d08ae00ac0268bdf07a6397c0b18dd91ae620a40d381a30f8a38346fb8dcd0382399463b8af71cc10a6e7ca8dd8836300ac03183d1083e41e42e8875f0056018c83c83d1083e02dc0d88b55024238e401a802b00c641e41e8841f016e013421486390c6e1f6408b829b1b76326424389e48853328c3ed41b18056018c83c83d1083e) (ReplayFast.packedGroup 6 0x1554453829f053612bc8e3813900ca3e0c32882131caa087e1518fe51c99084e35d8b6482730a7c05281391f0a0a92056c2050f1a02b20a1c3d322163c32056ce61040a398c107819d000a36a4023804d015a12bc0a1811f0f3a1e9481a885704263994300859484270f4c0028da904e242241f98df70b3a373c1098e0c82873984107820507a602b425785551a961b7c3728e671caa142c69d80c5094e44fc0a19036815b398472e84eb040a398c107819d01d600146d48047015a1e243c78faf1086148c3e686011c1a399421982970dca304c1708e54833b113c0ce8e5c841f398c1028e61000a36a4023804d1cbe12cc1078d15043e1114241421f840a01340028da9008e39847318e5f0966083c68a8c7b0f1a3972107c467053508167308e5b040a116c73142059cc2396c02680051b52398c3e887890f4203ac2ac8d4300321e4a0d2c57502f504e668a8e2b009a395412c89348193001487f84cb07a63f5c02f84250d8603242e281391a7618e46d98fe70cad032602f84cb07a6109465180a31fae069410281391e1a34ec31c8d4f13e60322102c6c313d635740d7c9130cad069626583d304e244dc84441298c0a04a20d1c44f1cc5067622281a3090606720d1c44507a6068c78685ab034a25cc73041a58a26111400281651ba6016420f41a3888a13042418164833b34540ce8445034613040b241a39b760f4c7868da11a7a107c20e874500ca43aa0cec4451cc6119c7308f03098216c45ba8af682ff00146d480fd0ef21dec81a878703160724732850911c2233c0ce406b8556066a00ec1c3000a36a407d806b01ce011c04d804d1942329464885530f521eac79685ff0f0e3dcc3e19101023e047425784b50aaa396c02c8473083e2bdc1e38e65043e00720afcc911ba9055e0028da901fa013473181571a8634540b18e5a81e724b407982df1ca903ce0028da901fa07043db818b0b3a24b41768e67009a03cc0f38e631e06396c0028da901fa01340748d430c061e7473288230aea057c72e416387a60164239910c82af00146d481c10ed2398407480ed1b9a13247328e5b0aea3c0c72e859d08ae1b8a074c1c1000a36a407e8dd501d234540768bfb09921edc72d818b0277167478140e983c200140bd8dd51b5203f40268f051cb6350c067c3cd0f39025627f85ff014600146d4804702ae38340e6801f059a025405f82e50276233c7268e55054602ac7268e63000a1e243c28faf1f7e382472d83d31e060f5c2608df50d3236cc71088fd1c550256731809509fe028c00280cf01ca03a468a8e551256209c4338e5b07a63c0c1eb84c11bea36cc6a540cf89ee01bc7d880cf1f5e16747048f031cb5055e04a84f700de00146d4804d038a039c50681e7059a1f0c49687ab03aa44446ea40ff8bfe398c061c0051b5203f427b804d147216747818e5b012f38242eb8d4280b7003c37286df1caa055c733404588ba3fec458402b808a25ba004ce63009a058a003c4831a29001600280071ae600240d38be48013002472d80071ae6069c70681a31bee070400285ff009a00ac68a804501da079c3e1877d00fe01462308e628057001c6b981a31bee06bc02d800500561404238808f02ce375429780ff0bfe328c26384d51cbe1844732859f09e628e2015c0071ae606bc02d800519463974015852b09aa023c30881670af900ae0048e5b0792398c03780071ae6069c70681a31bee070404b81af00b6001465180bd00560aec15c8f930c2238ac7268e6500a2080c70488250ece2204402402b853e17fc0268ca31caa03cc0f387c31f5e1f2c7048e65057e184471582b700a2393473a82031bd900260038d73034e38340d18df70382001400484d102fe00ac031cf091a2900ae72e85ff009a03b40f387c30f8a1df40158e2b2182012e22b8e6280572c0c2688ca312460ad415f8e551c9a390c66f4009800e35cc0d38e0d034637dc0e08097000a17fc0268e6101ea079c3e187c70efa210c0048e5d00de13ac506804b1a2a114c74990c100560bd47158b731ca9012e73080091cba13ac0038d73034e383400285ff009a03d4731844f01850026004878d1a2900260038d73034e38340d18df7038200142ff804d1cc203d40f387c710861f0c3be807900123a4c8608e2b00562dcc51b402b895e132c3fe8522801300ac7304007800a17fc0038e5b001234540258e0d00c63984015812981ca013463982050efe39943e2894080c7018c6fb81a5009638340048d15000e396c0028e63013e0134094817f1cba115c639877b0efe1e1c3e28dcd1cca140c4a688bf033b393450f8e5482ff11b47c04129807e039465184af099e02b4308878b1cca1f146e64063809638340048d15007e039405280050b9617fc0268183144a06e43e187c10e7a1df43c38c73015a11142578c310fa5012e0048d15007e001c72d8063000a01340fc819d1bee012c6ea81011efa2dd40948e611126059414d84af0966397c05184ab21121ffc09741659cc200ac68a412983f2039403485ff009a18547818e651cc6397c0b18a350b3e397416688d90a022322025c04d038e012c30a8e6520821ea43da90a50b3a167c7818e5e809703fc0e3804d20b6398468a804d0ef231cc015c4671cc500264b3802b1cc200140038e5b0012398c05285cb0bfe01340f083630c4e)) (q (ReplayFast.packedGroup 6 0xfec3248237000a008c6b980110996396c6d4800b1bee03f425784c71cc201347318d43009e116c2ac87a510420fec3258e2a802314240028da9001637dc07e80231ae6398c02680111cb6011c05e9147004e34546a184c9094a1e7405f859d07d5011e0088e5b167a14240028da9001637dc07e80231ae6398c0268ca31a861e7481a808f1c1a06b402384a914b20f842ce818b017e071c3cf8dd51a2a0cdc0da408f800a36a4731800b1bee03f40268d430f42070426f8e61011e0774074404786fe328c3a8814c8023008c0648d728017011c7308e63004635cc0058e650a1216c48518e5b000a36a42ac804f002237540cf8e0d0c0e271a008c00b1cca16c428480231ae6028c00281090336067c0088137063e28b2008c0231ae6002c732819f1c1a16c40cd81090a12428c72d81d90146038c0238e611cc6014c00884af099a03144f68291112a274a062c45b000a36a42ac804f078e0f641fa8e5d103a21043e64011804635cc73180471cc2002c732819f1c1a181c2d885092146396c22d80051b5215640268f49209e0f1c2ef8e5c8017011c73080231ae6398c24080051b520134300806b033e38340e280cb01ea079c3e187ab181637540ea81090016396c26580c50146038c06784a6801703d4300804d038a079c3e187a10f7e028c24080051b521d940058011018a0214086406b9a2a03c403e404780d616cc0118d73008e2444496806b004635cc0238e65098e13fc73180a30902067c4f58e0d0196129c0678d1501da01f2067c053228e00ec1768d4e8197180c0028da9009a0f1c1e983d91cb639742ac84490bbd01ae0118d73008e399426384ff1cc600146d4804d21463c34252819f1cb639741e38e0d0ab211242ee4047898e028c2d881d904e20ac401b80270c8a3d9c05e8d7919f1008e73180051b52013405280231c1a011c00c8e6509fe032c6fb85b103b23c0c4968e5b0ab201ac6ea80fb026a12bc682406b8b6201ac0cd83790f722e8a065c0231c1a011c73280051b52006473180fd038203a40ee808f0f421d940ab8e5b0f823c0c3da83a8811f1f0c07940239cc6028c0028da9009a008c68a80e5011e397422b8c73019637dc264817f003204ec72d40cb804634540268e63011e397422b8c730efe21543bd881b0ef2208c240811f1cca00146d485b100323c0c72d85590792067489d408f8902008c08f8e65000a0064051857502fa0f7465440239cc600146d4804d1946023c1ec878d1cb6156400c84711e0e03ac07f81291baa008c6fb80cf21e1008e79c863f0146073413f80231be60a445c140239b76028c01a80230222043c2bc8c4d06d9023e002808f1cb6058c00c408f9cba398c06580591baa00146d4813900323c4c73240599cc600146d4804d02d6023c02c8e5b1bba19f2065ce5d1cc600146d4804d088a006428981631cb615640658dd502d605947328e09104a20a47b9885521e2165c6fb817916b505960b58ca91e3a377451080250d0e145450e40cb9cba0f240028da90ab207840268ca1194a04e40b290b12276032c88887a90f62206c42b819d87f219ec2cb41658ab220a442a8f5f0b2904e66058f2f1c1104a60b58090808f120408f80051b52011c731804d01ce071430186cd0032079c25781630f86396c7d78e091cba11c407540ff800a36a47318ca301d6130472d8559098a12bc283804d01fe399429985ff025243f470641298342184a08fcd1501ca01f207fc59d000a36a402685750b6237546fb81c7149503ae283852e815f398c0028da9098e23347868df523ee11b42388e5b0a2a34542ac80ef1caa2dcc71587d90c962a3a03ece631cbe00146d48d150082013403e8e6108ce180403f877f10aa03140578e471cb5031672f850b11d902be731807d1cc2180468a846709da01340028da9008201fc3c188430a4612bc850859d012b34547318e6108ce00146d4804d008201fc3bc88610c0213b42ec407d9cc6345427f807d0a6200146d48041009a12bc26384c11ae6396c230829a80fb398c0028da91a2a010402685ff00fa12bc2608e5b08c2156403f877b0efe206c42a83fb0d0e166a03ec5ff1cc600146d48d150082013404a807d0ef21dfc7cf8855181637540578e511cb502be68a80a3000a36a4020804d12e611b472e89a10f66399a04acd15015e25cc51b87d908da2dcc72e8d73012a03fc6fb40af8bfe398c0028da90082013472d84610ab241da056c0051b52010402684ff0a02397c7528e5c80330134102801900ca02bc68a80ad1caa28dc744829f043d02b60578165015e047c14f8d15040a00146d480ad01fa37dc7308047009a0a6c25784b31cbe0f4c1388e6502520ee470640af840a006403280051b5202b407d8dd501fa37dc0ea8e61008e3c3c7db84451c1a398c30386df0dca399c72a80c505c2397c057830c803302947158019053e0a941538f851ca9006673080eb000a36a402380ab0f123ebc102813900b202b407e8df7013e03ec6ea8019009a3c3c7db844508de38347318e5d0c0e0c14275842f038a304c44a8e64827304e408fcd15009a059445340ad840a39840028da9008e0134731820f07a606740568d15053631cc45384af0ef63dcc08f8555042604e4032847d083d084e0028da9008e013473082051cc6083c0ce80ad1a2a31cc3bd8f73023e) (q (ReplayFast.packedGroup 6 0x1a647328df7013e2254004c48708560dbc10a40019baa002c72f8e5d0002396c25a8d73000a36a407d800b1cbe13c40038e0d009a067c6fb8e63038e11246a1825d0f3900066ea80011cc212bc72e80071c1a00446b980091a2a11cc2be80178c2a2bda004c00b0012397a008cdd5000239840058e5f1cba13c40038e0d000a36a40268ca3033e37dc0e380111caa3c2468a804101de398c22b807f04ba1de2008c05f0fbd000625780051b5203ec0058e5f1cba0f3c03780071c1a026c02684b3096235cc72d8fd7033e37dc0e3801101ee395415982b91cc63934715800104061dd2008c1c7000a36a407d8e5d000e38340058e5f00221ea43d587b51d1a062c166859f1cca074c46585111cce0b4c16b8e5505663932008c1c7000a36a40269110800f001c00c8d730022005c0348ae0802f005c0038e610c0a03d40058e5f09e6071404d804d141a001c00c8d73003a396c02f8011013a005c2e9800519460b340158dd5008e018c0298e6705a6011472a4063800e398472e81a30016397c1e78faf000e1fd4730405387a23264287866901c615cc386814b028e1084477820b0651011e00380171cc2181407a81c5009a1f0c0f3402b859a001c00b8e610c0a03d40e2804d0056395402387ab0f861eba023c005192236a2022c2cd000e00646b9801d1cb6017c65182d71c9a3e4c15984d909ae0edc187402b800a36a407d8017000e398430280f5038a013417b81eb0f861eac887401d8022001c00c8d73002e3984302800b1cbe01340228ae08023005c0038e610c0a03d40058e5f09e600146d484450022396c02783cb0962148c420881d1b6e398a008c0111cba111400380171cc218140e280051b5211bc73180531a2900462228007002e39840e2800b1cbe01341e78e630fea20a43e28c76800f398c0038e5b0016397c1e580051b52156400b801d1bee018c04d84f3038a00440158d15008e07546ee845f002e398c301800b009a17745ed8e5d0e5a2f84012889b0e49018e0058e5f0136001c72d801709e60714008802b1a2a00146d485590796013422284710bba397200ec0fd0b3e1d9487d8dce8023030400380111a2a007468a8e5b002e07840028da9009a398c0c086030ab211845098d55142100760028da9000e396c0278017009a111403f877f10aa398c3018e468023002c72f80071cb60f2c00b80051b520134008844508e239746a88e62802300446ea80170ba6002c0028da9003a03f46fb81d5015a2b140cd401d811a38ac06380c1000e396c00b81c50016397c026801d1c9a0b5c1018e67139622e43e285ff03cd00760088dd5059a001c72d8017000a36a402680a103b6228472e80971cc500460058e5f000e396c0028da9002e32440318d15003a35cc8af80051b5203ec0058e5f09e60134222847100223972031cf2d0efe1eac3e180c1059a00146d480071cb6013c00b81c5009a01e403f815d09c2111428085330bfe023c0f54007802e07140028da9009a02146ea8c910f563cb43e1877f000e0b3406081e507423c2468a807d02b9001e00b80851baa00146d480fb00c611140058e5f09e6071404d804d1c4e03b400340859e12345404c8df7013e07540428e62815b027c16680e30a0a399c16b8498810b03b4034800b1cbe005c27981c50136013430180ad010a1a8a04ccd1501da00146d480690016397c00b84f3038a026c026859f1726373c7cc903520461efc16681e5011f0e8403ec2f30361018e7318017038a00146d4860300c6014e020896f1f76415200bc1e10016397c0028da91cca398c00b84f109d23974730807d00a63454020896f0ef23e7c2ba815e80a70784732800b1cbe005c2788e5d09d23984002847100a6396c2ba8047800a36a4731855903c2002c72f804d1baa05ec07d90a7008e35ca03ece63000a11ac68a805308be396a029c1a51e09011e25a8134805701a423080ed1ed600aa00bce631cca07840058e5f000a36a40ef80470a06235c72680171cb6013c2ac83cb00a634540c0806908c203b401587790ef61df440b881b07ea12d46b9809d112a399c04c88af0382070c2ce8df71baa066c084839318e9014e0028da91cc6005c72d85591cca002c72f804d00a6399c19a88951ae6027c25a813500d703f46fb4053800a399402381e100a609b445f40538dc2395200bc04700c6398c23580ed000a36a40208e6503be011c28188d71c9a398c4b7877b0f0e005c6b980ab143e0a7c72a82df0619005e3bd8f730ef23efc3be80ed000a36a4020806903be140c46b8e4d0016397c026809d160622542f288bf053e399c24382cd1caa1f3c04c82811c42005c0e08d0e808f398473280191ae6027444a88ec804f003c37286df1caa0d2c73340239cc20bb44764011a21e1ec441680b2801700140118d73008e014c035800b1cb6132c2378142801701ac1ec8507008e002c6fb80111cca07240028da901fa008c6b98e63009a350c3ce8f9f206a302c0c58dd50b3a12942638e6109be009a035c0111cca398c72e80051b52002c6fb80fd004635cc02680970192396a023c0111cca002c6fb80231ae6398c240807d00d6398427f84c7015e39748f980c2804f415c70640118022008c6b980bb000a36a473180231ae600442658e5b0ab2013c2638e6108b612bc0058df701fa01346a187a51042) (ReplayFast.packedGroup 6 0x205441e855f110e045455381b312d607848838a728017002c009d0eb0c62003c28d8745000e1b6434f85310311002e004800700163f8c6d38009000e00a417483410716355c69082691c6d002e18982df07160ebc12a87d880133f8c3188da7001e44fc0038b8706fe42f473686c307ca103c47386290c6e035c15e8009014a002c1618a590022004c364801d18a1004e3ec83af068500465598a8917e21b2c213869c8017029413782b300522acc544926f110620f425e84bf09022fc428f8173154d00263618b8706fe39b431b82bd1b4e18a489f801905922a4c13782db00122a543898ab314a6035a004c7d900121d6c1884009870e0e540094007801e0024318800b000e11bc2098f1b002205bc0ba8d450cae39b43a28747228e06f2008c13d000f002c7f1801106be00247f180110cb218f431d87070016021c0b7817702ea15e490d800715563432008c009217a1964383800b002205bc90d89a480233f8c1d8800b8012002c04380110cba195c2378cf3122500460058087001218c46d3913f1fc61b0c8a3801f04e6035c0088659077e1c1c31d814124363bcc2538471135e005a008cfe30012007c13986c30e8e1ce40058087227e11bc2008ba500221bd44c0900520360f1200fc0090016021c00f846f0c9e008c3378b0d0f21008e004800b010e007c237802305d2469c12485fc8047257c129401f8cb2487431e801e80170024005813d0cb2487431e8b32803f3894129401986fe36ba005cfcd0012369c89f8fe304e6035c79d813d0cb2197485e874509b601540058e7513ce2acc54a8a3d149a1b2c08c8d8b1e9a2da2005c313200a1bd2004c0570032194c00480a120ca0dfc58b838b248d002600c86530ca210042379037001204fc1398fe311ce3574104800b0d66007400891a7073617f200ec3dd1ffd002e00c8401001240dc2058d5d1fae239c104865108de04fc139801d112a2c34176857d234e0dc444081b50fba44e4005401d827e006481b840b080200246ae846f04e63f8c00e898f227234ea00ec0110ea6469a008c313004a0d5c06b8d570022199474b4019a06e04fc1398515003a0064691850f0a0a11d200ec057027e00c4050906506fe1b0c43c8b171fde0ebc3848f6506ea02a200cc515206e002409f827300ae1c644898e3f05fa195439c8b8d0eaa08d42fd8e6b19d9002e2b8842280131c64004846f0ca227ca004c13f0012145481b8141006e00d4017897f0a9e09cc7f183bb0af23bcc00c8f390bfa11c4166802501ae002c33182ed029e03e475f8eb11bc63b14761809b09d215646dc81710206386c6a69114802f1a0c54440098a9e00bc01a8057001210ec00b86f10bd1005e004843b005e3f8c37a835680171a0c54a4009806a015c79d81411aa5001e06881d9022600ea002cb2311e1000600080191cc9000600b8e5b000200242368e610016397c00284b31ae6001c706819f1bee004468a80f10b3e025200cc0071c1a001400b8e5b000200242368e610016397c2598d73009a004468a80f1033e37dc00784e903a614340718575059a06a2002c04d002234540048445000a36a40208001002e396c2368e6101e201fc3c188430016397c2748e63000e383429186011cca074c01340179cc6002422280051b52004468a80410002001c706800b1cbe013465183cb0ab20c04730850108c638ac00b877b18e6020c6b98a37035608bc5b990451c81005e0028da91cc6156402680111a2a002c72f83cb0012010422280071c1a206c7b983f5096a35cc0cf806b1a8500260088d150012396c02880091cb600040038e0d0016397c0028da9009a398c6ee85591422005c25781f9096217547304017809a00140048da91cb6398c2ac80110016397c00b8e650796345402080071c1a0fd440c8821102e1e0c2458c731bee067c6b940178012396c0088d15000200146d4804d0aea15bc0be8e630ad215642308a108013004468a800100323984785801d1baa007c6b98547000a36a407d800f002234540038e0d0016013463987791f3e3ee482081cb1bee399444a88bf002e002451b807b14fd007e2688f80803b000478580111a2a151c0008501001e00440038e0d00161ecc47088cf0ce2121c51b863f14fd006600080071c1a00646ea81cf00b5006602680111a2a11a40028da9008203c403f87791f3e144c00080071c1a444482081cb1bee39942868023003d0046000878d1cc60044730800b1cbe00146d4804d1cb6013c1e5845b096215641fa8819103e205c42a8bb30d3200942cb40118002001c706801103f23c02008c00108e20242000c0071c1a002c72f80051b52013472e84f10002004400c816b1e0a396c7318ddd0ab242c4412872b1ee628846a1817901f206d200cce5d1a2a012c0028da9008200440058e5f1cba0f3c03780071c1a026c0268ca302a237642d78d73105a3dcc0cf87831bee020c59080fd01de1d9c08e8e55043a08bc715805d0575004600880071c1a000472e844500b2114a008c0071c1a00646b98e61000200740788010803b002c72f8e5d1bb220b43c180071c1a00646b98001000a36a40268b210023415c68a4001800237540058e5f1cba00446ec84551cc5002604f88950016328c34c8008802300146d480fb0016397c1e784f1009a328c412882910623cb4246910f2082))))) (q (q (q (ReplayFast.packedGroup 6 0x150c0158b85160200ec0ce819b11f20f4435886b722ba0a1c08785cf0c4a067c18581a103e20bc406641a18eda274492a419f86460c7c13e89d11ecd043e2a18b0b021d066e0c4832106fe1afc0158b010a9100ae0c487090056066a0cec3ff1bb900ae912802a83370624190854903120c841918dd7047106260c490fe8317498c01d4189824a458c31c86bf06fe150c38d84ef160204b41ea4095909e00d60a48323006a02520c0cbb1023d05ee007817a82fb1cd479387f706320cc45338221159905ee7f1838b02f60d7c001417b873a0e6c0a2898101c505c639d873d091d03d6209840111e21c6421f863701ea27520aac155141e367c2c4918114461cc45f189dc82ab3fdc0bd81771fee27740bd838b13fa0c5c0b88b370eb605f439a87770302055419d872102fd060618b8ff7166e1d6c5108a330aae268c0bfc6f5133e035a0becff7071627744fe8e330fee05c459b873482f723a44d68585139105de56d86f482e33fdc3998171070e45fc04b41718e660e1c5d7416b98de1d2a0b2c6ff026d058e7e690031d15057e5ec8e390ad90576085918c82af19e406b4151982e46e20a5c6191456051e34380d682870464196413f8e263bfa02ac19900a904f60ca87bd07821af43a786b282770f946be413986fe053209bcfe3026b282c09a8687140d04d609a8a0b004a1aec31c80250d2219fc08f8c7d141104d60bc8a0a8263369c094cf4f23a1047e03c87251fc6285c38780db023e086c41f8f4f02f247744fd411f9fc6369c50b411d84421bfa089c71507561bfc39a82ef0436202c5b582c2822326cc0fd8b03212d043e6e9873b0e5104367f189e723b604344608810821b3f8c4f3810d021e164c03e80c2821f279c03c824b1b4d04364f3858b1b4e086c4f386f300f104261a986c31d1e2af432d410386f2173c2a2894b1b56066408183d307e61a3c29f41039bd610d2013c37f004d03fe5a290ea81fb1afc73440fba2860b02065c0df019503e65b38df081ef07f45ac40f58c8625ea079c0a11b9103c62078bc881d7256c7ff40e98a9a07a2067c91d1a21032e0708b9c8193170c24b40c79b82004a062c6370e321b0c5c3806b121a275418f8ca681873f8c05e40c18e761c9a05fcabf1b6502f605e8025150102f654080bd0436369c39240bd94822a040bc8a4f23ba43843f687ef0ff2203c54081791502293c38f80bd06ae29a43928633074a18e435d813103c20564035921113b502f65208a81013201dc10d80bd0dfe297205eca810132290403b821b0e1e036c1c087fa813302646d6872481332a0439280b701320092059c62f212902be423885b008902b652289c2808f0e1c02340a98a86241a04dc22904f23f1c3f688010f4d0266009898f0e3218e435d8d5b1b4e46bc03585a91fca0fdc2b5879b081629f204bc0971fc62eda04bc69314c102561af8b7a811f27bc55d811915cd014e0298b9f0c4d021e6bc88a280b30164564408586f60532041ca2f00ff08944f3407d881e356a03dc50d187901e603c807d13e901e603c807a80fb1a1c03dcfe313f101e66ad8da70ca6194434880250cfe05e44f88c7d13ed01be6ca8a3280d72d7c32b40698b8e1882031cda51779016e7558c8e80b3088c5c8402d805a2b2a02ac55b06e5014e0fa838d0d52038a028c43f1de61b42027d0a71d15011e3ad87190d9e0e340238152809b1c645ee404b8d760d3c28a400184820002023c6bb1b360a543d640458a720b5201bc5d106fe02ec23b8366805700c40508021014608ec35f86b680532d0c65c4027816a0b1a011c6bf1409007e4ce8da680333f8c60a86931519005e38a82448027004c60f817906ae37bc18986930d0e29b451d8cb51d51004e0098d811479004e1898d57046e3aac6468c1f1d52002a008caa7179630ec57a8bb705f22d02005ca730d162f32003c39b1785000e00582730012001c7f18719088a0ccc5d68001001e005c0bc8b6701ae199400f8013149a00446bd8cef1b06403400c8f8d00761de401e80610106379400181191529007e0058bad0012003c1398b671aba08244af85151e7900460058bad0012003c003827316ce35740bc8fe3147a000406b86650cc61c640088d291a3a34c421d80190546257c6908515174d004600580011fc609cc0bc80d70cca198c5d68009001e2d9c6ae83330e3211140088e851cfe10ec00c895f0a2a2e9c73b838b1aad00661058cc91e49005e003800b0012003c5d6871900ba244c17e8f69046a23c4792834d0ae611f4581847a8027005c0058007146e003c0098b87200a0b7c6df4013801e002c5d682730012004c1198e2505f9004e0058007002628da00bc00b000e28dc0078bad138a0bf4009c38b062500467bb8c608017003c38c800b0c6e0024103827715d610fc473828e8017222c004c6311b4e44fc7f1800b15661cbc00980d7002219743a284db152a00245f8895110fa380a004cda71fc6002c008865d0e8a136c54a87130cb218f4384913f1566004c06b86cb0c5e002451e87d517aa299a008cfe30c62369c89f800b1566004c06b86cb0c5e002451e800f0826103c2008a950022152c6d3913f15661c6452c85c51226091c47a81830332296c5b08a6680232a241f28ab30d9618bc51e8a9f00222fc429c897d06b202944a885d3030621fc44288831092) (ReplayFast.packedGroup 6 0x28cc517862d00fe283c0fd85cb06fa026c50c806f025e06e4052887b01823922097c14d013601bc511803d145e01fc50781fb143228cc0c1806910ba20ec43e89470dbe238a034c14d013601bc511807f141e1d842d285d300d100f60a98115145e01fc50781fb0b96026c50c814d146628841f8803d014a425c0c1812f14462c944228c36825f01fc507809b02a646d40a685e302e64734311403d82a6026c8da886f145e286451083f1022a01fc50781fb01fa17fc0a68079032e296448c8fb5025e35a46788d6f007a08940f6419794320534511806f07de2c920a9c14d146628bc03f8a0f03f6172c1be809b14322e3c0db80a50306054c0608a210336288c0378196833701fc2df8a0e832f0fc449f8c3682a701fc507837d0b9607ec0db8183171e02940a68a33145e18b404d8a1900f227bc72482ad026a4314037887b0ae2377467b409b81fa01fc507814d146601e40a989ef032e28bc1a3809a832f01fc507837d1c9d054e0fd837d0b921d8430686c51dce02ec70983090672112c4dd8d708137026c09b40fd81fa3d3c0a68a330e5e3abc03c40fd843601e407e8079043601fc50791dd0702280a0a6c14d01ae1a0c4f3414d829a01fc507875b11d218fc0a986f51c8a1424415414d80fe0e1c50740fd9f8e04da03fc07f14461cc403c87150e6a20547e5810c80ff01fc34b813480ff01fc517807901fa02dc4f7814d14660be44f3414d816e1b041b086390293126c0cb8d190a7903f6569807f145e25e403c407f80f2192407e8a19029a28841f8832d022a066c03f8148833717141d0807903360e541bc819907460d747248d7f0a7e38ea0a6c64900f2030434b8e4902c903f603c85c301fa151434b81370e6617cc06089ee81fb03f43cc8a3281fb192403c87150d321cbc39a88150fee202c0cf8137029a03f410d8e49006f045401b419f83fa01e41ca8117131a280a0cec22113cd066e50c8a2f146606740cd8a20833b28bc3888a330e5e1cd43fb862d0182392419889b91a69066e03f8942831737141938399010d040e081826283131c8c009414d8662052637f8a0b02322eba087c5c3113d03f603c87e7026d03261c1849c818300b434640638042018a048c0250006150c38d8f5d01222c1c34b841716763c9406440919eba173c48f802d0006150c07e835d01822ae4729810f18521ba404882171efa022c0a2cddf1a5a056c760410f8d8a02ec49790e3080612b2060c91f005a030429a80b7021d03067ae800301fa0d742e7891f005a150c0a28c290dd203040488eb91b0a078c61d8c2509122ff2087c91f005a150c0878f11089a15da087c0fd1eba247c01680030a860514614835d021e385a0a2cf5d0006150c36280bb12ae24ba087c18106ba1ba475c8d851b1e078c43b40fd8b9e00b46e58d08818314d46148e16805b000c594800f005a150c7ae8003042e1f5c21d86f480733fb4165402d923e00e43438039005a055a01cc02d1eba00e420780030a8603045a38bcd145e2e4461a83171316045410b40c180521a14382835d14ee16440a5402f806200bc0c540398fd63d746ee8e051ffa11fc23d402b807200aa031c031244a00ca015c6bf0c8e00aa026c6bf04720834015c28b021d001601d88ef22e9000e002800300ca01846ee40038a861c6c0018809000b3d74001802d005601343f5838b21fe04542e78125246a0f94002891f139a0e5406080a51216307c0bc8bff00522244793883b0632018c25e40c1872a0dfc1ce8b5924b1001602685431c0e43fc09280050e3619041c586a6809b000c0168d08800700148b1817b009a000c361837f160203040a48dd70cb90306002916302f62992026c14514c9000e0029163000600b41bf86510d861c6c2e78a831b262c42001c003000a458c31d863d0a86213c1bf871b0f922cd40a4804d0b8e17340608e231bc10306361802101aa3a545808b810a5a1944223404d86fe1c6c0028543109e458c31e863b0d86388c0608de1009a2c8a060c71b000a150c42787c90292458c31e8b350c761b0c1bf8e231bc241340c540918c3e01bc75c402d805a1ce4393402d86fe030438d87570e9500162a190a901fa0c841918005013a00ec6eb83ff0e490016002831f0056150c01685ed13fe2372016c54301fa0c84191818900760f442bd833f069200ac18f802d07fe14d48ae814d1be202444f187d901850626069837f249a21e20a6c323001e375a016c37f0a861734362802d09ba40945494005800a03f62a185cf2251001648f8321001e0e2c07e87450aca45ec002838b01fa0c8400787450aca2ae401585430e36053419183210e121d5436e83370881053607e83210716003c3a285651572236a07ec00507b500ce3a28239160100161bf85430e7200cc70287610c2e15dc1e8800480671ce41bf803311e22c441e18b8880671c6c39d87391e661cec19080330aca07440ff402b8a8606241908323005603f40a680a311f200ec1ec915d215505360c4870906420c8c01580fd0d7e0dfc2a1871b0d621adc050803b0336158c1e8814d0e9a15da0cdc18906461afc384802b0a861c6c0cd865509dd066e35f81890e121adc05080fd06420c8c01d83e3170a1c92087c2dd0d6500ae01580fd83120c7c010837f016a2bc48ff80fd10d100ae494818906460c8438486bf06fe)) (q (ReplayFast.packedGroup 6 0xd9c05d8023047245ec7518061130501d6222801f0ba2009403d8c85026236cc6e08da70412303c4468b5500e904c603d86870d0a05e434387050e62481c3918130825301ec0708533088a007c0bc802517461af428986d701ba1c8c00a86870e1e001c67d82e50ba636cc35a8705090204a47a281318b060542094cd390031042605687a7012d03d62c380f4813f172c4b288d481331a4400f407b801e204203cc015031101362e581388063296c0258ab28043481474d4015804200c438c804d00f6005403c802480f7369c010404d8042369c018837b00421b0c58886f500620dec01086c3046208cc588807b0bf62b52018c0250042011c31c8031009901de39186930131013608483870042369c6ac8f690ad60092019c71916aa419c2a18f2513b224242b440318dfa29f2010c38f00420092011c1b9116a06f2010c17906fa1d6c01085d1210241240bb4021943605e41c38021076a009411f817680431d6c01086f50062009409c8d790e02008a018c031016a02ec01086f502121d1401280330099008e3aa850900450136015812880630e1c08480310ba2027c0d980771be2018402680248253127c01d409f82120e1c01885d116b200ce751807680630df46c3909680430df404f80310042027401981b882231d1434f410d9a161ae2084c5f5004a22a44aa86f4820f47747e38b4c81fb1a4c52440f994d63f8c5e240f58b1a0062067c2331b4d02fe07a89928137033c598809b166e033c39a87f7072a02fc59840cf8e621ccc5d78697181902fe5d78b151529026e5bc8017152901fe3728cd080d3147c034406f8a3e1504448913f0d921f9410d80be809720fc094913e803f007c037807f00960a34012404b816e026c0258fe3019e369c10d80fd02f2041c3fb88a50d263d5407c8a96820f477459640fd8e3e043435c802480973f8c0678da705060094349867f00962a6a03fc01f00de01fc07e868702f200942fb810681fb026c34380fd004a0e9c083c67f184d03f60608ae9184230242c1922102f22df207cc58301822a2a03fc387013601fc3438a9880ff04246d3406f803e3f8c03781071fc6026c37f821b153e1a0c11280d71b6230aa037cfe3003e026c0378a9f0d1630ac03f821b0dfe0a345da407fa27e03f2037cfe301362f1c9298be3153d007e04d8fe315c6007c03f8aed178e03e4037811115da0bfc5718db304de04c489f821b1dd5047e17f8e7080df047c03780d682631bdc1f4812f84be3b5a08fcbc715da2b8c3678111a4a63aa207ccfe3002501fe00f8fe3019e0c4c0098179004a369c6ad80f9131e0d5c205851d1a7601fa086c71d02f62dfa084c99d0d26297a067c6930179007e04d8fe3019e2f9c3928109003e2e82084c09b0e4a3f8c5f380db15c60e045ae8131107d033e0678109004a1a4c33f80471535042654f8aed05f601bc06b8047185e0aa4083c3871769033e06780fd953e1a2c61540cf8d0e009433f8c270d9e31e48b88439070e3bba04dcfe316721a4c521408382960a640ab80ce80ff01fc7258e9c80ff1b7c3708e9a80f30eb41c7875b010a1afc03186f51af2335435a406f8d062a7a02ac68314cd014e0fe8c34807b014c01e85c1136a01fc507875b00aa0534519872f00f21c54448887d00a600f42e0871b12a2035c2fc83870c3e0e2c6f384a6807b00f451480551432053451980530e5e01e438a806f12ba0f9491a405580a6098403f8a0f00a6173438d889f1c9201e40a68a330e5e1c5441f8f4f0302096c198405380aa0534519803d022e39bc09b807900fe283c1be80530902288439787151b86224456f884d10be21f40c1926f01ae020c2e88d2b1446167c04d81e1036e246c2d18101020e1e5c2c4409b80f200f40a68a3300aa045c09b8e6f14522b7c02987150e5e12040c180830ba234ac511859f112221f493780d71b8621c40aa860a810701e401e814d1466015408b81371cde2b7c0c1805309023f74037405580fe283c029814d00aa02dc6e8806e80d31bfc52a888904ce1b9a02ac055017617440298481077a36240f0816d0a2600f4514814d14661cbc03c87151d0e05540a54055807a28bc14f807f141e0df402984811442053451980791432488c03783f10b8a015403481350a9624da034c053090201e456f81831a55015631684810e5e1c54137869b00aa04dc13d8a551a6a25dc444822b044a1fa4373405380d2014c086868b145e02dc086814d146609bc01e8a2914321a0c06b80830d42220c345883d145e221c361896c810701fc50788e90d920e2c3ad838d05c61d541c386f50fe23912034c07900d2020c01e8a2900fe283c029806904360534519837b14421cbc36182c9014a02dc50c8ce31076380a034c07f141e01e437f83870269014e4f78079033a01e40b2814d022e00f60fe803d0136286407e814d146601fc5078a2300d228840298109243a035a084c53912fa174c4b54053944601a45108539029a026c037807f141e07ec2e5837d14321d8451988e9021225ac2e9897d00a6035a084c3e5023e3d0c920891b0c1220da034c14d013601bc01e807f141e07ec2e5837d14321d845198e0507ca103c08f9241106e2164435806912a2060c06b81b70c6e04940848110807b00f449c8153022a01e40978173030606644a7813682e72dd4097c03d029a) (q (ReplayFast.packedGroup 6 0x1c4161404f97de013a024c04f0092006c2388bef00b633043728ce880bf32ac380871719b619cc07e404f80361d043a1871b009e058c39f805b0e86017c16580790e321c5c03a405f809e3f3400d404f809201e4021801b00b61c6438b870302de05d46358c6d04ce2ab4325920318e1012600d915f0036010c027817500921d043a181bc809f012400d87410e861c6c0274049808622cc00d40438086012402f801b0e321c5c05e90e880bf334c00d87190e2e1c6c38188f31f6a04043cb8082809301740248cc708aa334a024c05d0092331422f8cd28093006c38c871b23bd010e02d8cb300fe006c38c87010e2e021c238809d010e003c175807b116d006e8df80b50e321c5c874805b0086312400d8cbf08d2017432f86df198619b465b847908d2016c02f8c8b132a13ac80940438cbe006c02486e10dca33ac3368cd908b2017423c804300bf0194480404384d6016c90987190e861c5c39f8c9b0086319467088fb18ce0b2c1538def1d55012600d86e518a5006e043801b238611ea020c679028d00fe2ac86ea8037021c2368133026a006c020803f19c9010647d84c101b500fe043801b18aa016c66080cf193a010c236808119b5006e043846d00b604a400d803f00be03b40778c80807f033c01f808708da1c6438d8049117a006c0948133026a11140078041008604c4040877f0f8a23ac0d38c831b9a179466e404188da04d4222800f0e36324c040804118d62af40d3814f18fe33343bf87c50bca373464f403f803604a4067808708da039402f810d1926316c01f8080821b111402181310ef61e1c040903318bd020638c871701ea2f4a02fc0cf00b61c6438b8cb7191609a402180f518c9012600d8129019e021c2368133026a111402d84af0a4a13440728049196e322c13482008093039413580491926316c01f80808093010c09887790ef6205c3c3804918be2f4c27883cf0cbe19842468d1718d1006e0948087088a033c02d801b095e13042688c9719760434631401b8252033c043846d026604d4222800f00b61c6438d813711f6017c66b8c97197610940218131078e1de43bf88230f8a006c67385050a62038c2ff88c9037e415464341378252033c043846d026604d422280e500b6036c64b8cbb18c6099c4f48fdf2065036e3a087190e861c6c1e980da8253021c2368133026a1d0438c87430e3604a462783d311f6130406dc0db10de106413f81bc826b1c04175866f237d04a609a808708da04a400787410e6e14c407188c923cd04d6043846d18960f3c2788129019e311c02d8c490266111425784d1188a01243c487851f5e205c70f9069091a315c32f869905d61b72099c7190e021c5c04e413184ca3672094c7030a0615da077c05b01de03940d38bef18d9043613288990091039602d80ef01ca3172067c0cf0e321c5c8748087087e11ea07ec66501ad03d632f90e881b71c6438d83d309821092067c06500b61c643a1871b0e7e08dc6f887e3084a134401c40c3a3f6296a04ec67321d1016e02d80b5237d016e38b809d00b60d148df87190e061e5c684405ba37e027462887410e321c043a187370e2e1c6c39f8703001e05e402d8e111a12359c21f833d22b600f408c816b236a0e24168892b02da058c543405b8e321c5c11b805a817b1c0c3cb816f120902d638c87010e2e061c684409d98a241248df87371b8d021e38b87191a1101ee3a087371822479a03cc71b004501d67558c6a80bb3f8c05e8693163e1c9403a871501b61c6402e837f0d86224441d887d00f22ea437f821b135630a44bc8ad317e62f5c5f38cff128e25441f2825701ad01e638a80db112221f402e86c306fe1c6403a8bd7051a2fcc34b8cff12a2035c31b807913562faa03cc95d07ca3f4a02ecad700ba2efc38a80db1d5101d602e8bbf0e2a036c39280b71d522b5a02ec05d070e2ea202ec05d17d62c7c4c880c300ea1c9405b8bd700ef01a4364801c80eb047456b405d80ba2fb4392405d97e60e1c5d485cb163e1c946e580c3159e2b5a022c0231fc6306a015c3251ac9008e011802b004a005439180130d76489431c871906f2145489f806b0f46263c5aa8fe513a60dcc89386d5027a4282015c025051a0e9c5544027813a02d40c581950322021a011c02b06fe05e40128023008a17145a7801500ba01d401386d710d1009e35f89eb0d66274c3838027106a20ba03ac6bf13d617143568287051621cc1cf81d703a2124202ec0250d7e17145a785b9142a064c3838d790d6101162fa8022805701e401180250c721aec0158149004605e401286390d7600ac6d38d190942005438c80451aea3c92022cb55111a08d4194805d0e1a16b42d98171026500ae01280cf1b4e08c42fa8520804701140bc802500ea02dc0158023049e31e403d8aa31b4e086c379824c808b01d40bc8687004a1c3c57480771156225c9038859109a1c7c3828a9116fa011435c407780f623da03ac723002a004c03d807501ea05e401286390e32008c28a913f15863dec2b586fd00ed01d60bc80250c721c640118da71ab6043410d8f7b158615ac37e867f01fa438434887628047009436b802305ca36ca011c015004a1b5c011818901c21afc6a78287130a340c871918906cd008e01286d701c2037403d8015174614cc2e881290e7a01d405b8d4f050e) (ReplayFast.packedGroup 6 0x574399816303622cdc75441b78a3e05ba0dac68300fd06c63f5805d04c244b2020c027074e01020d6c22102a106ae0ab815d1186032a0d4c01f0f3201c20d3cb1d015106962fa801e8347026c0a64107820e05ba072c6c501c9068677f816a802b00546b54027802a009a061c0150185015600a805480630054018409b802a026a01ec015007905f600a817c80b3005402c408f802a023a008c0150021002e00a800a81af005406b419f802a3aaa0cec0150589066e00a8968832f00545844195802a487a0c9c0151acd063e00a843c831700546144189802a341a0c3c0151381061600a899a8303005449d417f802a26b20bcc015173505d600a8bca82e700545b64171802a2b720b7c015164d05ae00a8bc082cb00545fe4163802a2c620aec0151625055e00a8b0e82ab00545984153802a2d5a0a8c015154d053e00a8914829b0054573414b802a2bd20a4c01515a1051e00a8924827b00545c54129802a2eaa08cc0151599043e00a8b50820700545d740fd802a2b2207dc01514cd03de00a8a888197005455d40a9802a28f203fc015149901f600a8a7280f3005452d4077802a2a5201bc83f11563d3c400803680e3005403b8bd1122e01e40384077802a2acc00a807d187601fc602891700f22ef44eb807680ff00543ad8079177a245c6d680b500fd01f600a80a901962f446d6807d03fa01e42bf8999031e03da065c01500fa2bf448b8079177a1c5417f91848153005403c8bbd122e01f403fcafd004e08a47e38f4f002a245c03c8d071d5d01f600a85cb122e01e45de8ddb06fe28c45e84079802a01e41c38bd080f3005448b87150d2e494c3b8880f234501c600a8bbd1a0e1c547548f5902a61cd457e81e110021fdc1bf81130e8a265a02bc9eb003d01262a2801e80870c7c03c40258b9e150c054807100fe086200ac6930029008e0018012802b010c03e801500ae00942ff80490046291c8bb81150206007c39892210655012600a80570b22160c57f89e0804b008c01280570092298c18c814a80fb01f401140258092382a00ac015004a01260248022804b009402b87231542004c3ac804c80af008c060805681930df42e880fc80af005402b4081825a15a2029c1d1119e38ba022c3ed00b9009e08780451772014c00f8731004e00f45a380c11836251409e4045808a247c0404045804e30d45a38053029a007a013cf5d1836032c60080fb186a0324029801f02322ee40138c410a76011402e4119819203ec0658c0118362d1c5e68053003e1cc460f8c35021e0dfc28f86eb022a04640a48183061606ec0f080a5136e00fc4bb41198e8a044a087c12901f7273c40840cb939e22b402980c9168e2f3400f873101962e5407d40cb977203245a38bcd1006043c61a40c981920e1c06540c9870e014c5dc8b470eb6273c05a914b10fa032470a817e8193273c0bb405380a62f345a38c1f0b8a1a5c5dc83190e66461437f81530e6a3d6440087f703c20d944cb82a106fe2be2029c0530191043e7ae8150819304a40878b47183e04642a58147177236ac49b83a301920fca0a3c5c50e6622ac39a88010fee07dc1be89968233152c01e8b470182306c08c814f06fa36ac49b83a307060a5c249412981f6032e0aa8bb880a717fc0294081983617fc029873306c2295c4e78147179a224443e80cb0252020470a883901ad032e1c681fb003e032c2e985ef0be2063446281568197188c1c580cb1349055e0fd837d0b9606340c18aee828f295c1d08b47179a172c5578bcd0e66051a0aacb471d4e1bfa0a9c7151155054657c8b470bfe295c07d8bb90e660c6441f8f4f24762ab20a7c6eb17710536517831920fa306c0a5c5cf156903ee08b8027804e052c57c4027874e009c1ca838701ae03ec5c8835700022ab20a5c387179a1a5c00f8731183e3aa20a4c8ab100234ca0a3cea915f104f61ca8b90808b2f3460f89cf0d321cbc0228c350bd62bcc1734045968e04f45c88147029201120a3c72f168e2f3409e8b91183e0f9c407814702930c641ca8bb8828f3c9c0c281150436261c009413d8bfe1cbc34c8bcd168e307c18b804507ce20fc39a880f1e9e202c4c681171a4d01163978b471e4e045409e90ff008904f6600872f183e224443e889710be20f428f85ff0d32273c569801f1c2a2d4c4a380d70ba60f9421f898908ea1b6c37c890281031b142e48080826f04dc6118e82806f3f1c3f3821b006d04e60fe801e8037006c9164137803629ba026c01b0099043e00d810e826b006c1c2413380360572042c01b010904c600d8e7c8253006c47240e9803603a2086c01b20dd03f600d908081df006c4d540ed80361932072c01b1379036e00d889e819f006c32040bd8036243205ac01b121d027600d87da8133006c4d3408980364662043c01b1695020e00d8ef88103006c740407f8036084203dc01b0e9501e600d870c80eb0a1411c836680e3006c8fe9072807300e402e4065880e106c478405f8d02017202dc58f00b9007e04c8fe3003d015e3248188809f1a5402e401f803e1a5454f40498d2201f402e40438d22017201cc6810d22035a00dc7190e2e43a400d88df010d006e00d873f0e86010c0248719046e015c3f1870300b600e4044857900921c648128894809301e4021805b0e321d0c38b873f0092013c64e805f1d56)))) (q (q (ReplayFast.packedGroup 6 0x1d1400285cf0ba21d2459b800702de04a40b58ea9022605c2003c5d30b9e2cdc05787310ba21cd441f8897102a2124438800b001a001c01e803b1ec203e201dc03d044e058c0db807e801b002c2e585cf015e003401d8059808a030a01dc0af0e621d1400285cf0e92040c0aa811301f1003600680590345002e2e78b370b9602bc3988745000a1d240ba8097015a3aa4089814a800f1d14002873b000e1d542e8800b004e05ec5e180d101be076c58681ef16e235d46868f1f086e10fc2a781270cae00ec36e82311a31002e05787310b9e2cdc3a280050e92192400580131dfe061c089868b01f501660228d7c80af05c407b816f159e04a2024c1f3032235b2015c001070e004a014c0010d7a0d1a00fc6bb000b001402b400d80ba026c4694005870e00041bc80ef022e00a4137800d090200140128731003e035c59b839500a61d3c355808300b200ac024811f0096032a029c05f01ad0126341807c805703f4029813c805300342408001003e035c1bc80ef022e02c407a400d8092000400280250e62007c1bc80ef166e0e5408b86990e6a225c3fb885f070e169c0c1802b06e6094c18a8709001a1acc36a874f010619dc03080cb015a058c0b7806f0051018606b80f507a648ba024c00106f203bc08b8387009219140308f690cad0186000801280bf370407a404986f203bc0028001004a1cc459b889710be169c0c180730ba601241c3811705260284137801f072a017c39d87550d56016403580bc80b31cc445580d7004e00a431580fd00b234dc0a9405f80f61d3c0634049803e00041bc80ef022e0a4c14280a114e21abc3aa839906d61cec08684950cee05b406a8049091e1dbc20c806d1ac50126795809d20c1009629c81a2803f00041c3801300020de40778117232e0a141ca924b18f100161ca800106f203bc08b89bf004a00148cb863f0fc21b3c00f922901aa0f640798b6f0ced007e0138b29081100161bc80ef0002045c4df80250e620e5406b8005003e03f407a87150095007e002871506f203bc0008117137e00943988395003e009c02082610092014e0a9806f02e501261bc80ef137e001400f80270002045c012873101ae47ec10d8e7b00bd010606b868302a1007e000811706f22e24324801e804b0de45c485cf018a0124098802b1c1e03642b3401f80020094066400581ae173c01484db00bd00061ca8387072e0004002836f062224ca002c001016a1d441bc838701ca174405d8397100e06ec7be800f003e2ae409081271e8e03a4002401f86f2174405d81bb100e1b1402980611e8211442bc400181820e1c00f8001008201d40598057818a02bc0b4401f8bd6030400f85cb06f2027c2da401f870e010434c807500020de406080b3018a02bc00f813b00ae02e40518005094e123c248876f0832019c55c40b3804e1cbc38880b30119030e02e8d7c81671cbc3888489016605d407c83f112b902ce244872f12921b841d5404180020104038408d81660682010c50b02cd00061c3800106f21b0c03a828d00e2008472b82c304de36c404680d6816705ac18180f6811b1c542024021872e0de4069839901c500060e483790d8603bc05b828d00e201d400080e10722059c10d872f06ae47ec0b9813d0a3e12242988eb8800308c410d81c90d8602dc14680710e5e01d401080d704a20e541ab80c3016600040b9402186f203bc1ca831104360d5c061824f004203fc51b40218a6a062c0468020816702cc06b40d38d86034c5888387062107261bc80af12c61d4405780c506f204ec02b801f01461c1c1ef81c881671c5439786cb1a3e02ca0e4c6c3000a357420c865a82770314057813a81ab037c06a8958838f1a2c01341c396a601c20e0d0eb037f1a0c06b41b98a12059a0ccc68b02a106562078c0682db13fc33b41698112069400f405d8b0201720b3c59d0951007e2db801e827716e400f41318b76007a06ec5bd003d0366251801e818b066400f40b98aa2007a057c5c5003d02462e0801e8113152c00f406386f6018a003c0dd000d01fe01e91191aed01d634b837700fe039405686c5037201c40c081bf02aa024458d9119016e174405d8027018a02e403a90e307ca0ff41838ef1015e036443a822d12a501d62e886c501723ce405b837701ca1494044870b064a15dc03a85fc818b0ddc513816d07fa103429288ef09a502be4358859003e01c41bb84811e72332c4a891a70aee46840c180d70e160dcc09882891cb1024600f81bf02aa0ddc03f80e5015a06e42e880db02c6024409d8a268123007c29c8071016e009c34480af10da02ec2e886c5095e0a7c2408f3901221bbc6bb860f0ba600f40f0857d1c2605a40b386748123144c27283e52236212c36f8d4080ff06e403f8027018a02b40e081c30d921a5c048816f00e2007c244851f02aa065429c853b128e017441b885915b216820e1c16f018a02b40dc807100fe009c344805d0386238c441883d110e02440ca41c3838205bc0dc80710912460400f41c180fe00a2062c16f037201c40fe801f091201fc293802680ff01fc0c080c4837f02440dcc3a7036306d406b40bf8d8602fc19740438c6e010a062c683018a035a0abc1b102ae49b402e415782ae346c01441b182ae0a7c685415782ba1ccc03881b10716055c18e8b63100222ac6d68c1e8363) (ReplayFast.packedGroup 6 0x6e0bb8070802f000c59b80010e66225c42f80070eb609e405385d316a60692005c089034a03aa004c001001600440008003166e1ccc4558859000e00240a6838b01fa02a4034868b0d92009c7ff804b0ba6070c0d24009800e0e2c00080110006047404d851f0e662cdc41f8f4f1f8e086c0cf803100120052003c00300021ccc59b808d003600043998b3706c2004441f8f4f002e3f1c10d80070a3e224441d809b029a0dfc0108071128e12241f28ce3014a38640c940218036000400b89790325006e01080010e662cdc008883f1e9e005c7e3821b000e147c448887d1076006c0388979004e008c3a28747146100860008733166e004441f8f4f002e3f1c10d80070a3e224443e883b01f20084038801b928e12241f283f112a2006c013402181f200043998b37002220fc7a780171f8e001c4bc8027004608a435f8148800f000400b8733166e22ac400800702d2060c699401780021ccc01d40158e6622ac40088911076016402e8045136e49245f4895d097e3fc40e280e70ba6046c24084850bc214dc43180dd0f0e060c1b480aa802300440168071002e04e458280270d8e005200bc001002202b437f821b0332009c36190eb00810046016800106c200d4008800100e2008401c817122961bac41d8003022a04e42448715004a023c56081f9030606cc0528016807300840388e31000100860b1813900e205bc244800106c2065c06587590e6608f47548cad004206e43aa4035805a01c40008ddb015a052c5678150805b00b401a80010e6602b438a88ab1002010400083610d7e1b3c8ce826f021100d63ac804d005900ce042806302ed00b601680351bb600ca01ac0ad17da2a74874402d805a060405680070d3d00ce0a581ad0dfe0002017c11d00f900b600989790001005e03984bb0ba60b62000c001001a005a015c6830035005e000812901f606fc0ae811901f6088417d8715002e1b3c0c78db3008e09bc0bc812f0dee3baa00bc0fb038e057408c80fb0e2a062439a87f724761bec17d889104421f94157887d00e218dc00b84b30a3e1a743f98096802f06240ae811901f6088417d802b07ca057408c80fb04420bec38a88910e6a05f400b87e5102a04540bc8007055e441c32a80a503c21d1c0de401782ba005c1c5810e80570624038815d0e2a225c4488eeb107a1dcc73c84b88003000401580011fea03ec0c780bf009d00ae02a80d680471cc41f8867912ba344c06b401ba43a035a006c003001a045c1bc809f02220012007c7310e5e06a2001cfe30006003c68440038006030401940038036000c6e98745001e195c44e8b2e80073f8c001835b1fc600f4007801b125237a40c585351b6a187469681611d81006e06085cf00360d5432986510f46458a00dc01b0b9e003c7f180031eba3494011802d17da14d40c5802a805b3f8c01e800f00060d7448f8535031600b2011cd251fc63d7401e800f0182000c0388023123e00bc1ae85351a4a062c08a8ccf0e5e017c0d5402f9fc6003c48f80230182000c0498a85031614d47ae801b0b9e00aa016cddf1d82056c0ac8d2d0116385a015c03d02be0d6c0a240238182248200dcfe30006006c13080c11eba001400690710092045a00dc02300361d1c70e40238006006c3a3893d020206ba00dd235082a000c2e7801b1eba41c200dc0031efa075406089b0801f006c00185430046277c091812b087e003c2ae80ce80473f8c8748fe301ae006c08a802d0006136c04881b50e2a423c1988e3301fa088403c401b9ba602443a485431bba379401687eb1fc6000c00d90e900a21b444b88b5b026a04cc08582750c7e0d6c0cf8071013238f4244805680373f8c6f2800f21d2377420880030a8610fc3cb855d0282033a001c02300363fdc00185430eba434c39387390e761cf43d18b9706aa44a4017884f01e1006e01180030a8600d400d92350072008c91a802b125204944b08dd680731054203840f032a062c01c80430c6e021c11e8927046a06040a3819b029e088471a401b8046000c2a1801b170900d6011854308360202015c02b025a00ac011841b1bb900ae01185431eba00ac49485691402019404a8dd68057008c2a1802b020a213c0158f5d006900ae01182610046000c0159225170a3da44ba402b872a008c08a802b1c0a101c0298b3e805701c439780031eba00f401f8543005614d40c5805f00e21cbc0b180ad032e078c02d80ed196226da02fc7150dd61cd408c809702f220542b0405383021bac7fa403f82f6008e7f1838b004500ae0b8816f025205940b581e305fe2fd200fc75b0eaa1b6437a401981960d840ab400d803e00aa003c0af0e62173c59b8735102a001c07c8fcb00ed001e2e585cf015e1cc4006803b00322cdc4558859000e1d1400283b316a6120403887e101ae01040c681830e6213ec7af81e100aa1bac01f81150dda25da01dc15502c6061c09f4019801a172c05787310b9e2cdc4558859000e174400c83b3096200ec02981430079014e2e580af0e62173c59b88ab10b2001c0068019076612045a9807109621d143f08053001e1b5c36a883f10922c9408a818d030623fc0d988cb03b6365c686403b836e02b200cc51f0031003605787310b9e2cdc39a87f70e8a00142e8816f02521bfc10d80f721be0704013400b833a1bfa003c0af0e62)) (q (ReplayFast.packedGroup 3 0xac054400b805e0522004c733006d00160148004800f003c000c009000e1d6c01980170006006c013868b01ee01dc03880110a3e0004001914b10762cdc00383f1002a251c005401b800e00740c2801b003a001c1bd81850002000c1c586c30e662cdc41f8f4f06c21a6407b81070d06086c06b80bf026e095a00ec00700062cdc0008733002e22ac4008859003e1b247ff85d3034a1e9c1378db3003a01c45a9817e803f004428f86c3000e000452a888906f60d8437382ef170e25e414e899d0585005e0c0800707ba0604003801f0361002600480cb000e06040b7800302aa00043998b37112221f44558801002e) (q (ReplayFast.packedGroup 2 0x640044007800e00042e880da800b1c5400380010eb636b406480b5004e01c4002868b034d001600380011b5a00140c74009801a0572003c001000a00240bc8007016e063a003cb370232001c75440098012006405b8e1080131bfc59b800900161ccc59b8ea9166e002410d800f009e02a2007c0130816) (ReplayFast.packedGroup 0 0x1fc6000c00380050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32512 : (runProg 6 (evenMask 217) (s32512,get4 s32512 0) p32512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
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
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h56 h64 h72 h78 h84 h90 h95 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u31 := (R u95 Z1553 95)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32512 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z814 1),Z4807,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,Z5741,Z1741,Z1741⟩,⟨Z2459,(R Z7356 u28 28),Z2459,Z2459⟩⟩,⟨⟨Z164,Z3806,Z164,Z164⟩,⟨Z1047,(R Z5136 u84 84),Z1047,Z1047⟩,⟨Z1871,Z6306,Z1871,Z1871⟩,⟨(R u56 (R u52 Z2672 52) 56),(R Z7646 u28 28),(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4152 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u56 Z1198 56),(R Z5316 u90 90),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u71 Z2010 71),Z6773,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z598 u108 108),Z4487,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u95 Z1580 95),Z5484,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2253,(R Z6993 u28 28),Z2253,Z2253⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z875,Z4866,Z875,Z875⟩,⟨Z1761,Z5817,Z1761,Z1761⟩,⟨(R Z2503 u108 108),Z7474,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z5172 u84 84),Z1077,Z1077⟩,⟨Z1911,(R Z6409 u28 28),Z1911,Z1911⟩,⟨(R Z2743 u54 54),Z7712,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u78 Z467 78),Z4228,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1276 121),(R Z5363 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u56 Z2047 56),(R Z6829 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u78 Z681 78),Z4563,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1606,Z5524,Z1606,Z1606⟩,⟨(R Z2316 u46 46),(R Z7078 u108 108),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R (R Z5076 u84 84) u90 90),Z926,Z926⟩,⟨(R u107 Z1805 107),Z5858,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2547 121),Z7540,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3980 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1123,Z5212,Z1123,Z1123⟩,⟨Z1951,(R Z6518 u108 108),Z1951,Z1951⟩,⟨(R u126 Z2815 126),(R (R Z7759 u28 28) u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4322,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u95 Z1372 95),(R Z5401 u90 90),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u57 Z2102 57),Z6871,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z707 7),Z4660,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1650,Z5606,Z1650,Z1650⟩,⟨(R u126 Z2380 126),(R Z7159 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3750,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u52 Z977 52),(R Z5108 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1833,Z6077,Z1833,Z1833⟩,⟨(R u52 Z2619 52),(R Z7592 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4030,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z5270,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1974,Z6654,Z1974,Z1974⟩,(R u56 (R u52 Z2885 52) 56)⟩,⟨⟨Z561,Z4384,Z561,Z561⟩,⟨Z1447,Z5449,Z1447,Z1447⟩,⟨(R Z2162 u46 46),Z6898,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u126 Z3306 126)⟩,⟨⟨Z758,(R Z4762 u84 84),Z758,Z758⟩,⟨(R u65 Z1704 65),Z5670,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2427 u43 43) u63 63),(R (R Z7253 u28 28) u108 108),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3595,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z4821,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1749,Z5762,Z1749,Z1749⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7401 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3827,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1054,(R Z5146 u84 84),Z1054,Z1054⟩,⟨Z1879,Z6327,Z1879,Z1879⟩,⟨(R u56 (R u52 Z2678 52) 56),Z7667,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4166 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1210,(R Z5321 u90 90),Z1210,Z1210⟩,⟨(R u71 Z2018 71),Z6793,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z620 u14 14),Z4496,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u95 Z1585 95),Z5490,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2257,(R (R Z6997 u28 28) u108 108),Z2257,Z2257⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3647,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z882,Z4887,Z882,Z882⟩,⟨Z1765,Z5824,Z1765,Z1765⟩,⟨Z2507,Z7490,Z2507,Z2507⟩⟩,⟨⟨Z266,Z3868,Z266,Z266⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5178 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1921,Z6427,Z1921,Z1921⟩,⟨Z2757,Z7722,Z2757,Z2757⟩⟩,⟨⟨(R u78 Z479 78),(R Z4256 u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1282 u90 90),(R Z5375 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2061,(R Z6841 u28 28),Z2061,Z2061⟩,(R (R Z3120 u108 108) u123 123)⟩,⟨⟨(R u78 Z690 78),Z4582,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5530,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2323,(R Z7097 u28 28),Z2323,Z2323⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z954,(R (R Z5083 u84 84) u90 90),Z954,Z954⟩,⟨Z1820,Z5986,Z1820,Z1820⟩,⟨Z2560,Z7556,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z314 7),Z3990,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1127,Z5220,Z1127,Z1127⟩,⟨Z1955,(R Z6545 u28 28),Z1955,Z1955⟩,⟨Z2825,(R Z7819 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u107 Z535 107),Z4328,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1381,(R Z5410 u90 90),Z1381,Z1381⟩,⟨(R u121 Z2119 121),Z6885,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z720 7),Z4668,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),Z5634,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2388 126),Z7187,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 Z986 52),(R Z5115 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u52 Z1837 52),Z6098,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2651,Z7612,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z337 7),Z4044,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5285,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u7 Z1981 7),(R Z6674 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2935 57)⟩,⟨⟨Z575,Z4416,Z575,Z575⟩,⟨(R Z1472 u30 30),Z5456,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2186 u108 108),Z6938,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3321⟩,⟨⟨(R Z781 u14 14),Z4771,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1717,Z5689,Z1717,Z1717⟩,⟨Z2431,(R Z7279 u108 108),Z2431,Z2431⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),Z4839,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1753,Z5769,Z1753,Z1753⟩,⟨Z2482,Z7428,Z2482,Z2482⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3833,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1064,(R Z5152 u84 84),Z1064,Z1064⟩,⟨Z1897,(R Z6363 u28 28),Z1897,Z1897⟩,⟨(R u56 (R u52 Z2683 52) 56),Z7675,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4176 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R Z5328 u90 90),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R u71 Z2023 71),Z6805,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u78 Z628 78),Z4508,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u95 Z1590 95),Z5497,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨Z2261,Z7022,Z2261,Z2261⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,Z4896,Z897,Z897⟩,⟨(R Z1789 u43 43),Z5838,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2521 57),(R Z7502 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R Z271 u14 14),Z3876,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1103,(R Z5185 u84 84),Z1103,Z1103⟩,⟨Z1925,Z6473,Z1925,Z1925⟩,⟨(R Z2766 u125 125),(R Z7747 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z493,(R Z4282 u90 90),Z493,Z493⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5380 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z6847 u28 28),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u78 Z696 78),Z4628,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u95 Z1638 95),Z5560,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2336,Z7122,Z2336,Z2336⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3725,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R Z5092 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u52 Z1824 52),Z6007,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2596,Z7572,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z324 71),Z4004,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),Z5245,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1963,(R Z6550 u28 28),Z1963,Z1963⟩,⟨Z2863,Z7836,Z2863,Z2863⟩⟩,⟨⟨Z547,Z4332,Z547,Z547⟩,⟨Z1427,Z5429,Z1427,Z1427⟩,⟨(R u121 Z2126 121),Z6889,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u127 (R u95 Z3247 95) 127)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4701,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u65 Z1689 65),Z5648,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z7201,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3762,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1024,(R Z5123 u84 84),Z1024,Z1024⟩,⟨Z1851,Z6138,Z1851,Z1851⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7619 u108 108),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4130 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1184,Z5293,Z1184,Z1184⟩,⟨(R u7 Z1990 7),Z6723,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z583,Z4448,Z583,Z583⟩,⟨Z1490,Z5466,Z1490,Z1490⟩,⟨(R u107 Z2228 107),Z6953,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3331⟩,⟨⟨(R u78 Z787 78),(R Z4787 u90 90),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1729,Z5700,Z1729,Z1729⟩,⟨(R u127 Z2437 127),Z7306,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,Z4857,Z859,Z859⟩,⟨Z1757,Z5775,Z1757,Z1757⟩,⟨Z2495,(R (R Z7449 u28 28) u108 108),Z2495,Z2495⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1073,(R Z5166 u84 84),Z1073,Z1073⟩,⟨Z1903,Z6379,Z1903,Z1903⟩,⟨Z2719,(R Z7691 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z456,Z4213,Z456,Z456⟩,⟨(R u57 Z1242 57),(R Z5350 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u56 Z2038 56),Z6817,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u78 Z635 78),Z4546,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5509,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R Z2267 u43 43),Z7047,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3672,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5066 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1794,Z5845,Z1794,Z1794⟩,⟨(R u121 Z2538 121),Z7516,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,⟨Z1114,(R Z5202 u90 90),Z1114,Z1114⟩,⟨(R (R Z1945 u46 46) u54 54),Z6509,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),(R Z7754 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4306 u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5395 u90 90),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u57 Z2089 57),(R Z6865 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u78 Z702 78),Z4644,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u95 Z1642 95),Z5575,(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨(R Z2345 u125 125),(R Z7136 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,(R Z5098 u84 84),Z971,Z971⟩,⟨(R u52 Z1828 52),Z6030,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2610 u116 116),Z7582,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4020,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z5258,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1969,Z6634,Z1969,Z1969⟩,(R u127 Z2868 127)⟩,⟨⟨Z553,Z4362,Z553,Z553⟩,⟨(R Z1443 u90 90),Z5443,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2151,Z6894,Z2151,Z2151⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u71 Z746 71),(R Z4751 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),Z5664,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2422 u43 43) u63 63),Z7232,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,Z3512⟩⟩,⟨⟨⟨Z141,Z3780,Z141,Z141⟩,⟨Z1032,(R Z5131 u84 84),Z1032,Z1032⟩,⟨(R Z1867 u116 116),Z6211,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u56 (R u52 Z2667 52) 56),Z7635,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨Z387,(R Z4142 u84 84),Z387,Z387⟩,⟨Z1193,Z5301,Z1193,Z1193⟩,⟨(R u7 Z1996 7),(R Z6744 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z594 u108 108),Z4472,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5471,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6971,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3351⟩,⟨⟨(R u78 Z797 78),(R Z4797 u90 90),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1736,Z5728,Z1736,Z1736⟩,⟨(R u127 Z2441 127),Z7325,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),Z4811,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,Z5745,Z1743,Z1743⟩,⟨Z2461,Z7371,Z2461,Z2461⟩⟩,⟨⟨Z165,Z3808,Z165,Z165⟩,⟨Z1049,(R Z5138 u84 84),Z1049,Z1049⟩,⟨Z1873,Z6322,Z1873,Z1873⟩,⟨(R u56 (R u52 Z2673 52) 56),(R Z7647 u28 28),(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4158 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u56 Z1200 56),(R Z5317 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u71 Z2012 71),(R Z6783 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2952 121)⟩,⟨⟨Z599,Z4490,Z599,Z599⟩,⟨(R u95 Z1581 95),Z5486,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2254,(R Z6994 u28 28),Z2254,Z2254⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z877,Z4881,Z877,Z877⟩,⟨Z1762,Z5819,Z1762,Z1762⟩,⟨Z2504,(R Z7475 u108 108),Z2504,Z2504⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3863,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R Z5173 u84 84),Z1079,Z1079⟩,⟨Z1914,(R Z6410 u28 28),Z1914,Z1914⟩,⟨(R Z2744 u54 54),Z7718,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z470,Z4232,Z470,Z470⟩,⟨(R u121 Z1277 121),(R Z5365 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2052,Z6833,Z2052,Z2052⟩,Z3071⟩,⟨⟨(R u78 Z683 78),Z4564,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5525,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2318 u46 46),Z7083,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z938,(R (R Z5080 u84 84) u90 90),Z938,Z938⟩,⟨Z1814,Z5864,Z1814,Z1814⟩,⟨(R u121 Z2548 121),Z7552,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3984,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1124,Z5215,Z1124,Z1124⟩,⟨Z1952,Z6530,Z1952,Z1952⟩,⟨(R u126 Z2816 126),(R Z7762 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u107 Z526 107),Z4323,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u95 Z1373 95),(R Z5403 u90 90),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6873,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z710 7),Z4665,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1652,Z5613,Z1652,Z1652⟩,⟨(R u126 Z2382 126),Z7160,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3752,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u52 Z980 52),(R Z5109 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u52 Z1834 52),Z6078,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2620 52),(R (R Z7593 u28 28) u108 108),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4034,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u71 Z1167 71),Z5271,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1975,Z6655,Z1975,Z1975⟩,(R u56 Z2888 56)⟩,⟨⟨Z564,Z4392,Z564,Z564⟩,⟨Z1464,Z5450,Z1464,Z1464⟩,⟨Z2180,Z6900,Z2180,Z2180⟩,Z3317⟩,⟨⟨Z777,(R Z4763 u84 84),Z777,Z777⟩,⟨Z1706,Z5680,Z1706,Z1706⟩,⟨(R u107 Z2428 107),(R Z7256 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z845 65),Z4824,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1750,Z5764,Z1750,Z1750⟩,⟨(R (R Z2477 u46 46) u64 64),Z7405,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R Z189 u72 72),Z3829,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1056,(R Z5149 u84 84),Z1056,Z1056⟩,⟨Z1893,Z6358,Z1893,Z1893⟩,⟨(R u56 (R u52 Z2679 52) 56),Z7672,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4168 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5322 u90 90),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u71 Z2019 71),Z6795,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z621 u14 14),Z4505,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5492,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2258,(R Z7000 u28 28),Z2258,Z2258⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z4889,Z884,Z884⟩,⟨Z1771,Z5826,Z1771,Z1771⟩,⟨(R u57 Z2509 57),(R Z7491 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z268 u14 14),Z3873,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5179 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1922,(R Z6434 u108 108),Z1922,Z1922⟩,⟨Z2758,(R Z7741 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z481,(R Z4266 u90 90),Z481,Z481⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5376 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2067,(R Z6842 u28 28),Z2067,Z2067⟩,(R (R (R Z3121 u108 108) u116 116) u123 123)⟩,⟨⟨(R u78 Z692 78),Z4583,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u95 Z1633 95),Z5540,(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨Z2330,Z7101,Z2330,Z2330⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,(R (R Z5084 u84 84) u90 90),Z958,Z958⟩,⟨(R u52 Z1821 52),Z6002,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2576 52),Z7567,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u7 Z315 7),Z3992,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1128,Z5223,Z1128,Z1128⟩,⟨Z1957,(R Z6546 u28 28),Z1957,Z1957⟩,⟨(R u56 Z2826 56),Z7822,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u107 Z538 107),Z4329,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u95 Z1384 95),(R Z5413 u90 90),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6886,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u7 Z723 7),Z4676,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z5636,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7192 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 Z989 52),(R Z5117 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u52 Z1838 52),Z6114,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2652,Z7613,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z338 7),(R Z4124 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),Z5288,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1984 7),Z6686,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2936 57)⟩,⟨⟨Z577,Z4422,Z577,Z577⟩,⟨(R u95 Z1484 95),Z5457,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2187,Z6940,Z2187,Z2187⟩,Z3322⟩,⟨⟨Z783,Z4777,Z783,Z783⟩,⟨Z1718,Z5691,Z1718,Z1718⟩,⟨(R u127 (R u107 Z2433 107) 127),Z7280,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3617,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),Z4842,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1754,Z5770,Z1754,Z1754⟩,⟨Z2488,Z7438,Z2488,Z2488⟩⟩,⟨⟨Z194,Z3835,Z194,Z194⟩,⟨Z1067,(R Z5153 u84 84),Z1067,Z1067⟩,⟨Z1899,Z6374,Z1899,Z1899⟩,⟨(R u56 (R u52 Z2684 52) 56),Z7677,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩⟩,⟨⟨Z436,(R Z4182 u84 84),Z436,Z436⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5338 u90 90),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2030,Z6807,Z2030,Z2030⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u78 Z629 78),Z4528,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u95 Z1591 95),Z5499,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2262,(R Z7023 u108 108),Z2262,Z2262⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,Z4899,Z909,Z909⟩,⟨(R Z1790 u43 43),Z5839,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2524 57),Z7506,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R Z272 u14 14),Z3877,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1105,(R Z5188 u84 84),Z1105,Z1105⟩,⟨Z1928,(R Z6494 u28 28),Z1928,Z1928⟩,⟨(R Z2767 u125 125),(R Z7748 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z499,(R Z4284 u90 90),Z499,Z499⟩,⟨Z1341,(R Z5390 u90 90),Z1341,Z1341⟩,⟨(R (R Z2081 u72 72) u120 120),Z6857,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u78 Z699 78),Z4641,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u95 Z1639 95),Z5562,(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨Z2339,(R Z7131 u28 28),Z2339,Z2339⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3727,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R Z5095 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1825,Z6010,Z1825,Z1825⟩,⟨Z2605,Z7577,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z325 71),Z4010,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),Z5248,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1965,(R (R Z6554 u28 28) u108 108),Z1965,Z1965⟩,⟨Z2864,(R Z7845 u108 108),Z2864,Z2864⟩⟩,⟨⟨Z548,Z4340,Z548,Z548⟩,⟨Z1430,Z5433,Z1430,Z1430⟩,⟨(R u121 Z2128 121),Z6890,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨(R u71 Z740 71),Z4704,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),Z5653,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,Z7209,Z2401,Z2401⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,(R Z5125 u84 84),Z1025,Z1025⟩,⟨Z1857,Z6142,Z1857,Z1857⟩,⟨(R (R Z2663 u116 116) u123 123),Z7620,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4136 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1187,Z5294,Z1187,Z1187⟩,⟨(R u7 Z1992 7),Z6725,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2941 57)⟩,⟨⟨Z584,Z4452,Z584,Z584⟩,⟨(R Z1498 u125 125),Z5467,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u107 Z2230 107),(R Z6961 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3335⟩,⟨⟨(R u78 Z788 78),(R Z4792 u90 90),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1730,Z5703,Z1730,Z1730⟩,⟨(R u107 Z2438 107),(R Z7310 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,Z4861,Z864,Z864⟩,⟨Z1758,Z5777,Z1758,Z1758⟩,⟨Z2500,(R Z7452 u28 28),Z2500,Z2500⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1074,(R Z5167 u84 84),Z1074,Z1074⟩,⟨Z1905,Z6382,Z1905,Z1905⟩,⟨Z2735,(R Z7692 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z460,Z4215,Z460,Z460⟩,⟨(R u57 Z1245 57),(R Z5353 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2041,Z6818,Z2041,Z2041⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z651,Z4548,Z651,Z651⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5519,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2268,(R Z7049 u108 108),Z2268,Z2268⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z915 u90 90),(R Z5067 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u107 Z1796 107),Z5848,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2541 121),(R Z7523 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u78 Z293 78),(R Z3903 u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1118,(R Z5206 u90 90),Z1118,Z1118⟩,⟨(R (R Z1948 u46 46) u54 54),Z6510,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2803 126),(R (R Z7755 u28 28) u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4308 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5397 u90 90),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u57 Z2091 57),Z6868,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u78 Z703 78),Z4652,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1643,Z5579,Z1643,Z1643⟩,⟨(R Z2346 u125 125),Z7146,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,(R Z5100 u84 84),Z973,Z973⟩,⟨Z1829,Z6046,Z1829,Z1829⟩,⟨Z2611,(R Z7589 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z329 71),Z4022,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),Z5261,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1971,(R Z6638 u108 108),Z1971,Z1971⟩,(R u127 Z2869 127)⟩,⟨⟨Z555,Z4363,Z555,Z555⟩,⟨(R (R Z1444 u84 84) u90 90),Z5444,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2157 u46 46),Z6895,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4756 u84 84),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1700 65),Z5665,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2423 u43 43),Z7242,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3517⟩⟩,⟨⟨⟨Z153,Z3782,Z153,Z153⟩,⟨Z1038,(R Z5132 u84 84),Z1038,Z1038⟩,⟨(R (R Z1868 u108 108) u116 116),Z6269,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u52 Z2668 52),Z7637,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4144 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 Z1195 56),Z5305,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u7 Z1997 7),(R Z6754 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z595 u108 108),Z4474,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u126 Z1541 126),Z5481,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z6972 u28 28),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3352⟩,⟨⟨(R u78 Z800 78),Z4801,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1738,Z5730,Z1738,Z1738⟩,⟨(R u127 (R u107 Z2444 107) 127),Z7326,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z4814,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,Z5748,Z1744,Z1744⟩,⟨Z2463,Z7383,Z2463,Z2463⟩⟩,⟨⟨Z166,Z3809,Z166,Z166⟩,⟨Z1051,(R Z5141 u84 84),Z1051,Z1051⟩,⟨Z1874,Z6325,Z1874,Z1874⟩,⟨(R u52 Z2675 52),(R Z7651 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4160 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u56 Z1202 56),(R Z5319 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u71 Z2013 71),Z6787,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2953 121)⟩,⟨⟨Z615,Z4492,Z615,Z615⟩,⟨(R u95 Z1582 95),Z5488,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2255,(R Z6995 u28 28),Z2255,Z2255⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z879,Z4884,Z879,Z879⟩,⟨Z1763,Z5821,Z1763,Z1763⟩,⟨(R Z2505 u108 108),Z7476,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨Z1082,(R Z5174 u84 84),Z1082,Z1082⟩,⟨Z1919,(R Z6411 u28 28),Z1919,Z1919⟩,⟨Z2748,(R Z7719 u108 108),Z2748,Z2748⟩⟩,⟨⟨(R u78 Z473 78),Z4248,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u121 Z1279 121),(R Z5366 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2057,Z6834,Z2057,Z2057⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u78 Z684 78),Z4568,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5526,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2319 u46 46),Z7084,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,(R (R Z5081 u84 84) u90 90),Z940,Z940⟩,⟨Z1818,Z5954,Z1818,Z1818⟩,⟨(R u121 Z2550 121),(R Z7553 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z3986 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1125,Z5216,Z1125,Z1125⟩,⟨Z1953,(R Z6538 u28 28),Z1953,Z1953⟩,⟨(R u126 Z2818 126),(R (R Z7765 u28 28) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4325,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1375,(R Z5404 u90 90),Z1375,Z1375⟩,⟨(R u121 Z2115 121),(R Z6874 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z714 7),Z4666,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1658,Z5615,Z1658,Z1658⟩,⟨(R u126 (R u78 Z2384 78) 126),Z7162,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3753,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,(R Z5111 u84 84),Z982,Z982⟩,⟨(R u52 Z1835 52),Z6079,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2623 52),(R Z7594 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z335 7),Z4036,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5273,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z1976,(R Z6658 u108 108),Z1976,Z1976⟩,(R u56 (R u52 Z2897 52) 56)⟩,⟨⟨Z573,Z4396,Z573,Z573⟩,⟨(R (R Z1469 u30 30) u31 31),Z5452,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R Z2183 u108 108),Z6911,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3318⟩,⟨⟨(R Z779 u14 14),(R Z4764 u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1712,Z5683,Z1712,Z1712⟩,⟨Z2429,Z7266,Z2429,Z2429⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3613,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z847 65),Z4834,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1751,Z5766,Z1751,Z1751⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7413 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3830,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1058,(R Z5150 u84 84),Z1058,Z1058⟩,⟨Z1894,Z6359,Z1894,Z1894⟩,⟨(R u52 Z2680 52),Z7673,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4170 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R Z5323 u90 90),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R u71 Z2021 71),(R Z6796 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨Z625,Z4506,Z625,Z625⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5494,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2259,Z7010,Z2259,Z2259⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z885,Z4890,Z885,Z885⟩,⟨(R Z1787 u43 43),Z5830,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2512 57),Z7495,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z269 u14 14),Z3874,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5181 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1923,Z6469,Z1923,Z1923⟩,⟨Z2761,(R Z7742 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u78 Z484 78),(R Z4274 u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5377 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2078 u72 72),(R Z6843 u28 28),(R Z2078 u72 72),(R Z2078 u72 72)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨(R u78 Z693 78),Z4584,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u95 Z1634 95),Z5544,(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨Z2332,Z7107,Z2332,Z2332⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,(R (R Z5086 u84 84) u90 90),Z961,Z961⟩,⟨Z1822,Z6005,Z1822,Z1822⟩,⟨(R Z2585 u54 54),(R Z7568 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z316 7),Z4000,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,Z5233,Z1129,Z1129⟩,⟨Z1960,(R Z6547 u28 28),Z1960,Z1960⟩,⟨(R u56 Z2831 56),(R Z7823 u108 108),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z540,Z4330,Z540,Z540⟩,⟨(R Z1391 u123 123),Z5420,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6887,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u127 Z3245 127)⟩,⟨⟨(R u71 Z733 71),Z4680,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1668 1),Z5641,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2391 126),Z7196,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3759,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z991 u28 28),(R Z5121 u84 84),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1845,Z6126,Z1845,Z1845⟩,⟨Z2658,Z7617,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4126 u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5290,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u7 Z1986 7),Z6713,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2938 57)⟩,⟨⟨Z578,Z4424,Z578,Z578⟩,⟨(R u95 Z1485 95),Z5462,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R Z2188 u108 108),(R Z6949 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3323⟩,⟨⟨(R Z784 u14 14),Z4780,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1723,Z5693,Z1723,Z1723⟩,⟨(R u107 Z2434 107),Z7282,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3619,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),Z4845,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1755,Z5772,Z1755,Z1755⟩,⟨Z2489,(R Z7447 u28 28),Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3837,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,(R Z5155 u84 84),Z1070,Z1070⟩,⟨Z1900,Z6377,Z1900,Z1900⟩,⟨(R u56 (R u52 Z2685 52) 56),(R Z7678 u108 108),(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩⟩,⟨⟨Z440,(R Z4184 u84 84),Z440,Z440⟩,⟨Z1235,(R Z5342 u90 90),Z1235,Z1235⟩,⟨Z2032,(R Z6808 u28 28),Z2032,Z2032⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u78 Z631 78),Z4532,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5501,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R Z2264 u43 43),Z7024,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5061 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1791 u43 43),Z5841,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2525 57),Z7507,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u78 Z290 78),Z3878,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1108,(R Z5198 u90 90),Z1108,Z1108⟩,⟨Z1931,(R Z6495 u28 28),Z1931,Z1931⟩,⟨(R Z2769 u125 125),(R Z7749 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z514,(R Z4286 u90 90),Z514,Z514⟩,⟨Z1355,(R Z5392 u90 90),Z1355,Z1355⟩,⟨(R (R Z2082 u72 72) u120 120),Z6863,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u78 Z700 78),Z4642,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u95 Z1640 95),Z5564,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R Z2342 u125 125),(R Z7132 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3729,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),(R Z5096 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u52 Z1826 52),(R Z6014 u108 108),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2607 u116 116),(R Z7578 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4012,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),Z5251,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1966,(R (R Z6555 u28 28) u108 108),Z1966,Z1966⟩,(R u127 Z2865 127)⟩,⟨⟨Z550,Z4344,Z550,Z550⟩,⟨(R (R Z1441 u84 84) u90 90),Z5437,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2136,(R Z6891 u28 28),Z2136,Z2136⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R u71 Z742 71),Z4714,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z5656,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2403,(R Z7217 u28 28),Z2403,Z2403⟩,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1028,(R Z5128 u84 84),Z1028,Z1028⟩,⟨(R (R Z1865 u108 108) u116 116),Z6146,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R (R Z2664 u116 116) u123 123),Z7622,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4138 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 Z1189 56),Z5296,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u7 Z1993 7),(R Z6738 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2943 57)⟩,⟨⟨Z586,Z4462,Z586,Z586⟩,⟨(R u126 Z1530 126),Z5468,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2233 107),Z6964,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3337⟩,⟨⟨Z794,(R Z4793 u90 90),Z794,Z794⟩,⟨Z1734,Z5710,Z1734,Z1734⟩,⟨(R u127 (R u107 Z2439 107) 127),Z7314,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z866,Z4862,Z866,Z866⟩,⟨Z1759,Z5781,Z1759,Z1759⟩,⟨(R Z2501 u108 108),Z7462,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3859,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1075,(R Z5168 u84 84),Z1075,Z1075⟩,⟨Z1908,(R Z6386 u108 108),Z1908,Z1908⟩,⟨(R Z2740 u54 54),(R Z7696 u28 28),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R Z461 u14 14),Z4216,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u57 Z1248 57),(R Z5356 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u56 Z2042 56),(R Z6819 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u78 Z679 78),Z4561,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5521,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2295,Z7062,Z2295,Z2295⟩,Z3412⟩⟩,⟨⟨⟨Z35,Z3677,Z35,Z35⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5071 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1797,Z5853,Z1797,Z1797⟩,⟨(R u121 Z2542 121),(R Z7525 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z296 u72 72),Z3966,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1119,Z5210,Z1119,Z1119⟩,⟨(R (R Z1949 u46 46) u54 54),Z6511,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),(R Z7756 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4316,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1365 u28 28),(R Z5398 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2093 57),Z6869,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u78 Z704 78),Z4656,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1646,Z5582,Z1646,Z1646⟩,⟨(R Z2347 u125 125),Z7152,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u52 Z974 52),(R Z5103 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1831,Z6058,Z1831,Z1831⟩,⟨(R Z2612 u116 116),(R Z7590 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4024,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z5266,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1972,Z6642,Z1972,Z1972⟩,(R Z2874 u120 120)⟩,⟨⟨Z557,Z4364,Z557,Z557⟩,⟨(R Z1445 u84 84),Z5446,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2159 u46 46),Z6896,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z749 71),(R Z4758 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z5667,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2425 u63 63),(R Z7251 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3519⟩⟩,⟨⟨⟨Z162,Z3801,Z162,Z162⟩,⟨Z1044,(R Z5133 u84 84),Z1044,Z1044⟩,⟨(R (R Z1869 u108 108) u116 116),Z6271,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u52 Z2670 52),Z7638,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4148 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1196,Z5308,Z1196,Z1196⟩,⟨Z1998,Z6758,Z1998,Z1998⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z596 u108 108),Z4485,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5482,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6976,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3353⟩,⟨⟨Z803,Z4803,Z803,Z803⟩,⟨Z1739,Z5736,Z1739,Z1739⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7337,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3594,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z4820,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z5761,Z1746,Z1746⟩,⟨Z2472,(R Z7384 u108 108),Z2472,Z2472⟩⟩,⟨⟨Z182,Z3823,Z182,Z182⟩,⟨Z1053,(R Z5142 u84 84),Z1053,Z1053⟩,⟨Z1876,Z6326,Z1876,Z1876⟩,⟨(R u56 (R u52 Z2677 52) 56),Z7661,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4162 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1203,(R Z5320 u90 90),Z1203,Z1203⟩,⟨(R u71 Z2016 71),(R Z6789 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z618,Z4494,Z618,Z618⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5489,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2256,(R Z6996 u28 28),Z2256,Z2256⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z881,Z4885,Z881,Z881⟩,⟨Z1764,Z5823,Z1764,Z1764⟩,⟨(R Z2506 u108 108),Z7478,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨Z263,Z3866,Z263,Z263⟩,⟨Z1088,(R Z5176 u84 84),Z1088,Z1088⟩,⟨Z1920,Z6425,Z1920,Z1920⟩,⟨Z2755,Z7720,Z2755,Z2755⟩⟩,⟨⟨(R u78 Z477 78),(R Z4254 u90 90),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 Z1280 121),(R Z5371 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2058,(R Z6840 u28 28),Z2058,Z2058⟩,(R (R (R Z3118 u108 108) u116 116) u123 123)⟩,⟨⟨(R u78 Z689 78),Z4581,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5528,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R Z2320 u46 46),Z7089,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,(R (R Z5082 u84 84) u90 90),Z943,Z943⟩,⟨Z1819,Z5974,Z1819,Z1819⟩,⟨(R u121 Z2551 121),Z7554,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z3988 u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1126,Z5218,Z1126,Z1126⟩,⟨Z1954,(R Z6542 u28 28),Z1954,Z1954⟩,⟨(R Z2821 u120 120),(R Z7804 u108 108),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u107 Z532 107),Z4327,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u95 Z1379 95),(R Z5406 u90 90),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u121 Z2117 121),Z6884,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z716 7),Z4667,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z5630,Z1659,Z1659⟩,⟨(R u126 Z2386 126),Z7182,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3475⟩⟩,⟨⟨⟨Z87,Z3754,Z87,Z87⟩,⟨(R u52 Z983 52),(R Z5113 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1836,Z6082,Z1836,Z1836⟩,⟨Z2632,(R Z7596 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z336 7),Z4042,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),Z5275,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,Z6670,Z1977,Z1977⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,⟨⟨Z574,Z4414,Z574,Z574⟩,⟨(R (R Z1470 u30 30) u31 31),Z5454,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R Z2185 u108 108),Z6926,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3319⟩,⟨⟨(R Z780 u14 14),(R Z4766 u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1713,Z5685,Z1713,Z1713⟩,⟨(R u127 Z2430 127),Z7278,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3615,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),Z4836,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1752,Z5768,Z1752,Z1752⟩,⟨(R (R Z2480 u46 46) u64 64),Z7417,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R Z191 u84 84),Z3832,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1060,(R Z5151 u84 84),Z1060,Z1060⟩,⟨Z1895,(R Z6362 u28 28),Z1895,Z1895⟩,⟨(R u52 Z2681 52),(R Z7674 u108 108),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4172 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1232 u72 72) u120 120),(R Z5325 u90 90),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R u71 Z2022 71),Z6800,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u78 Z626 78),Z4507,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5495,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2260,Z7016,Z2260,Z2260⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,Z4892,Z887,Z887⟩,⟨Z1788,Z5833,Z1788,Z1788⟩,⟨(R u57 Z2518 57),Z7500,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z270,Z3875,Z270,Z270⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5183 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1924,Z6471,Z1924,Z1924⟩,⟨Z2764,(R Z7743 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R Z490 u90 90),(R Z4276 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1312 u28 28),(R Z5378 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2079 u72 72) u120 120),(R (R Z6844 u28 28) u108 108),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u78 Z695 78),Z4624,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u95 Z1637 95),Z5549,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2334,Z7112,Z2334,Z2334⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R Z5090 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1823,Z6006,Z1823,Z1823⟩,⟨Z2592,Z7571,Z2592,Z2592⟩⟩,⟨⟨(R u7 Z317 7),Z4002,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),Z5241,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1962,(R Z6549 u28 28),Z1962,Z1962⟩,⟨(R u127 Z2862 127),(R Z7833 u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z546,Z4331,Z546,Z546⟩,⟨Z1426,Z5423,Z1426,Z1426⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6888,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u127 (R u95 Z3246 95) 127)⟩,⟨⟨(R u71 Z736 71),Z4688,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),Z5645,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z7198 u108 108),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3760,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z5122 u84 84),Z1023,Z1023⟩,⟨Z1848,(R Z6130 u28 28),Z1848,Z1848⟩,⟨(R (R Z2660 u116 116) u123 123),Z7618,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4128 u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,Z5292,Z1182,Z1182⟩,⟨(R u7 Z1987 7),(R Z6721 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z580,Z4432,Z580,Z580⟩,⟨(R u95 Z1487 95),Z5465,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u107 Z2226 107),Z6951,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3326⟩,⟨⟨(R u78 Z785 78),Z4782,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1725,Z5696,Z1725,Z1725⟩,⟨(R u127 Z2435 127),Z7301,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z4847,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,Z5774,Z1756,Z1756⟩,⟨Z2490,(R Z7448 u28 28),Z2490,Z2490⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3840,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,(R Z5165 u84 84),Z1072,Z1072⟩,⟨Z1902,Z6378,Z1902,Z1902⟩,⟨(R u52 Z2686 52),(R Z7690 u28 28),(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨Z450,Z4208,Z450,Z450⟩,⟨(R u57 Z1239 57),(R Z5344 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u56 Z2036 56),Z6812,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u78 Z632 78),Z4536,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5504,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R Z2266 u43 43),(R Z7043 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5065 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1793 107),Z5843,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2535 121),(R Z7512 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u78 Z291 78),Z3879,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1112,(R Z5200 u90 90),Z1112,Z1112⟩,⟨Z1937,Z6506,Z1937,Z1937⟩,⟨(R Z2770 u125 125),(R Z7753 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4288 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1361,(R Z5393 u90 90),Z1361,Z1361⟩,⟨Z2083,Z6864,Z2083,Z2083⟩,(R u126 Z3200 126)⟩,⟨⟨(R u78 Z701 78),Z4643,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u95 Z1641 95),Z5570,(R u95 Z1641 95),(R u95 Z1641 95)⟩,⟨(R Z2344 u125 125),(R (R Z7133 u28 28) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3732,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,(R Z5097 u84 84),Z969,Z969⟩,⟨Z1827,Z6026,Z1827,Z1827⟩,⟨(R Z2608 u116 116),Z7581,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4018,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),Z5256,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1968,Z6630,Z1968,Z1968⟩,(R u127 Z2866 127)⟩,⟨⟨Z551,Z4361,Z551,Z551⟩,⟨(R (R Z1442 u84 84) u90 90),Z5441,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2140,Z6893,Z2140,Z2140⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4716,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u65 Z1695 65),Z5661,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2405,Z7221,Z2405,Z2405⟩,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3778,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1030,(R Z5130 u84 84),Z1030,Z1030⟩,⟨(R Z1866 u108 108),Z6209,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2665 u123 123),(R Z7633 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4140 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 Z1191 56),Z5299,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u7 Z1995 7),Z6742,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2944 57)⟩,⟨⟨Z589,Z4464,Z589,Z589⟩,⟨(R u126 Z1535 126),Z5469,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6965,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3339⟩,⟨⟨(R u78 Z796 78),(R Z4794 u90 90),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1735,Z5715,Z1735,Z1735⟩,⟨(R u107 Z2440 107),(R Z7322 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z869,Z4863,Z869,Z869⟩,⟨Z1760,Z5784,Z1760,Z1760⟩,⟨(R Z2502 u108 108),Z7468,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3860,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R Z5170 u84 84),Z1076,Z1076⟩,⟨Z1909,Z6390,Z1909,Z1909⟩,⟨(R Z2741 u54 54),Z7706,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R Z462 u14 14),Z4226,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1274 121),(R Z5361 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u56 Z2044 56),Z6823,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u78 Z680 78),Z4562,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u95 Z1600 95),Z5522,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2310,Z7076,Z2310,Z2310⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R (R Z5073 u84 84) u90 90),Z917,Z917⟩,⟨(R u107 Z1799 107),Z5855,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2544 121),(R Z7530 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3978 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1121,Z5211,Z1121,Z1121⟩,⟨(R (R Z1950 u46 46) u54 54),Z6514,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),(R Z7758 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z522,Z4321,Z522,Z522⟩,⟨Z1370,(R Z5399 u90 90),Z1370,Z1370⟩,⟨(R u57 Z2100 57),(R Z6870 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3204 126)⟩,⟨⟨Z705,Z4658,Z705,Z705⟩,⟨Z1649,Z5596,Z1649,Z1649⟩,⟨(R u126 Z2377 126),Z7158,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z976,(R Z5107 u84 84),Z976,Z976⟩,⟨(R u52 Z1832 52),Z6074,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2613,(R Z7591 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z331 71),Z4028,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5269,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z1973,Z6653,Z1973,Z1973⟩,(R u56 (R u52 Z2884 52) 56)⟩,⟨⟨Z559,Z4376,Z559,Z559⟩,⟨(R (R Z1446 u84 84) u90 90),Z5447,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2161 u46 46),(R Z6897 u108 108),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4761 u84 84),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u65 Z1703 65),Z5668,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z7252 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3521⟩⟩,⟨⟨⟨Z163,Z3805,Z163,Z163⟩,⟨Z1046,(R Z5134 u84 84),Z1046,Z1046⟩,⟨(R (R Z1870 u108 108) u116 116),Z6294,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u56 (R u52 Z2671 52) 56),(R Z7645 u28 28),(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4150 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u56 Z1197 56),(R Z5315 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2007 71),(R Z6760 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z597 u108 108),Z4486,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5483,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6986,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3355⟩,⟨⟨(R Z809 u72 72),Z4806,(R Z809 u72 72),(R Z809 u72 72)⟩,⟨Z1740,Z5738,Z1740,Z1740⟩,⟨Z2454,Z7347,Z2454,Z2454⟩,Z3579⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32512 ok32512)
