import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s37522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 57349) (lf 57349)) (node (lf 2617548835) (lf 7527172385566955733016) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 9371972922318135263308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876195) (lf 7453151215494289850380) (lf 1876195) (lf 1876195))) (node (node (lf 40134926082057) (lf 3359091) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532859376786243596) (lf 116559775957036) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 112713499443340) (lf 1103503964429336596) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826438291503) (lf 972878684514615316) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879456905) (lf 126452897726504) (lf 11879456905) (lf 11879456905)) (node (lf 65425170161703) (lf 112163608428616) (lf 65425170161703) (lf 65425170161703)) (node (lf 14967054547) (lf 1103500668712976446) (lf 14967054547) (lf 14967054547)) (node (lf 1693419988264583256) (lf 7969759141945038684196) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12416393365) (lf 1116998269764829248) (lf 12416393365) (lf 12416393365)) (node (lf 175926223028272) (lf 9150620988537844842550) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610245001371) (lf 828752500516749320) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 972881985465417790) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335429) (lf 3391821) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 9372062965723380514840) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964805) (lf 8486529214475047567450) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 7305604284502109274124) (lf 15369543845) (lf 15369543845))) (node (node (lf 1400971) (lf 3441021) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 8265006130714777223212) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 1103473179177041956) (lf 14966972619) (lf 14966972619)) (node (lf 2105583) (lf 6272631657866327261206) (lf 2105583) (lf 2105583))) (node (node (lf 14161240211) (lf 12214919222) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 123159530176596) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568621060294) (lf 134705073340496) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2007229) (lf 891802891542118436) (lf 2007229) (lf 2007229))) (node (node (lf 120407194820755) (lf 1026932874555457612) (lf 120407194820755) (lf 120407194820755)) (node (lf 1597507) (lf 9371864829330008408128) (lf 1597507) (lf 1597507)) (node (lf 14832853197) (lf 828755799051681800) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 999917876880851032) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 15435874344) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 1103486371437723656) (lf 14564270277) (lf 14564270277)) (node (lf 16577781959) (lf 882806691430170636) (lf 16577781959) (lf 16577781959))) (node (node (lf 385041) (lf 123154362793995) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 8265096202707324796972) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1103486373450989606) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 891813891356016662) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 15033491552) (lf 1237015) (lf 1237015)) (node (lf 136352328261784) (lf 139653278580836) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526426767385) (lf 6051198663690790535176) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153061708849987774) (lf 1071957877524906022) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 990895282450497676) (lf 1026940568519524363) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 15235375299) (lf 9372062987713613070400) (lf 15235375299) (lf 15235375299)) (node (lf 15101321435) (lf 999900281473581064) (lf 15101321435) (lf 15101321435)) (node (lf 3260711) (lf 8191327255104513048646) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3391845) (lf 13221798021) (lf 13221798021)) (node (lf 1333091880732508168) (lf 1026937269984591912) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8043708269824413548682) (lf 1103492968776024076) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040009) (lf 7305586274501646270484) (lf 2040009) (lf 2040009))) (node (node (lf 1695879) (lf 1008889888743620632) (lf 1695879) (lf 1695879)) (node (lf 12953460909) (lf 116560447045686) (lf 12953460909) (lf 12953460909)) (node (lf 51132995510293) (lf 1103492971191943216) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523817079) (lf 855785094605422618) (lf 8523817079) (lf 8523817079))) (node (node (lf 13745439023113) (lf 981884783385329718) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341855) (lf 8412616117599299239990) (lf 8523341855) (lf 8523341855)) (node (lf 136904298930377) (lf 7231799291609604079624) (lf 136904298930377) (lf 136904298930377)) (node (lf 3252619) (lf 972878685991010346) (lf 3252619) (lf 3252619))) (node (node (lf 14966579351) (lf 7084324427007554584600) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 9371981927318366765128) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690018385) (lf 7969903241739952013320) (lf 53332690018385) (lf 53332690018385)) (lf 3309873)))) (node (node (node (node (lf 548869) (lf 3162439) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 9150485864056349065240) (lf 11476967587) (lf 11476967587)) (node (lf 12027628456416746422278) (lf 9150566961834990714964) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15504007331) (lf 8781316788803793485836) (lf 15504007331) (lf 15504007331))) (node (node (lf 79791760605869320014209030) (lf 3375481) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 103915460059301) (lf 126455380754476) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 134702523662358) (lf 1695823) (lf 1695823)) (node (lf 1958119) (lf 882786896194338836) (lf 1958119) (lf 1958119))) (node (node (lf 1812111379) (lf 139646432772107) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091763) (lf 125357748158536) (lf 105015777091763) (lf 105015777091763)) (node (lf 16577716441) (lf 134703328395332) (lf 16577716441) (lf 16577716441)) (node (lf 16712130777) (lf 7453277329477995986980) (lf 16712130777) (lf 16712130777))) (node (node (lf 119309428007061) (lf 954873081225707592) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115691389105) (lf 7822320312737077985344) (lf 106115691389105) (lf 106115691389105)) (node (lf 999920078253801626) (lf 7453223270889304653832) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211535) (lf 972885284000301124) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597575) (lf 3244369) (lf 1597575) (lf 1597575)) (node (lf 125355869642914) (lf 918828887084204072) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166964745) (lf 9150621011627589025888) (lf 48933166964745) (lf 48933166964745)) (node (lf 56631493189671) (lf 828752500785184780) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3154468903) (lf 7527172396562072010796) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 134702523777060) (lf 16040845519) (lf 16040845519)) (node (lf 17181819056) (lf 6494001593950499291158) (lf 17181819056) (lf 17181819056))) (node (node (lf 46730922074117) (lf 12885426187) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076626847213796245654) (lf 139652204838996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568620961942) (lf 5460866824533992112136) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 69826438225983) (lf 7969759143044550311974) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1548443) (lf 981901273039798283) (lf 1548443) (lf 1548443)) (node (lf 6644342851) (lf 9150539929242110165056) (lf 6644342851) (lf 6644342851)) (node (lf 1843421) (lf 7231916385199915925512) (lf 1843421) (lf 1843421)) (node (lf 3424537) (lf 882809985938522174) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3162463) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 918839882200645672) (lf 127005875364007) (lf 127005875364007)) (node (lf 972888033719779464) (lf 134699301863432) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131407143297191) (lf 972878683977744396) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 774702701744422923) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 8265123224305089069100) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 134701315129382) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 855766397941694486) (lf 1859795) (lf 1859795))) (node (node (lf 10256524826167014998022) (lf 15301959780) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 172627486720026) (lf 7379562420672666271798) (lf 172627486720026) (lf 172627486720026)) (node (lf 16711885013) (lf 7010429355525432049672) (lf 16711885013) (lf 16711885013)) (node (lf 17249067233) (lf 7969849215037097885734) (lf 17249067233) (lf 17249067233))) (node (node (lf 6375596059) (lf 1144034160575987723) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150531) (lf 9371864833728054919240) (lf 55530505150531) (lf 55530505150531)) (node (lf 140202833862863) (lf 855758701360300040) (lf 140202833862863) (lf 140202833862863)) (lf 3457321))) (node (node (node (lf 319495) (lf 3539301) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 1026940568519524392) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 1103464382010146836) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040681643) (lf 738671708118220820) (lf 16040681643) (lf 16040681643))) (node (node (lf 7600842271574581133446) (lf 1143997877296545816) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 126456051843126) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 134702926594110) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800631) (lf 7305793443383040573466) (lf 8523800631) (lf 8523800631))) (node (node (lf 1261056275853262868) (lf 1026920777309929483) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 140200686117023) (lf 8265060179407863906358) (lf 140200686117023) (lf 140200686117023)) (node (lf 52233044189211) (lf 8191029983444245594120) (lf 52233044189211) (lf 52233044189211)) (node (lf 3514795) (lf 891813893100847152) (lf 3514795) (lf 3514795))) (node (node (lf 1843359) (lf 100065759117336) (lf 1843359) (lf 1843359)) (node (lf 117111747322053) (lf 8412670172889455689804) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457315920) (lf 8781623031379431981064) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522871)))) (node (node (node (node (lf 548875) (lf 3293511) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 8265096191712208519192) (lf 12013854883) (lf 12013854883)) (node (lf 13490512067) (lf 9371954912317672259668) (lf 13490512067) (lf 13490512067)) (node (lf 59930162274341) (lf 7305586270103599759372) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 900803497552822404) (lf 3473785) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390243469) (lf 7379517379178834346028) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 134700241387542) (lf 7449747535) (lf 7449747535)) (node (lf 17114718439) (lf 8191246162823429537812) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 900814488306286603) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 116561923440716) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577667223) (lf 134703462613062) (lf 16577667223) (lf 16577667223)) (node (lf 16711884985) (lf 882806693040783396) (lf 16711884985) (lf 16711884985))) (node (node (lf 119309428007049) (lf 1008916274136809483) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115557171377) (lf 9150485886046581620800) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510321755) (lf 828753600028393480) (lf 6510321755) (lf 6510321755)) (node (lf 3326223) (lf 108863999836230) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 125355869642884) (lf 12214255656) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852041) (lf 1103458883646619656) (lf 48933703852041) (lf 48933703852041)) (node (lf 13208400242012121219142) (lf 7453232280287582666764) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 112711552868493) (lf 3473791) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 9150485875051465343020) (lf 7449468967) (lf 7449468967)) (node (lf 44535388905489) (lf 1103492970386636836) (lf 44535388905489) (lf 44535388905489)) (node (lf 974899) (lf 7969741119849947774998) (lf 974899) (lf 974899))) (node (node (lf 1243039678253408260) (lf 13691314252) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 136902151184567) (lf 136354072559706) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769429) (lf 6272523563778688778248) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884026638398) (lf 7969786164642314584102) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12684845197) (lf 1026937272601968724) (lf 12684845197) (lf 12684845197)) (node (lf 13356277955) (lf 9150566950839874437184) (lf 13356277955) (lf 13356277955)) (node (lf 1826911) (lf 7969786148149640167432) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 972881979022901310) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000343173) (lf 3342687) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 1026926274868150312) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175256455500821782538) (lf 666609718516678668) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16711999717) (lf 891789697402585100) (lf 16711999717) (lf 16711999717))) (node (node (lf 1302673) (lf 864774700399067160) (lf 1302673) (lf 1302673)) (node (lf 35737416572945) (lf 9150611975841031946284) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728659) (lf 134702523826218) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 7453376400973216923670) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834835) (lf 16643981323) (lf 100615582834835) (lf 100615582834835)) (node (lf 1581245) (lf 8412580088802280210486) (lf 1581245) (lf 1581245)) (node (lf 15101272217) (lf 666607517010395144) (lf 15101272217) (lf 15101272217)) (node (lf 17249018049) (lf 7969885243834116915238) (lf 17249018049) (lf 17249018049))) (node (node (lf 1302683) (lf 1144037459715145824) (lf 1302683) (lf 1302683)) (node (lf 55531042054213) (lf 9150539933640156676168) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967070879) (lf 882780299124572168) (lf 14967070879) (lf 14967070879)) (lf 3244331))) (node (node (node (lf 1368199) (lf 3539303) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 1117015860944044072) (lf 1417261) (lf 1417261)) (node (lf 51132727140365) (lf 1103475377126588436) (lf 51132727140365) (lf 51132727140365)) (node (lf 15973564586) (lf 7969741118750436147220) (lf 15973564586) (lf 15973564586))) (node (node (lf 5435957261) (lf 100064618266664) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 112163071557696) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237781) (lf 16443179088) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130743) (lf 6272640672762163413028) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715094462613) (lf 900825487650652224) (lf 101715094462613) (lf 101715094462613)) (node (lf 1144019871287656622) (lf 9371900852629469298742) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 12765570287955625000986) (lf 828747002958528520) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211529) (lf 891809488611885104) (lf 3211529) (lf 3211529))) (node (node (lf 1843353) (lf 116558433779736) (lf 1843353) (lf 1843353)) (node (lf 117111478853765) (lf 8265123241897275113548) (lf 117111478853765) (lf 117111478853765)) (node (lf 17248821471) (lf 6051198665889813790732) (lf 17248821471) (lf 17248821471)) (lf 3522875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 8412724187497681911832) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503843527) (lf 8412724223781565628506) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076771388835266596) (lf 6272586616372495335436) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 352267) (lf 3219847) (lf 352267) (lf 352267)) (node (lf 846773498580123788) (lf 7379562415175108132908) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989319) (lf 1103472078994309146) (lf 6375989319) (lf 6375989319)) (node (lf 17114718439) (lf 999880487445594132) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403111059) (lf 1026915282369413164) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 126457528238156) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577716423) (lf 134703731048522) (lf 16577716423) (lf 16577716423)) (node (lf 2105589) (lf 999900283352629284) (lf 2105589) (lf 2105589))) (node (node (lf 10404368998033136959498) (lf 1144024264971190283) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 141300197695665) (lf 8265060184905422045248) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321741) (lf 747672310303211528) (lf 6510321741) (lf 6510321741)) (node (lf 3277077) (lf 111063023091786) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 14227767336) (lf 56628003282983) (lf 56628003282983)) (node (lf 110514274869385) (lf 1103472077786349576) (lf 110514274869385) (lf 110514274869385)) (node (lf 15504007367) (lf 828759097855049740) (lf 15504007367) (lf 15504007367))) (node (node (lf 13758734477) (lf 9060024331) (lf 13758734477) (lf 13758734477)) (node (lf 12819243183) (lf 8265060173910305767468) (lf 12819243183) (lf 12819243183)) (node (lf 12396576851988690042896) (lf 1103512761596231716) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13651122103079349665842) (lf 792716003158392854) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14295441557) (lf 14630838362) (lf 14295441557) (lf 14295441557)) (node (lf 136352328261814) (lf 136354475212896) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426865689) (lf 7305541231908302716936) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204310257855) (lf 909828290939273254) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1810581) (lf 1144030862645379156) (lf 1810581) (lf 1810581)) (node (lf 13624729795) (lf 9371954901322555981888) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451407) (lf 891813890416492552) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195173) (lf 7969903274725300846660) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 1117002666804314152) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980291) (lf 1103473177566429196) (lf 13758980291) (lf 13758980291)) (node (lf 16711999689) (lf 6051207677487115059220) (lf 16711999689) (lf 16711999689))) (node (node (lf 1433739) (lf 954846692946640920) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681310224) (lf 9372062976718496792620) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48933972369429) (lf 134702523875376) (lf 48933972369429) (lf 48933972369429)) (node (lf 2040053) (lf 6272631660065350516762) (lf 2040053) (lf 2040053))) (node (node (lf 12282159251) (lf 864791193073483830) (lf 12282159251) (lf 12282159251)) (node (lf 8523358271) (lf 7527172402059630149686) (lf 8523358271) (lf 8523358271)) (node (lf 123709622493385) (lf 6051207670890045292552) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162371) (lf 7969786166841337839658) (lf 3162371) (lf 3162371))) (node (node (lf 10671579287) (lf 1144040758250029158) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 8412724213885960978504) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587295) (lf 7453376393276635529224) (lf 17114587295) (lf 17114587295)) (lf 3522861))) (node (node (node (lf 22541666164741) (lf 3285391) (lf 22541666164741) (lf 22541666164741)) (node (lf 26941055082509) (lf 100067101294636) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 1103489670777962516) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693613) (lf 855785094202769428) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731940489) (lf 116557292929064) (lf 9731940489) (lf 9731940489)) (node (lf 34638307680295) (lf 125357211287616) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406036) (lf 1103489673596534846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023655) (lf 747687703466000420) (lf 2023655) (lf 2023655))) (node (node (lf 101715094462601) (lf 981890277923356683) (lf 101715094462601) (lf 101715094462601)) (node (lf 1144019320927797406) (lf 8486511180285328752694) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 121510733439179) (lf 8191047997842755108872) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326217) (lf 882809992917844030) (lf 3326217) (lf 3326217))) (node (node (lf 12953264273) (lf 126454038577176) (lf 12953264273) (lf 12953264273)) (node (lf 8412670172896167502018) (lf 8412724216084984234060) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1859683) (lf 828743704692031500) (lf 1859683) (lf 1859683)) (lf 3408193))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 7822320290746845429784) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 9371981929517390020684) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369789635) (lf 666609716033650700) (lf 15369789635) (lf 15369789635))) (node (node (lf 79790579942186610048679940) (lf 3391859) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318390292645) (lf 119858310889516) (lf 97318390292645) (lf 97318390292645)) (node (lf 120960038027404) (lf 1103472078725873686) (lf 120960038027404) (lf 120960038027404)) (node (lf 1648378493358686254) (lf 7305766418486741418004) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1450129) (lf 126453166161960) (lf 1450129) (lf 1450129)) (node (lf 65424633159703) (lf 116561655005256) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564352199) (lf 1103512763341062206) (lf 14564352199) (lf 14564352199)) (node (lf 206716307161204) (lf 828759099465662500) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14563877013) (lf 1116998270033264704) (lf 14563877013) (lf 14563877013)) (node (lf 21475369008) (lf 9371981917422762115126) (lf 21475369008) (lf 21475369008)) (node (lf 120410684874907) (lf 7010501413119470108680) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 999903583229689918) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597573) (lf 3457357) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 11543085096) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 9150621008329054142554) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099004218327990436) (lf 7453178237092054122508) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1663115) (lf 3473789) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 8486367059599694495788) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 1103475378200330276) (lf 16040714443) (lf 16040714443)) (node (lf 1958065) (lf 6493992586751244533782) (lf 1958065) (lf 1958065))) (node (node (lf 7748434236364146507923) (lf 12214255627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 125358553464916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999917878626533526) (lf 134706147213392) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1810621) (lf 7969885242734605287460) (lf 1810621) (lf 1810621))) (node (node (lf 981871590588432522) (lf 1117004866834595916) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4765294659) (lf 8043735284817523802176) (lf 4765294659) (lf 4765294659)) (node (lf 1810651) (lf 7969759126551875895304) (lf 1810651) (lf 1810651)) (node (lf 3277079) (lf 1071975470918910040) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 16643981352) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502109321) (lf 1103489669972656136) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 891813890684928012) (lf 16577781927) (lf 16577781927))) (node (node (lf 647185) (lf 139647037456395) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 8412670155297269645356) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 1103489671985922086) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 101165136740374) (lf 2023651) (lf 2023651))) (node (node (lf 30238247673875) (lf 15033171979) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228276251) (lf 136354877866086) (lf 4228276251) (lf 4228276251)) (node (lf 12691792317210304249880) (lf 6124985639985762959368) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1153061708313116862) (lf 7231979452087373643814) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1302559) (lf 1035947770123173978) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 7822338331533634011208) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202833862875) (lf 1071957875511640072) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309863) (lf 1071975465952673872) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3424613) (lf 1105927) (lf 1105927)) (node (lf 1333091880732491784) (lf 1035944469373550632) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1679437) (lf 134699570298892) (lf 1679437) (lf 1679437)) (node (lf 136354878750920) (lf 675621313334919188) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1433759) (lf 1026904286984699928) (lf 1433759) (lf 1433759)) (node (lf 11879686289) (lf 119858981978166) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632900) (lf 134701986218032) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147495) (lf 891813891624452122) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346069) (lf 1008906381149601846) (lf 48929945346069) (lf 48929945346069)) (node (lf 96114251527134608588390430) (lf 9150485880549023481910) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 136904298930329) (lf 7305586267904576503816) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260675) (lf 7969885246033140170794) (lf 3260675) (lf 3260675))) (node (node (lf 14966841503) (lf 7527046284777389129752) (lf 14966841503) (lf 14966841503)) (node (lf 125907571876035) (lf 9372062992111659581512) (lf 125907571876035) (lf 125907571876035)) (node (lf 12986944728738600517712) (lf 972852292208951304) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359031)))) (node (node (node (node (lf 548871) (lf 3211591) (lf 548871) (lf 548871)) (node (lf 12013838499) (lf 9371846792941266337816) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 9371927890719907987540) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859779) (lf 6051207673089068548108) (lf 1859779) (lf 1859779))) (node (node (lf 684626317392527492) (lf 3408249) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119232770189) (lf 136350985551916) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 1103489670912180246) (lf 5436465227) (lf 5436465227)) (node (lf 2089199) (lf 7453376399873705295892) (lf 2089199) (lf 2089199))) (node (node (lf 1812127763) (lf 11543085067) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 126457259802696) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967054487) (lf 1103500669115629636) (lf 14967054487) (lf 14967054487)) (node (lf 16712130745) (lf 792723699739787300) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416393353) (lf 954873077803057163) (lf 12416393353) (lf 12416393353)) (node (lf 12953575609) (lf 8043681241621995257920) (lf 12953575609) (lf 12953575609)) (node (lf 990912328639266970) (lf 738665111048454152) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244303) (lf 999906881764573252) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204363) (lf 3260753) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 1026915279751708712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 9371981940512506298464) (lf 48933703852101) (lf 48933703852101)) (node (lf 65428391780423) (lf 7969732107153134878732) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 7822320301741961707564) (lf 4228243499) (lf 4228243499)) (node (lf 44535523156041) (lf 1103486373316771876) (lf 44535523156041) (lf 44535523156041)) (node (lf 958515) (lf 828753600967917590) (lf 958515) (lf 958515))) (node (node (lf 1243006692703223812) (lf 12886040640) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076653869361651826838) (lf 123159932829786) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568218308758) (lf 5682227753418909384712) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1720444884563640414) (lf 828759099599880230) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1810587) (lf 981901276328181844) (lf 1810587) (lf 1810587)) (node (lf 5033746499) (lf 9371900858127027437632) (lf 5033746499) (lf 5033746499)) (node (lf 14832804045) (lf 7305703361494888349704) (lf 14832804045) (lf 14832804045)) (node (lf 3490073) (lf 7969876249829001691198) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3211615) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 954868679756480552) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 1103500665089097736) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 1071957875780075532) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370723245044590002182) (lf 10201653272) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941189365801) (lf 8412724198492798189612) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 1103500667102363686) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 7305793441184017317910) (lf 1859763) (lf 1859763))) (node (node (lf 10256632912558071889926) (lf 15436144742) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 172627486654490) (lf 7527136373262611120182) (lf 172627486654490) (lf 172627486654490)) (node (lf 14564368537) (lf 7231790284410349322248) (lf 14564368537) (lf 14564368537)) (node (lf 17249067201) (lf 7305793449980110340134) (lf 17249067201) (lf 17249067201))) (node (node (lf 4228112407) (lf 1026943869671735392) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021443) (lf 8043735289215570313288) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202833862815) (lf 7969849198544423469064) (lf 140202833862815) (lf 140202833862815)) (lf 3522857))) (node (node (node (lf 581639) (lf 3359079) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 1117012562409111592) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 1103466581033435156) (lf 42336231399437) (lf 42336231399437)) (node (lf 15235375275) (lf 828753600833699860) (lf 15235375275) (lf 15235375275))) (node (node (lf 1187857) (lf 1105960) (lf 1187857) (lf 1187857)) (node (lf 450611) (lf 136351656640566) (lf 450611) (lf 450611)) (node (lf 119311307530437) (lf 134703329247300) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798647) (lf 891797393983979546) (lf 7986798647) (lf 7986798647))) (node (node (lf 1261056275853246472) (lf 1035927978913873974) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 140200551833775) (lf 9150503894947532996662) (lf 140200551833775) (lf 140200551833775)) (node (lf 52232909905947) (lf 6051225685288554807304) (lf 52232909905947) (lf 52232909905947)) (node (lf 3547567) (lf 101166881570864) (lf 3547567) (lf 3547567))) (node (node (lf 15101075615) (lf 105563317338136) (lf 15101075615) (lf 15101075615)) (node (lf 125907840344261) (lf 8486457149184428113996) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401323098192) (lf 8781650052977196253192) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3359035)))) (node (node (node (node (lf 286739) (lf 3342663) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 8412670144302153367576) (lf 15235080355) (lf 15235080355)) (node (lf 13893181639) (lf 9371972926716181774420) (lf 13893181639) (lf 13893181639)) (node (lf 13134604257418382426180) (lf 675616915288408076) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 900803498022609030) (lf 3506553) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 103915728511117) (lf 7527091331768779194412) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302214727) (lf 1103500666028621846) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 8781541973183208931348) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 918828891312324652) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 119860458373196) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967005383) (lf 1103500669249847366) (lf 14967005383) (lf 14967005383)) (node (lf 9445854497302812229816) (lf 891813892295540772) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7969822186296669536392) (lf 1035937874518523976) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559225) (lf 9371846814931498893376) (lf 12953559225) (lf 12953559225)) (node (lf 6241869909) (lf 7010510420318724866056) (lf 6241869909) (lf 6241869909)) (node (lf 3178773) (lf 972886383511928902) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 12885426216) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039078920) (lf 666607519493423112) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13208400242012121219110) (lf 828755799320117260) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 11610988677) (lf 3506559) (lf 11610988677) (lf 11610988677)) (node (lf 7449600047) (lf 9371846803936382615596) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395921) (lf 134701180911652) (lf 53331750395921) (lf 53331750395921)) (node (lf 811091) (lf 6494019608349008805910) (lf 811091) (lf 811091))) (node (node (lf 10268876947) (lf 13690830859) (lf 10268876947) (lf 10268876947)) (node (lf 136901614297241) (lf 139652607492186) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287332377) (lf 6493884492663606050824) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304358756543) (lf 855785095410728998) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14832328845) (lf 1035944471588290644) (lf 14832328845) (lf 14832328845)) (node (lf 13624713411) (lf 9371927879724791709760) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701915) (lf 8781442887394336833544) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 891820483728162884) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 918844280247222312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256455500754599946) (lf 1103463281961631756) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15504023753) (lf 7969885229540465754124) (lf 15504023753) (lf 15504023753))) (node (node (lf 1433745) (lf 900803497418096664) (lf 1433745) (lf 1433745)) (node (lf 91880723694654925561987088) (lf 9371972904725949218860) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569923) (lf 1103492970789290026) (lf 14698569923) (lf 14698569923)) (node (lf 991349) (lf 891795194960723990) (lf 991349) (lf 991349))) (node (node (lf 10268893331) (lf 16644137080) (lf 10268893331) (lf 10268893331)) (node (lf 1548461) (lf 8486367065097252634678) (lf 1548461) (lf 1548461)) (node (lf 16711885001) (lf 7969660047360073564168) (lf 16711885001) (lf 16711885001)) (node (lf 2105569) (lf 8191246172719034187814) (lf 2105569) (lf 2105569))) (node (node (lf 1302679) (lf 1035953267681312868) (lf 1302679) (lf 1302679)) (node (lf 46734143692805) (lf 9371900862525073948744) (lf 46734143692805) (lf 46734143692805)) (node (lf 140202699612367) (lf 7969876220142187741192) (lf 140202699612367) (lf 140202699612367)) (lf 3309867))) (node (node (node (lf 1630343) (lf 3162479) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 1144037459110920232) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162573) (lf 1103478675661520916) (lf 59928820162573) (lf 59928820162573)) (node (lf 15168258218) (lf 7305703368091958116372) (lf 15168258218) (lf 15168258218))) (node (node (lf 3288473609) (lf 100059182333963) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 116561118134336) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 134704671424600) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783975) (lf 828753601907441700) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893321) (lf 918839886428602432) (lf 10268893321) (lf 10268893321)) (node (lf 1144019871287656606) (lf 8412697182392592056374) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 12765570287955624935450) (lf 7231817306008113594376) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227913) (lf 7969885249331675054128) (lf 3227913) (lf 3227913))) (node (node (lf 1581201) (lf 119856968712216) (lf 1581201) (lf 1581201)) (node (lf 125908377247941) (lf 8412697194487219961932) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305049) (lf 6124985642184786214924) (lf 15101305049) (lf 15101305049)) (lf 3309887)))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 9150593950447406153752) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 8486511200076538052698) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13134604257418382180388) (lf 828747003226963980) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 614411) (lf 3375485) (lf 614411) (lf 614411)) (node (lf 846771849111306380) (lf 7527136367765052981292) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731143) (lf 134702523695130) (lf 7449731143) (lf 7449731143)) (node (lf 16040911055) (lf 1071938082557263892) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 1116987274648551468) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 136353133035596) (lf 105015642841239) (lf 105015642841239)) (node (lf 14966907031) (lf 1103500669518282826) (lf 14966907031) (lf 14966907031)) (node (lf 2105565) (lf 1071957877390688292) (lf 2105565) (lf 2105565))) (node (node (lf 10671579283) (lf 981896874993221643) (lf 10671579283) (lf 10671579283)) (node (lf 17248559289) (lf 8412634137495366893632) (lf 17248559289) (lf 17248559289)) (node (lf 6241820749) (lf 7969741112153366380552) (lf 6241820749) (lf 6241820749)) (node (lf 3326229) (lf 118759604551760) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 14630469672) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270279) (lf 1103473177297993736) (lf 14564270279) (lf 14564270279)) (node (lf 15504007335) (lf 792710505600253964) (lf 15504007335) (lf 15504007335))) (node (node (lf 7527046280383705464964) (lf 94567060045835) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 9150503889449974857772) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502292496) (lf 1103478676869480486) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023669) (lf 7969786155846221561878) (lf 2023669) (lf 2023669))) (node (node (lf 117108257235077) (lf 14630469643) (lf 117108257235077) (lf 117108257235077)) (node (lf 1116998273120780440) (lf 139653010145376) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66526963769417) (lf 630578719991365640) (lf 66526963769417) (lf 66526963769417)) (node (lf 140203773386943) (lf 101166210482214) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1548429) (lf 1144030862041055243) (lf 1548429) (lf 1548429)) (node (lf 14161600707) (lf 9371972915721065496640) (lf 14161600707) (lf 14161600707)) (node (lf 12913153249393756454942) (lf 909828288926007304) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162407) (lf 972885277557784644) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 954875276826345512) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698520779) (lf 792710508083281932) (lf 14698520779) (lf 14698520779)) (node (lf 2040037) (lf 6124994653782087483412) (lf 2040037) (lf 2040037))) (node (node (lf 1695883) (lf 954846693215076376) (lf 1695883) (lf 1695883)) (node (lf 11879702701) (lf 105565330604086) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 1103486374122078256) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007269) (lf 6493992588950267789338) (lf 2007269) (lf 2007269))) (node (node (lf 12282224791) (lf 900819990092513334) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956087) (lf 7822320307239519846454) (lf 69823350956087) (lf 69823350956087)) (node (lf 136904298930389) (lf 6124994647185017716744) (lf 136904298930389) (lf 136904298930389)) (node (lf 3187075) (lf 855785095679164458) (lf 3187075) (lf 3187075))) (node (node (lf 12819095707) (lf 1144050653854679160) (lf 12819095707) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 9150593976835685220424) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9371954918371161129118) (lf 891787498379329544) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3178801))) (node (node (node (lf 40133852209157) (lf 3309935) (lf 40133852209157) (lf 40133852209157)) (node (lf 59926672416805) (lf 105564659515436) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713566560397) (lf 81371712847892) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 882806691967041556) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187981) (lf 116553870016523) (lf 1187981) (lf 1187981)) (node (lf 34638307680279) (lf 126456722931776) (lf 34638307680279) (lf 34638307680279)) (node (lf 9002984002601856041108) (lf 1103490773108179006) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 7969741127546529169444) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307280507017) (lf 1008911878707740736) (lf 119307280507017) (lf 119307280507017)) (node (lf 1581121) (lf 9150593966940080570422) (lf 1581121) (lf 1581121)) (node (lf 121510733373595) (lf 6125057697579801018376) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 891817192172601406) (lf 3178765) (lf 3178765))) (node (node (lf 15101075601) (lf 136349643374616) (lf 15101075601) (lf 15101075601)) (node (lf 7822338331541218279556) (lf 9150593979034708475980) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913040483) (lf 7010429357724455305228) (lf 6913040483) (lf 6913040483)) (lf 3440961))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 8265042148516679974936) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 9372062994310682837068) (lf 1630279) (lf 1630279)) (node (lf 15369789603) (lf 7969660049559096819724) (lf 15369789603) (lf 15369789603))) (node (node (lf 79791760533807327459983364) (lf 3506547) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915728511147) (lf 123156845821996) (lf 103915728511147) (lf 103915728511147)) (node (lf 990904631520952460) (lf 1103473178237517846) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1648386740299874350) (lf 855765298430066708) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1204243) (lf 136348502523944) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 119860189937736) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564352151) (lf 1103490773510832196) (lf 14564352151) (lf 14564352151)) (node (lf 1693419988264583256) (lf 7010555471708161441828) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 101715094446217) (lf 1144019867529101376) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691421881) (lf 9372062982216054931510) (lf 106115691421881) (lf 106115691421881)) (node (lf 999920078253867210) (lf 7231862342004387381256) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326221) (lf 891820490707484740) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 864785690750451752) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852103) (lf 9372063002007264231514) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 8191048000041778364428) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 9150449846254446313516) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 792723702222815268) (lf 14966972615) (lf 14966972615)) (node (lf 17248936113) (lf 7305649325995941199894) (lf 17248936113) (lf 17248936113))) (node (node (lf 1220629) (lf 12214951990) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 126458065109076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568621060246) (lf 1103503968992739416) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 140753864720572) (lf 972867685371740196) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1269909) (lf 1117004867103031372) (lf 1269909) (lf 1269909)) (node (lf 5033730115) (lf 8265096213702441074752) (lf 5033730115) (lf 5033730115)) (node (lf 15101305045) (lf 828759097586614280) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 1071978769453793374) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 17046683688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490495625) (lf 1103490769484300296) (lf 13490495625) (lf 13490495625)) (node (lf 15503777959) (lf 909828289194442764) (lf 15503777959) (lf 15503777959))) (node (node (lf 253963) (lf 83571943735320) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 9150539918246993887276) (lf 16040452263) (lf 16040452263)) (node (lf 1745107) (lf 1103490771497566246) (lf 1745107) (lf 1745107)) (node (lf 2023635) (lf 972878684648833046) (lf 2023635) (lf 2023635))) (node (node (lf 30238650343447) (lf 15033524320) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228210715) (lf 139653412798566) (lf 4228210715) (lf 4228210715)) (node (lf 15101272277) (lf 6493920521460625080328) (lf 15101272277) (lf 15101272277)) (node (lf 17249067257) (lf 7305766428382346068006) (lf 17249067257) (lf 17249067257))) (node (node (lf 2080595991) (lf 1035947770391609434) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 8265060189303468556360) (lf 1613893) (lf 1613893)) (node (lf 15101321423) (lf 7231979435594699227144) (lf 15101321423) (lf 15101321423)) (lf 3326247))) (node (node (node (lf 73735) (lf 3457381) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 1117009263874179112) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 1103500665357533196) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040878283) (lf 7305604288900155785236) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695903) (lf 1035911486239457304) (lf 1695903) (lf 1695903)) (node (lf 12953460881) (lf 123157516910646) (lf 12953460881) (lf 12953460881)) (node (lf 102762974726248130400632852) (lf 1103500667773452336) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 101165405175834) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945346057) (lf 1008906381418037302) (lf 48929945346057) (lf 48929945346057)) (node (lf 140200686117047) (lf 9371846809433940754486) (lf 140200686117047) (lf 140200686117047)) (node (lf 9150593986187708924056) (lf 675614716265152520) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3318163) (lf 855785096081817648) (lf 3318163) (lf 3318163))) (node (node (lf 1302681) (lf 8412490000317058220056) (lf 1302681) (lf 1302681)) (node (lf 117111747289283) (lf 8043735291414593568844) (lf 117111747289283) (lf 117111747289283)) (node (lf 1585320401457348696) (lf 999873890375827464) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408183)))) (node (node (node (node (lf 155659) (lf 3227975) (lf 155659) (lf 155659)) (node (lf 15235063971) (lf 7822338305145354944536) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106405347334) (lf 8412724220483030745172) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1859747) (lf 6272568601973985820684) (lf 1859747) (lf 1859747))) (node (node (lf 7379382255801213173892) (lf 3424633) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915460059277) (lf 139649520484396) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465223) (lf 1103490770423824406) (lf 5436465223) (lf 5436465223)) (node (lf 1958095) (lf 891794095449096212) (lf 1958095) (lf 1958095))) (node (node (lf 3422740499) (lf 11543863340) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957911) (lf 136352864600136) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577667271) (lf 1103503967650562116) (lf 16577667271) (lf 16577667271)) (node (lf 17249018073) (lf 7969786163542802956324) (lf 17249018073) (lf 17249018073))) (node (node (lf 14563877001) (lf 981894678989979720) (lf 14563877001) (lf 14563877001)) (node (lf 12953575601) (lf 8265042170506912530496) (lf 12953575601) (lf 12953575601)) (node (lf 999919527894007962) (lf 7969732104954111623176) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260687) (lf 1071964475802632260) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335435) (lf 3293521) (lf 1335435) (lf 1335435)) (node (lf 125355399856260) (lf 1116987273641295912) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120437257) (lf 9372063005305799114848) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808136231) (lf 828753600296828940) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11611021453) (lf 3408255) (lf 11611021453) (lf 11611021453)) (node (lf 7449468971) (lf 8043681230626878980140) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 1103489671851704356) (lf 53331750412361) (lf 53331750412361)) (node (lf 974947) (lf 7305658333195195957270) (lf 974947) (lf 974947))) (node (node (lf 10182981044251920580612) (lf 13422878792) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 125358956118106) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 6051162634893771505672) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640382) (lf 7305703377987562766374) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10403094669) (lf 1008922873824018516) (lf 10403094669) (lf 10403094669)) (node (lf 5570617411) (lf 8265123235300205346880) (lf 5570617411) (lf 5570617411)) (node (lf 1810645) (lf 7453277314084833198088) (lf 1810645) (lf 1810645)) (node (lf 3522841) (lf 891817185193279550) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630814725) (lf 3277151) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 981890277923356712) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 1103503963624030216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870067985174806694) (lf 7969876222341210996748) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187979) (lf 10201686040) (lf 1187979) (lf 1187979)) (node (lf 35737416622121) (lf 8486511174787770613804) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794259) (lf 1103503965637296166) (lf 1794259) (lf 1794259)) (node (lf 1728691) (lf 882787995705966614) (lf 1728691) (lf 1728691))) (node (node (lf 10256632915856673923078) (lf 15435874315) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 172626681348122) (lf 7822284278442500816950) (lf 172626681348122) (lf 172626681348122)) (node (lf 15101272265) (lf 7305577260705321746440) (lf 15101272265) (lf 15101272265)) (node (lf 2105593) (lf 7453376409769309945894) (lf 2105593) (lf 2105593))) (node (node (lf 6375596055) (lf 1035951068658057312) (lf 6375596055) (lf 6375596055)) (node (lf 46734412161093) (lf 8265096218100487585864) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 8191210127429340741640) (lf 14967070927) (lf 14967070927)) (lf 3162411))) (node (node (node (lf 1122439) (lf 3424615) (lf 1122439) (lf 1122439)) (node (lf 11745452195) (lf 1026943867054456872) (lf 11745452195) (lf 11745452195)) (node (lf 59928551710733) (lf 1103472078591655956) (lf 59928551710733) (lf 59928551710733)) (node (lf 15973761226) (lf 7305658332095684329492) (lf 15973761226) (lf 15973761226))) (node (node (lf 1140957193) (lf 327691) (lf 1140957193) (lf 1140957193)) (node (lf 417827) (lf 139650191573046) (lf 417827) (lf 417827)) (node (lf 117112149942421) (lf 134703463465030) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114800375) (lf 7969885237237047148570) (lf 17114800375) (lf 17114800375))) (node (node (lf 10268893333) (lf 1116992772475125814) (lf 10268893333) (lf 10268893333)) (node (lf 140200551833759) (lf 9371864823832450269238) (lf 140200551833759) (lf 140200551833759)) (node (lf 52232909840411) (lf 6125012661583527231496) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 972878686393663536) (lf 3383707) (lf 3383707))) (node (node (lf 1253521) (lf 109961363914776) (lf 1253521) (lf 1253521)) (node (lf 112713432342661) (lf 9150539935839179931724) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025212121) (lf 5534689831825006821388) (lf 123710025212121) (lf 123710025212121)) (lf 3391803)))) (node (node (node (node (lf 548883) (lf 3408201) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 9150539907251877609496) (lf 12013887651) (lf 12013887651)) (node (lf 15503794375) (lf 9371981933915436531796) (lf 15503794375) (lf 15503794375)) (node (lf 13134604257418382426148) (lf 6051225687487578062860) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 106507) (lf 3539321) (lf 106507) (lf 106507)) (node (lf 103915460010125) (lf 9150404810258172526636) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 1103503964563554326) (lf 6375989323) (lf 6375989323)) (node (lf 17114718415) (lf 909808493958610964) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013707411) (lf 954857684640038923) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 123158993305676) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967005335) (lf 1103503967784779846) (lf 14967005335) (lf 14967005335)) (node (lf 893021) (lf 101166076264484) (lf 893021) (lf 893021))) (node (node (lf 1269787) (lf 1117002667811340360) (lf 1269787) (lf 1269787)) (node (lf 12953559217) (lf 7822338327135587500096) (lf 12953559217) (lf 12953559217)) (node (lf 6241869901) (lf 7231871349203642138632) (lf 6241869901) (lf 6241869901)) (node (lf 3195157) (lf 999907981276201030) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3424597) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 13422362664) (lf 56627600613411) (lf 56627600613411)) (node (lf 119310502125765) (lf 1103463281693196296) (lf 119310502125765) (lf 119310502125765)) (node (lf 13208400238163494748198) (lf 7453250294686092181516) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 13758472325) (lf 3539327) (lf 13758472325) (lf 13758472325)) (node (lf 11879702699) (lf 7822338316140471222316) (lf 11879702699) (lf 11879702699)) (node (lf 53331750363153) (lf 1103500666968145956) (lf 53331750363153) (lf 53331750363153)) (node (lf 811059) (lf 7305676347593705472022) (lf 811059) (lf 811059))) (node (node (lf 117108257235091) (lf 14228185172) (lf 117108257235091) (lf 117108257235091)) (node (lf 136902151184537) (lf 125359358771296) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526426865737) (lf 828739306377019400) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204310388959) (lf 882806693175001126) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1220749) (lf 1117009264881107028) (lf 1220749) (lf 1220749)) (node (lf 14161584323) (lf 8486511185782886891584) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701903) (lf 855785093397463048) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277083) (lf 7969885260326791331908) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 954873077803057192) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 1103464381473275916) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040039) (lf 8781559983183671934988) (lf 2040039) (lf 2040039))) (node (node (lf 1695889) (lf 900803497686532120) (lf 1695889) (lf 1695889)) (node (lf 11215841098488869093392) (lf 9150620983040286703660) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569875) (lf 1103500667370799146) (lf 14698569875) (lf 14698569875)) (node (lf 958565) (lf 7969885235038023893014) (lf 958565) (lf 958565))) (node (node (lf 10671562903) (lf 17046757502) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 9150449851752004452406) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 8191020976244990836744) (lf 14564270233) (lf 14564270233)) (node (lf 2105537) (lf 972868784883367974) (lf 2105537) (lf 2105537))) (node (node (lf 1564831) (lf 1144039658134208523) (lf 1564831) (lf 1564831)) (node (lf 55531042086981) (lf 9150566955237920948296) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699612319) (lf 8191237149027105013768) (lf 140202699612319) (lf 140202699612319)) (lf 3326251))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 1117019159478976552) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 134702523645972) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130857051963562) (lf 792714903646765076) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5435957257) (lf 109960223064104) (lf 5435957257) (lf 5435957257)) (node (lf 100067571941522) (lf 119859653066816) (lf 100067571941522) (lf 100067571941522)) (node (lf 121510330671253) (lf 134705074077790) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089207) (lf 7010510435711887654948) (lf 2089207) (lf 2089207))) (node (node (lf 12416393367) (lf 954868683179196480) (lf 12416393367) (lf 12416393367)) (node (lf 1144019871287591070) (lf 9150566945342316298294) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 12765561280206010400794) (lf 7305604282303086018568) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260681) (lf 8191246178216592326704) (lf 3260681) (lf 3260681))) (node (node (lf 1843345) (lf 123155503644696) (lf 1843345) (lf 1843345)) (node (lf 117111747289221) (lf 9150566957436944203852) (lf 117111747289221) (lf 117111747289221)) (node (lf 17248821465) (lf 6272559594774731063308) (lf 17248821465) (lf 17248821465)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 1138821) (lf 1138821)) (node (lf 55528357437477) (lf 9150620972045170425880) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 9150593986731289870426) (lf 1646665) (lf 1646665)) (node (lf 15369789637) (lf 7010456379322219577356) (lf 15369789637) (lf 15369789637))) (node (node (lf 1155211) (lf 3391869) (lf 1155211) (lf 1155211)) (node (lf 846773498580074636) (lf 7822284272944942678060) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449862223) (lf 1103492969715548186) (lf 7449862223) (lf 7449862223)) (node (lf 16040911023) (lf 7305604289999667413014) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 1116987274916986924) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 139651667968076) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577716375) (lf 1103512764146368586) (lf 16577716375) (lf 16577716375)) (node (lf 2105533) (lf 7305793448880598712356) (lf 2105533) (lf 2105533))) (node (node (lf 14698143899) (lf 1008918475777507404) (lf 14698143899) (lf 14698143899)) (node (lf 17248559281) (lf 8486421113790339317824) (lf 17248559281) (lf 17248559281)) (node (lf 15101305051) (lf 8191102041038283653128) (lf 15101305051) (lf 15101305051)) (node (lf 3162391) (lf 122058139484240) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 1409359877) (lf 1409359877)) (node (lf 56628540137507) (lf 15033172008) (lf 56628540137507) (lf 56628540137507)) (node (lf 119310502125705) (lf 1103478674856214536) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 7969786150348663422988) (lf 16040911047) (lf 16040911047))) (node (node (lf 139275) (lf 100064618266635) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 9371864818334892130348) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502259728) (lf 101166210785318) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007267) (lf 855785094336987158) (lf 2007267) (lf 2007267))) (node (node (lf 14295408773) (lf 14630871130) (lf 14295408773) (lf 14295408773)) (node (lf 136351858475160) (lf 126459138850916) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332287234073) (lf 7969624018563054534664) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153061708850118878) (lf 972878685722574886) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1810573) (lf 1008926169741606923) (lf 1810573) (lf 1810573)) (node (lf 15235342531) (lf 9150620994035402981440) (lf 15235342531) (lf 15235342531)) (node (lf 12913288357932668928030) (lf 101164197216264) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211559) (lf 999906875724660804) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 1333091880732508196) (lf 1026932871938015272) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14698537163) (lf 134702523580428) (lf 14698537163) (lf 14698537163)) (node (lf 1876169) (lf 6493929535256949604372) (lf 1876169) (lf 1876169))) (node (node (lf 1302663) (lf 981868290710913048) (lf 1302663) (lf 1302663)) (node (lf 12953460911) (lf 109963377180726) (lf 12953460911) (lf 12953460911)) (node (lf 51133264076821) (lf 1103489672657010736) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007253) (lf 828753601236353050) (lf 2007253) (lf 2007253))) (node (node (lf 6715326495144419672198) (lf 954863185621057590) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228309039) (lf 8043681236124437119030) (lf 4228309039) (lf 4228309039)) (node (lf 119311307448473) (lf 6493929528659879837704) (lf 119311307448473) (lf 119311307448473)) (node (lf 3195139) (lf 891813892698193962) (lf 3195139) (lf 3195139))) (node (node (lf 14966579355) (lf 10200875032) (lf 14966579355) (lf 14966579355)) (node (lf 97926681115943860034904068) (lf 9371954905720602493000) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1843297) (lf 7969885227341442498568) (lf 1843297) (lf 1843297)) (lf 3211569))) (node (node (node (lf 22541666230281) (lf 3342703) (lf 22541666230281) (lf 22541666230281)) (node (lf 11068532859376786292772) (lf 109962706092076) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121509793800333) (lf 134700107169812) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 891813891221798932) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 123154362794024) (lf 11879456909) (lf 11879456909)) (node (lf 30239992635415) (lf 136352327729216) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 1103492972131467326) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023607) (lf 828755800930730020) (lf 2023607) (lf 2023607))) (node (node (lf 119309428007063) (lf 1008911876090232843) (lf 119309428007063) (lf 119309428007063)) (node (lf 175926223028272) (lf 9371954895824997842998) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610245066955) (lf 6272631650169745866760) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 909831590682116158) (lf 3195149) (lf 3195149))) (node (node (lf 1008911880251703440) (lf 139648178307096) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 8412634141899923931268) (lf 9371954907919625748556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913024035) (lf 7231790286609372577804) (lf 6913024035) (lf 6913024035)) (lf 3522881))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 8412616101106624823320) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 8265123246295321624660) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892579) (lf 8191020978444014092300) (lf 1892579) (lf 1892579))) (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 125355869110316) (lf 97318390292621) (lf 97318390292621)) (node (lf 120960037978252) (lf 1103478675795738646) (lf 120960037978252) (lf 120960037978252)) (node (lf 13503584176538181550126) (lf 7305793440084505690132) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1543675923) (lf 136348770959400) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 123158724870216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967054535) (lf 1103492972534120516) (lf 14967054535) (lf 14967054535)) (node (lf 206716307144792) (lf 7305703376888051138596) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 119307280490633) (lf 918844284475113544) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575613) (lf 7527172407557188288576) (lf 12953575613) (lf 12953575613)) (node (lf 999920078253867162) (lf 7305649318299359805448) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162383) (lf 107764488208452) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (node (lf 94569074278532) (lf 900814488306286632) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453641) (lf 9371972933313251541088) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808365639) (lf 8781343810401557757964) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 9887652990688889487364) (lf 3539325) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449485359) (lf 9371810775139363586092) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 1103478676735262756) (lf 16040714439) (lf 16040714439)) (node (lf 2105521) (lf 738672807629848598) (lf 2105521) (lf 2105521))) (node (node (lf 46730922074131) (lf 12886007872) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651925142) (lf 136353669906516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108004269683425430) (lf 1103512765488545886) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2089087) (lf 828755801064947750) (lf 2089087) (lf 2089087))) (node (node (lf 1269901) (lf 981901276059746388) (lf 1269901) (lf 1269901)) (node (lf 5570601027) (lf 8486457142587358347328) (lf 5570601027) (lf 5570601027)) (node (lf 15101305037) (lf 7010555456314998652936) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 7305793463174249873470) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 864791188308672552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270217) (lf 1103492968507588616) (lf 14564270217) (lf 14564270217)) (node (lf 127008828350631) (lf 101164465651724) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385055) (lf 774702707851493400) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 9371900847131911159852) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 1103492970520854566) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 7305766419586253045782) (lf 2023603) (lf 2023603))) (node (node (lf 84022336846697872777953286) (lf 15301640203) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 172627486720042) (lf 139654620758136) (lf 172627486720042) (lf 172627486720042)) (node (lf 14564368585) (lf 828743704423596040) (lf 14564368585) (lf 14564368585)) (node (lf 2105599) (lf 855775194034716710) (lf 2105599) (lf 2105599))) (node (node (lf 4228112411) (lf 1144034161180262490) (lf 4228112411) (lf 4228112411)) (node (lf 46734143692867) (lf 9150503904843137646664) (lf 46734143692867) (lf 46734143692867)) (node (lf 17114603743) (lf 7305766411889671651336) (lf 17114603743) (lf 17114603743)) (lf 3408169))) (node (node (node (lf 188423) (lf 3506533) (lf 188423) (lf 188423)) (node (lf 10994466657705893576714) (lf 1144030862041055272) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 59928820162635) (lf 1103512759985618956) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040878251) (lf 7305649324896429572116) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695919) (lf 1116976279532273688) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 125356540198966) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726246480931749908) (lf 1103503966308384816) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800679) (lf 972878684917268506) (lf 8523800679) (lf 8523800679))) (node (node (lf 48929945329673) (lf 1026920779659116598) (lf 48929945329673) (lf 48929945329673)) (node (lf 140200686117039) (lf 7822338321638029361206) (lf 140200686117039) (lf 140200686117039)) (node (lf 1794139) (lf 7969669054559328321544) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 882806693846089776) (lf 3350935) (lf 3350935))) (node (node (lf 1581215) (lf 9371720692151699734552) (lf 1581215) (lf 1581215)) (node (lf 125908377182403) (lf 8265096220299510841420) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401457348688) (lf 8191327221019652587528) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3473719)))) (node (node (node (node (lf 286731) (lf 3260743) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 8412634115505134338072) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106338197510) (lf 9150593983432754987092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876069) (lf 6493929530858903093260) (lf 1876069) (lf 1876069))) (node (node (lf 900799099506311300) (lf 3449251) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511141) (lf 7084369473998944649260) (lf 103915728511141) (lf 103915728511141)) (node (lf 6376005711) (lf 1103492969447112726) (lf 6376005711) (lf 6376005711)) (node (lf 1958063) (lf 7969885233938512265236) (lf 1958063) (lf 1958063))) (node (node (lf 5570224147) (lf 900814492534374444) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091751) (lf 139651399532616) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564253847) (lf 1103512763743715396) (lf 14564253847) (lf 14564253847)) (node (lf 17249018041) (lf 855785095276511268) (lf 17249018041) (lf 17249018041))) (node (node (lf 14564139161) (lf 1008916276754251848) (lf 14564139161) (lf 14564139161)) (node (lf 17248559295) (lf 8412616123096857378880) (lf 17248559295) (lf 17248559295)) (node (lf 1810525) (lf 6494001586253917896712) (lf 1810525) (lf 1810525)) (node (lf 3293455) (lf 909835988728627270) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597579) (lf 3342673) (lf 1597579) (lf 1597579)) (node (lf 1026915284114751620) (lf 1144008871808172072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 9371981942711529554020) (lf 48933166948361) (lf 48933166948361)) (node (lf 65427854647335) (lf 7305658327697637818380) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 13758505101) (lf 3441023) (lf 13758505101) (lf 13758505101)) (node (lf 4228243495) (lf 8265042159511796252716) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 1103490771363348516) (lf 53331750395977) (lf 53331750395977)) (node (lf 974931) (lf 747680006884605974) (lf 974931) (lf 974931))) (node (node (lf 1243039678253408274) (lf 13422362635) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 106115288719513) (lf 126458467762266) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332425) (lf 6124949611188743929864) (lf 53332287332425) (lf 53332287332425)) (node (lf 1720444884563509310) (lf 792724799251415078) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12684845205) (lf 1008922874092453972) (lf 12684845205) (lf 12684845205)) (node (lf 6644359235) (lf 8412697187890150195264) (lf 6644359235) (lf 6644359235)) (node (lf 1810637) (lf 792708306576998408) (lf 1810637) (lf 1810637)) (node (lf 3162395) (lf 7969885257028256448574) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 1008911876090232872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175202411205714526218) (lf 1103512759717183496) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1892581) (lf 7453376395475658784780) (lf 1892581) (lf 1892581))) (node (node (lf 1187975) (lf 819738704125280280) (lf 1187975) (lf 1187975)) (node (lf 35737416605737) (lf 9371954890327439704108) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728707) (lf 1103512761730449446) (lf 1728707) (lf 1728707)) (node (lf 1108019663920054450) (lf 7969876227838769135638) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10256632915856606773254) (lf 16644104312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559213) (lf 8265006136212335362102) (lf 12953559213) (lf 12953559213)) (node (lf 16711950553) (lf 7453151213295266594824) (lf 16711950553) (lf 16711950553)) (node (lf 17249018081) (lf 891803991053746214) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375858207) (lf 1117015861950873696) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 8412670170690432434248) (lf 55530505183301) (lf 55530505183301)) (node (lf 17114587355) (lf 7305793433487435923464) (lf 17114587355) (lf 17114587355)) (lf 3195179))) (node (node (node (lf 1237127) (lf 3457383) (lf 1237127) (lf 1237127)) (node (lf 783720904639398026) (lf 1035951066443415592) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388872717) (lf 1103473178103300116) (lf 44535388872717) (lf 44535388872717)) (node (lf 15973761194) (lf 747678907372978196) (lf 15973761194) (lf 15973761194))) (node (node (lf 3288473613) (lf 1138728) (lf 3288473613) (lf 3288473613)) (node (lf 417811) (lf 109964048269376) (lf 417811) (lf 417811)) (node (lf 121510599237829) (lf 134703731900490) (lf 121510599237829) (lf 121510599237829)) (node (lf 2040055) (lf 972862187813601306) (lf 2040055) (lf 2040055))) (node (node (lf 84122774184073) (lf 1144014369970962486) (lf 84122774184073) (lf 84122774184073)) (node (lf 864796144030826654) (lf 9150539923744552026166) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12765570287955625001034) (lf 6493947543058389352456) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178761) (lf 7305766433879904206896) (lf 3178761) (lf 3178761))) (node (node (lf 1581209) (lf 112160387203096) (lf 1581209) (lf 1581209)) (node (lf 125908377215173) (lf 9371900864724097204300) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321433) (lf 5682263784414951669772) (lf 15101321433) (lf 15101321433)) (lf 3506491)))) (node (node (node (node (lf 548899) (lf 3457353) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 9371900836136794882072) (lf 15235113123) (lf 15235113123)) (node (lf 15503777987) (lf 9372062998708729348180) (lf 15503777987) (lf 15503777987)) (node (lf 13134604253569890156580) (lf 6125012663782550487052) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 221195) (lf 3187075) (lf 221195) (lf 221195)) (node (lf 846773498580123812) (lf 9371765739143089799212) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449731147) (lf 1103512760656707606) (lf 7449731147) (lf 7449731147)) (node (lf 17114718383) (lf 972858889278717972) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161191059) (lf 1008900880973791243) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 125358016593996) (lf 135802102669463) (lf 135802102669463)) (node (lf 14161600663) (lf 1103512763877933126) (lf 14161600663) (lf 14161600663)) (node (lf 208914994790492) (lf 972878685588357156) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 6107160603) (lf 1144024265575612488) (lf 6107160603) (lf 6107160603)) (node (lf 12953526449) (lf 8043699256020504772672) (lf 12953526449) (lf 12953526449)) (node (lf 6510321749) (lf 7305658325498614562824) (lf 6510321749) (lf 6510321749)) (node (lf 3227925) (lf 1071965575314260038) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 13690830888) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512069) (lf 1103464381204840456) (lf 13490512069) (lf 13490512069)) (node (lf 16040911075) (lf 7969759128750899150860) (lf 16040911075) (lf 16040911075))) (node (node (lf 112711552835717) (lf 83571943604235) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 8043699245025388494892) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 1103503965503078436) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 679987) (lf 7305703369191469744150) (lf 679987) (lf 679987))) (node (node (lf 14295408787) (lf 14227767307) (lf 14295408787) (lf 14295408787)) (node (lf 105565532897432) (lf 126458870415456) (lf 105565532897432) (lf 105565532897432)) (node (lf 48933972287513) (lf 7231754255613330292744) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204310388927) (lf 891813892429758502) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1548437) (lf 1117009265149542484) (lf 1548437) (lf 1548437)) (node (lf 15235326147) (lf 9150593972437638709312) (lf 15235326147) (lf 15235326147)) (node (lf 69825498701855) (lf 882806691161735176) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293467) (lf 8191246189211708604484) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 1026930672914726952) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893214411) (lf 1103472078054785036) (lf 13893214411) (lf 13893214411)) (node (lf 1892553) (lf 972854491232206860) (lf 1892553) (lf 1892553))) (node (node (lf 1302667) (lf 918817895927611416) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681342992) (lf 9371981911925203976236) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 1103512761998884906) (lf 1744981) (lf 1744981)) (node (lf 958549) (lf 972859988790345750) (lf 958549) (lf 958549))) (node (node (lf 12282175639) (lf 17046683659) (lf 12282175639) (lf 12282175639)) (node (lf 4362592311) (lf 9371810780636921724982) (lf 4362592311) (lf 4362592311)) (node (lf 16711884953) (lf 8781316786604770230280) (lf 16711884953) (lf 16711884953)) (node (lf 17248821441) (lf 828759099868315690) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826975) (lf 1117019160485757030) (lf 1826975) (lf 1826975)) (node (lf 55531042021381) (lf 9371927884122838220872) (lf 55531042021381) (lf 55531042021381)) (node (lf 17114587343) (lf 8781532959386884407304) (lf 17114587343) (lf 17114587343)) (lf 3391789))) (node (node (node (lf 22541129293829) (lf 3260783) (lf 22541129293829) (lf 22541129293829)) (node (lf 24741897609229) (lf 1144050653250650152) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939107644646129676) (lf 1103486372243030036) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 7969786154746709934100) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436219409) (lf 112159246352424) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 123158187999296) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 134706147819630) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783927) (lf 7305658340891777351716) (lf 17114783927) (lf 17114783927))) (node (node (lf 14563877015) (lf 954868683447631936) (lf 14563877015) (lf 14563877015)) (node (lf 9371810785588483047582) (lf 9371927874227233570870) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 122610379350219) (lf 7969687068957837836296) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293449) (lf 972874282441506864) (lf 3293449) (lf 3293449))) (node (node (lf 1843393) (lf 125354526933016) (lf 1843393) (lf 1843393)) (node (lf 125908377182341) (lf 9371927886321861476428) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214564942040) (lf 6493920523659648335884) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 10773096719422698307588) (lf 9371981900930087698456) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535120453701) (lf 9371954915616207143002) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789605) (lf 7231817308207136849932) (lf 15369789605) (lf 15369789605))) (node (node (lf 1269899) (lf 3416479) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 8043645201829859950636) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 1103500666297057306) (lf 13893198023) (lf 13893198023)) (node (lf 17114718415) (lf 6125057705276382412822) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013756563) (lf 1144008871808172043) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 119860995244116) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577519767) (lf 134704670638160) (lf 16577519767) (lf 16577519767)) (node (lf 2007261) (lf 7969876235535350530084) (lf 2007261) (lf 2007261))) (node (node (lf 14698111123) (lf 1008918476045942860) (lf 14698111123) (lf 14698111123)) (node (lf 9445602264933595545776) (lf 9150503900445091135552) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14832853205) (lf 6494019600652427411464) (lf 14832853205) (lf 14832853205)) (node (lf 3211543) (lf 130854232637520) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 15301640232) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512009) (lf 134702523547656) (lf 13490512009) (lf 13490512009)) (node (lf 16040911015) (lf 855785093665898508) (lf 16040911015) (lf 16040911015))) (node (node (lf 253969) (lf 112159246352395) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 8043735273822407524396) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632368042000) (lf 134702523793446) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007251) (lf 882806692101259286) (lf 2007251) (lf 2007251))) (node (node (lf 954846693886673028) (lf 15033171975) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1116998273120780440) (lf 136354743648356) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66526963769369) (lf 5534689829625983565832) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153061708850118846) (lf 999900283486847014) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12684796045) (lf 1008926172627337306) (lf 12684796045) (lf 12684796045)) (node (lf 14161633475) (lf 9371981922920320254016) (lf 14161633475) (lf 14161633475)) (node (lf 12913288357382577569822) (lf 972878683709308936) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227943) (lf 972886377069412422) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3375461) (lf 13221666949) (lf 13221666949)) (node (lf 1333088032240467976) (lf 1117004865827602472) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14698504387) (lf 1103490769752735756) (lf 14698504387) (lf 14698504387)) (node (lf 16711983305) (lf 828744804740546580) (lf 16711983305) (lf 16711983305))) (node (node (lf 1433735) (lf 1008889888475185176) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 112162400469046) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972254741) (lf 1103490772168654896) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 7453250302382673575962) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 954863185889493046) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 8265042165009354391606) (lf 8523341879) (lf 8523341879)) (node (lf 136903762026649) (lf 828744803935240200) (lf 136903762026649) (lf 136903762026649)) (node (lf 3227907) (lf 101166478917674) (lf 3227907) (lf 3227907))) (node (node (lf 12819095703) (lf 94568200896536) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342723) (lf 9150611991234194735176) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690051161) (lf 8191246156226359771144) (lf 53332690051161) (lf 53332690051161)) (lf 3244337))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068532857727317475340) (lf 112161729380396) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 120960038027460) (lf 1103500665894404116) (lf 120960038027460) (lf 120960038027460)) (node (lf 69826438291535) (lf 101165002522644) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187977) (lf 125353386082344) (lf 1187977) (lf 1187977)) (node (lf 34638307581975) (lf 139650862661696) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834291348) (lf 134702925742142) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2039929) (lf 7010528450110397169700) (lf 2039929) (lf 2039929))) (node (node (lf 10268876937) (lf 1008911878976176192) (lf 10268876937) (lf 10268876937)) (node (lf 21475369022) (lf 9371972910223507357750) (lf 21475369022) (lf 21475369022)) (node (lf 122610245066907) (lf 6493992579054663139336) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 104465953325118) (lf 3244301) (lf 3244301))) (node (node (lf 1335331) (lf 7379562404179991855128) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 9150611993433217990732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504023779) (lf 7305577262904345001996) (lf 15504023779) (lf 15504023779)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p37522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c44b876f010e001c118513785c603a289ac0cb0f0e1e2c44b88870ede20340428009081120264048897104a12f2899c071056e03a2898c42d096d44a60e38097225144be07d80e8a25b040c074512b85fe1f0a894c10b05fe1d823c7c62d0f1d449e23184b8a24b00ec055478f81961e3c427887b0d0d443e12c910ea243122c03283ab2241448e0329121884e102a88fc2e3223b02b414e510fa21e41f288bd1170195446e44b88250971446603284270819420684080caa22f1e2c86780868f231e440655115a19e20a2889c7870195444613882d4846308c4121510fa0360b62886c7110675220e44f88830d71442e15182d8a16f019412b803f0105422686787de8f87019485b884f0f8609040098007211142de03287770f4a42da884c27105cd441e3d087b2a12b006406590950eb91f4e42787d2900b221c4025105845208b4881c2090531204e3fa8812a15b42b4065510180b20a2c87fc209044d1e263c480caa1fb0e5c1a050fba1d20e0a87cc0fd05cd43de1708298a14f081c85350f583020d02879c06501da029c04290f1a19e1dfa839c07120e5437e36990dea1df0b3c1c147ed913e1fb2876c711068143ae41787f50f091e0e3e9884f0f0543a644687faa1cf01640e050e5856e092a871c70321c31c5c445889f11391f2643f87c88ed31da441c5073856e41ca86fc6e10e05210644f8840a1bb16c429250438f421f423f5d0430fd52236447888ca1b71e3c06547058da61b8438284c30b26222c2728833913e20ca824d0490fd54366175835f069122a645588a920a91e563ca88990ee1435e07f8173011543561998370a1a701bc0ef831102b91f3644b87cca03b014c80e50d1840a18b412347bf910e1efa867c8870ee5432603482592191433617b87608293019c0a4476180ce1d82865c8ab0fd51f7607283788f9f1f3c3ee82d4a02b014480a50c9807a020a3bec8990ef9431e83c82d4a0d741ac397476d8eda22a439750b9813201a410290b904ce43163de90c391321f3a860c069217142b63c388970ef51eee077827905a91d9e027805103811d9640980cb0ece1e423adc7bb0f861d6c3b2876f102242b285fc78b019542b68568086a17b221c40650bb8f86213c40850b9840a090a85bc083000a051a85ac0a705a642ce3be87dd91321f72858d0b1019542be85780ca8f43221c3d050b18f42221c3c550af8f1a40440a3476181961e2c3b087a1029d1f863b287e0a15b0024205479d912e1e72855c657011d423e033908ea153057c04550778106032c83b876ea14f0b0c038830f04951ed643c87b4a14b05e42935085a10a1eea851c1c5028d42861618328a13f225c3dd509d80da022a3d8c8990f61426e44b8808a133032c3c58761101a102284bc19901961ec484ac8990f11424e1c68374a10342043c7509181a20b9a847c10b211b032c3c587610f420522845c11102b91e8e3d188790f8142260a38083210f1e74842c8970edd420e44c8794a103090483fc7650f8508c63e180cb0eca1e3a114c229004208c20d1c09f034541f61028240834704640d1507b85a641e606587db20ef225c3c3507580e20b0c839c207049541c60369070812301b40485071831a0242837c6e120a61cb2836c035044d41ae454876d1137226c38b4fd5813e068a1b9c6e11fa90dc61b980e306e141a60728374a0cf1d1c348873ea0cb1bf4197815705e20c9a3f4c6dd07d216ac27b476b8ed61fa2831c6dd0a921c4a830c21104261b3a82fc1f301d11da63b48892a0a722a43b69052a0bb0d4482dc6dd0e4941660ab8328a0af1b8c38050558dc21cba819d0330fd5414e4448700a0a30b241be504f85e200da826c6f10db21d441988712a097401c01b50498eda1fda823c20900b208aa822c6e90e5d410e3b687f706fd41061bf8307207f1fdc3f1c8ab0fc540f62f18833113e215281dc6dd098a152c2d6813909f140e62d68724a06f16843924835911e20d281ac6ed0e7d1eae3b487aa8fdf211442d87ee906320c441fc8ab107d40ce4558888a063040c173502f85ca0b740744fe58d7a3f92816c3510e4940ae15f826ea053168422d847ea04f178c812c88d111e215a811c6e906b60c12144c209051209ba810c51b0a26048a80fc06d0202022a80ec06d088e02427f8c3b91fe1406e3dd88970fb540663a5834f0e49403e8078526a02f01cc37c841aa02b01b407f817f0119000600480050002123421284090292404e407901190f21e8a320c41b0c721904367500f83ae1bd42ed500d81b6038401b500b8daa186c804c71710c6223c45050078416083436745238df2148c039849f08354016388818f0ac9400e25480e8a003169c2414fff8d861b242924ffd81fe01b40c5808a9ff703fc036818d088602327fcc1830ac9212644b88489fef169c2434ff58db21bb43894ff380da11140474ff18146127c23045298a521b142914fef8e2e0df444e889f0ff13fb6372853f0e093fae2d78fe986a61c927f3c6bf1fcb0d447f1c5af0e493f862b78717107e22ac44d4fdf841e09ba7eec6d30e0618547edc88b10c3227c4304fd98b4e1c927ebc6d30dc2193433e8fd58e061cb47e9c8891fa322ac4544fcf8da614ec3834fcd8da61b943824fcb8992132c01b4fc985d60d5c1a34fc7841e0af41294fc584760972380c6d30e01) (ReplayFast.packedGroup 6 0x48860dd8724a43f074c1c681fca43b00fc04351718c1a45c290dc1bd0376468290cc25720f9485e1498724a42b1bdc39e43bd8b8e17da18bc30d062e0eee1de83bb0d9d484e4098408a4230e741ca8724a41f131427b52058572040c902520d898615ba905c201216e42141205209887a0232903c437083548161c682e6a40701bc0ef80e8a4030e4439251ff807610b4237808523fb43c405451fb886202148fcc779105e12f28fbc1b70e4947d60dd91f0a3e707840ae51f18d4e1c92352c6a50e4947be81f837ca3db1a7c39e51eb87120dba8f4c1df05720e24188836ea3cf1a2c33851ab8552081404c8069217e1efc8d551e58b2222028aac06f22a9478e15690bea3c3078c1b751df8b561c928eec7110ac9400e0f19002a3b7181c33947e98a8e13143f451d9874610228ebc68d01d147561a9829aa3a70ed41ff51d186420c6c3675003858e400a8e7c6010ce54736841812ca3971ebc0cc51c988de02a28e3c44301211e0e13a8782a38b00d411640198292404400c4295852a1c928e1c65b045147061d883faa37f00d41fe51bb90b61e443b78813237546f62188088a377021c8dcc009081146de26f812ca36b1ccc39251078292441c0cc51b3909e1a128d8d13f0f2546668cc836ea35f1cec1b851ad804e089a8d5c24123530bdc1b751a7837a06ec1c78724a34b401c11751a3a19e021a8d0c5f50e49467e1d8841aa28f03cc2189146a33b014c84e519b8e760dd28ccc2c70e79465e1d1840aa32b0e2c19b51938dea1cf28c8c11102b9463e0e2810b029146363fe8716841b089c1068672a3170ec421b83fea3131cec1638376a30f402430c5185838a05228c1c62107fd46061bd836ea2ff0ec41ff4783814e1e0c133517da10e020a3e7c2a104061f3c133517b8e2e1ff41bf43b5876e0ed436751798392216a8adc083210e428a8a4c70f0671451e24884b89feb1d147fa51438e921bd42e3873ca27f1e740a4513183721c92894c0ff02fe014484e5125914221642f150ab81de011413c90aaa2471ef4889c77d014d1f063e09011029d443e37e832ca1e71bf419250d18f42053a191c3230d8e0caa85dd0bb081542e601d80a6a16b042c0a750ab812a42d2455c095228d08c603482308c8301cc32048a781ee450a3b2c4930ec92296151910e8eb701ac3ad45238a461492451c0f52261227e04d913e913b0abc894489980d6434244bc09521e5223e03690aa910f01cc8a4487f891a448a43ec095224921ee15490b8810f0194043408380ca020a042c0650109022603280888c2f1b5430b46198daa1862120c069048102ae04a80aa84cf02641334199812e0662205c06b0815029e04a80a6889f026c227440980d61022207c06b081d1036035840c848b01a4122424780d2091a121c0690485053e033814e8297019c0a5414d80ce05320a3c067028d113604d844c88a3026c22840a9812a02a2274c6d709d1139e36b84e689cb1b5c27244538136114a381c6d30e051c1e369870689c71b5c271461b8daa186a309c6d50c25185636a8614811701bc045487982ea456a436c88f10d91ea644787a890c7223c4314873913e2272410c89f10411f5e44f87d68ebf221c3af4797910e1e5a42dc89722251d6644b87589033225c43947ff912e20623fec7ff0ff91fc63ff87f08fb31ffc3ec47cb8ffe1f2a3d6c7ff0f59216642d8858908b216c422483990b620e2437c87f10dd208e43f8822902f21fc40b486590fe21923b1c8ab0ec521ae455886a8feb1fd443e48518fea2142417c7f5105d201e3fa8806909f213c43d484d90f2213241ec87910791d7644c875c9007226440147b991321ee238bc8a70e2d22864528716913b227438b488591461c5a440c8a10e2d1ae644286b88ec7220435c40198ec600623afc75f00311d763ae80188eb31d6400c507d80d241f2851c10b00ce428a8bbc0f9009e4272872c07121c9435e03690d6a0c71bbc831502b814240aa144c0a10511118605184608177027405d424b80e2092a129c07104a5093e038824e849b01c4126425180e20942137c0a104dd3f7e0508fde89f31b7427c441b80e6106a0aec06f02b90236036808c812701b404946238db6188a27fc6dd09fd13ee36e84fa89ef1b7427b44fd8dba13f2047c06d011d1c4e36c87129ff701547fd4fc780e23f1a8bac06f009e435a8b9c06f03a605d40ae508b83a601bc0b6908aa2e3182c01b47738ee6221c3ef82d8a19303cc864516f87361c928b6c34f052d45ae3508724a2d301bc0e9817302b9451603781d302e645128b3c25505a942a602780f900da42a28b2c5db22c713342c551618d161d0e3a387428fe7213c3f9481f8fea207a80fc053203d022e028808a8f5f225c3d7515f812a03bc13c8045014d45763308338a2b701c40e9831302b9456610382c522af01c431f824ca2ab074c074478d882a149a065c0cb0f1a21e442685baa2a701b4029808ea2a3013c7fe514f8a360cb28a6c78d0195452e0298ffca29310fc0475147a15a02aa8a2c15d003e435a045c16f01151e6643c8798a287109c25c480d81321d823c5c0cb0f16221c4069118a237426c3b747878196446c3c3476580ca026c3b29120a283042c0e28760a21f0194887513f8756114a83ec2a920f944f6405881b9132206a89dc0a1056a03a289cc0650196)) (q (ReplayFast.packedGroup 6 0x168c4cf89bf0986028c05091cf0ce6272c2fc83d50d731ae44b6c83909c525261a8890d813a00ac00e809f027e070246dc90d11b624962d6835124d1236e49288db0b1e165c2c8896d1355236e2ee81ef11b614c44a448db8146028446d8679239e26c24a4c6d3014602747e6888b10e619ec4a493518b5e120a9a7c67b12914d3633e872ca5331554292495f8b3a257a722c46f08ca3912934c6dd24d5246605180a112313fb693485e4923319dc8e789189e0b027400e80a1005a08b414d4eff8ab213da4d2c34f13493bd637287029de3169494c4e15909e436a477c8ef2691360e369835f06e52686051809d0905257e051809f0b86162246dc6d311b6257c4d790e11fd9252605180a10cf22682477c20d01b20334051801d014200b436c8751066a42741258397071624944778e15044e24346c1821d239e25226c1c0a11b0538561cb835101420a526c1ce151de20d1477a8d8304b23c12778ceff1d420bfc778534b8a663b6e26184e49db3028c04f859f2695385604e80a1013e385476c82751db54d2e263858aa69307bc19e5347813a028414d5345803a00b411353438076020a9a0c74b0e8118de31b86cea67f155c99ec74d26714cee1a7809d003a02840169019231b48d414d50f7866a4ce27bec88510ca184a7adc29b136f0074016822c934b027405090f69343473c4d04983814602848f3497f8dca0c1c38089778ed622524b6c0a3013e458a48ec03b010a43c443e420d8056035c0ae814102ee05d4106891d0056035c0ae80d903de0dba48ec1ef123a40ec4b6846d12ee14c40f8897e92db40ec4af853103e2259248ec0a1013e3b9c7b083451f0111b637282eb06ae4102106c02b01ae05740ba817701b211b438e835306a20dbc051809d003a028499c896d130624741ab8f5b1c7e09dc1068f0e88db00ac06b815d02ee40ec06c80a3013a027c0f7908b22e60dbc0e0871b0b1e16bc99c89a512da26dc4c186d706ae38fc7be837f08da463299cc6ef0e254cde95284e2a66b1a2c35453338da64932998c6ef0aae1d44389532f857a083c126532d856e4c92995c05b017529565308a5b079e2952994c215042e1b3a993c0990542436a992c20704994c8e03482010eb1481e1d89206a643040c1cb82e6a63f125c1d5862d081d4c76316840ca637168493053198136125442d5317855e073c85f531581e603d478553138bc216f2988c6e70e594c3e081930d83aa03a2985c1032613075c07453079f1210b47cd5305856a0a0c981c20904dd4c067b48f7b25ff075415c838d06dd4bf61cb838b1edd4bee07f919c915322a444452f99fb61c0a977c06f25dd4bde23484651bf94bce19f86ef03aa4bca72ace5508114bd670281651bd94bce0fe854f0e9e4bc619b8712a5df01cc29452ed894e1cf2975c0fb1c0548e6246842724721032968c38b05ee4b4419b52e9807611a405452e78ada1132767c431085a3b3a972c05d027d4b8e3bd80a6a48b0ae4173400b892e0ab4078846901521dec3ff844f08a2002c0cb9244a5a30bdc0c786cd0d8e05d4292852725a20754252807325be0e2c8c486cb0cdd4b8607a848b211946de02591b6a5bf028415f80e88f2f1e5c09652dd837a48823cac42f09be1e5404252db820e042c6f752d985720dba3cac79502594b5e08f8fd4a5ab0e2c1b752d38aee0702968c38b03aa0bdc967c0d306dd444e8898770a11b019c84652cd80c24b2e310822ca593018401b52c78e921cf2962c2a1040609cc13352ab893e4aaa858d0b102994b0e0ed92c1857e0dba95fc59724d2178a95ec5450a9a0fea95dc0fd01750a5614b8299037a0a527e9c35f1f9a3f4c39752b984763cca95bc5fb0c294ad6435885e9167216445952b38ea21c92958c5a50e494abe2d284f6a55b131c27b428985820a22954c6d925514aae1dc841a880702e414e43f987f2008c20152a98e9a1c92953c05b08f60ecc1fd52a590722282951c5b3254316442f2529f8b3e131c27c529d911649c294dc83310c2184c35984e288ef166c1ea8476a53313142a284f8a52f131c27e529586b20d2a949c15725231bf4295528f8dfa0c9a946c4c509f54a2e26284f8a5130fcc311522788b6489a943c7530e494a16421888d0e054a0e37e8157064d4a062d88586a4ff06bc392527d8c0219b293dc5a108b6161293cc5ad09ed49de2d98572a497492c42b52759072224c38052738d6e0d32938c6e10e0149be15f8374a4db222c380526b8eaa1c92934c85510ae20cc44684e50d5e1c02933c3c50c25499609e84fca4c718143018036a4c313342c3513785b644da92fd25f0e7949262c99248a4bf1a5c34a9256a4bb1a5c074525b8e024966874837ea4af07d40f480e8a4ab04e427c525386aa0dfa928c2bf0511493e345873ea49b4384380524b911a1c02924c4c30ae9491e0348811217a41fc85f800f0485491604d849710b544be04e912ea487007c11352418b42162a91fc05d045948f63be880a9c7703d407680f31c7548ee2059239a236021a91bc79d0ef548d636d822ca467181c33652318082108c2058e55a2360212727ce550c5a393a8b4c11922d117362e684cd0b0948be37a873ea45b04047f9c0551fe548ae0b8815ca453072c17f8146a44f13342ce85c10b094896078804708de02aa3e7c2730f9d488e0dc81b72341) (q (ReplayFast.packedGroup 6 0x196c32a802900360ffc039806d2766259c9e8823b1b6e36e420f8992a7a301b44ad93cf87a236da9dfc5530e154ece9ef88f8a75b0cac7e0865b0e161c44014801b0aa60ffc9d6895b27f223d20a1c145028642529d6c073247b109c2168f849f831c2c3888fc100e2057c037802500363aac0b0813f1cd543de3b7909b08113f06038806d1b21379e91e80a893a70bfc4b5470b9f821c3c4e988d30cb61c2a4e9c70f0cbe232c385d0f71bce274c38580710036009c9d9822d275a3bec1cb825b1e614eb612b8259072e3c3287bcfc127a9379e38793b093a73f04387870b01ba033c0368de7279e07f4475904d00e201b46cd806f1ace006c01389d3045a363412a8db10712372c17f89209f831c3c036870b065601cc20e8713279e1bbc9d88fc1209a01cc038806f084e3b547a8838b27ae3ebc04082ff11e13f06014801b1bba107c6e9865b27d51c4e039806d1bce109c7e0470f8e160cac97786ef27ba4f3c199870f11f2196c47f93d500e601b4014801b083a0f441ff8dd3084e3ed211fd0b70ede08fc42d470f80e601c400d802727e61c3c2138f510cb6095c1168f228e1f01c40368d9b0caa4f42385d3ad0e161d4487b86ef209a4f849f193be8e171c2c378870f0cc24f6a387c6f101be0374038806f06661c4c191874506e91c2e33093f50656037c06e807300da006c013865b045a4fec21284311b72377c6c3870b0e1e4f2c12a8dab0d460dbc81a53fb92b64fe611d865513254fde32d83fea4630e8c91853f5865624049f9c66112594fc6039807100da365c9eccef704b63cb2480c07300e201b421284311b2d0cae195890127b21bbc9ee8934a7d301cc03785269e5f01c40368d991df2096c79753d98cc224b42978940a75b1bbc47e93ad27ab198447a53ad8a5e4f7447c49d38ca2197c9d6496792ce08ec4e953d1924208ec4a54901a7a24fa419993d506564f64480518984aa095c6d8490180e23d5400d80270cb608b432a806d12023c9412b8de2920323c48c48900a7df01cc0368de90c5a37729f6d08905a94fae9ee83fea3130374039806f1dae3efc17f862d1f6246247e153dba7d64f749ed53eb91be234c9ee852f11b14f2e07080dd00e601bc9e585daa7d34f649d853e79a82058c6ac53e59aba058c6a253e38dde4f729ecc6ef27a20cac038806f00da009400d833527b24f846cd8eb11196058473893dd027d4f86012801b27ba04fc72d88df11b214bc33088d29cb701c4037806d27c2356c0b38e5aa7c301c4036816502c6350a74fc07100de01b46bd81651d3d4f6619586ef27a20cc419a93d9277e4f76039806f098a149a9dfd3bf0cb24f6c46f88d90a5e234a9edd3db0a6e14cc4c753db935a14f44c453bfa77e4f6c9ee853327bf26cc11d895ca7bb258c11d89cca7b723f429988f8a7b30cac0368de327a20cc419a832b00e601bc012801b1dae1bbc29384c5027e3a5c0b093d78caa4efa9eac32b25dd4f4e40183d8a77f23149df88cea7a30cac97793cf81c20374039806f26721d142ed86ef2797133429353b382be037406781fd1b9b1d4499c432ba7660cac0af8dcd278e4f2a3e0c7c1048d4f36012801b027d4f2e07080dd0bb6057c36c80cf03fa1d449db53c982c23b0a9e3c0dd019e0d440fe4dcd8e223e72429c06f00da35a417f8dcc8657154c9e387090e224ecc296807100de00a400d85570a92237c47488d311b21b9c2cb85e310a63f4439783550656233c32d88c511c60ffc11d83d11e694f1e2ab865511c94f161ad904527870df49e0c7fd11694ece38893b2a77f08ec47253bd8e4a4eee2d685af07f54ee614182e6a76f168c39253b38aa64ecc9dac74520c54ece039807100da00a400d80270cb60ffc1168f911e7636f47c38f150846095c47a53b181ba033c0fe53af84b2095c78153ad92b608ec4c953ab802e103a9d4c25911894e9e00d802704594e96038806f06ca0c8a8c6c72123194e8e2238092a7431dd4407842708120024042539f854608c23adc75b04854e761d1842108114e6e10093998562090a9cbd279027d4e5625b91a3a34620a29c9c04f01f202328e3c055238d4036806841aa723129c20d538f8c8a4c929c6c74723d94e2e07280d502ee07f29c4c47b270f0ecc2305385821206629c1c6f70e7d4e0615380ef217d15fe2bf8fd4a6ff418412550b5838a42d29bec067039a436a9bdc4cf07821b3a9bcc5811fe14dde1548246a6eb072c0a753738b4211542e6537181f2023a3eac2670faa1fd43414e159c2a1a0a9b7d2590e0d4db62a685f6a6d7171c3a485450bed4da60ca8348a6cf01c4126802d01d14d9644588610c254d8e34886f30e794d8633d8474a6bf13149aec6fd0d9d4d5e33b9356a6b70144048529982ae1bf494c9358a6831bdc1b29340a6b313342c292ab0a554d5e1e786128c33075496f44db8d66136c30c42898c02473c144866ca6ab116c24253538c0209a433752698dfa14828edc71b08ae120a833c5910b6615ba4e5c35301720a624dfc0a30142476a4d8cf8d1b86108c7cb48ef934a236e46d88ef12a526be3799066935709e4719499f843a186a477c35111de1d4406c80d70146028433889830d460de41cf49658552216a470c54f2671236e46d88e09293169c4d048e1924a07bc0fb89af12ca0bac37286d311c214e44a4858f0b5e) (ReplayFast.packedGroup 6 0x49aa47bc44d00e623dc74648f98b564a2a47bc44d084610a474488f911ee46149d38e68a30b01c47378257065624148c1c707112621642f4485381ba033c42948f780e239bc19583f30c4239a412b890511ee1c1c2cc902691f310a420e84231d1201c4737832b1dd239a412b88f8a2df063c9e350b1889a39fc226916f030642c28b7c44d1f3645bc8c1832b0a7614bc09c89b4a307113419588e70a763e6a8b7c44d02be14f47cd90b1883a0cac039856509e6425e7c8900f88463e1a774c0290036460a47cc905257e23e2226c41d065601cc0368385089a36e4218923d1f263ba473e84f31ff13ba62268073070a01b46dc923d00de3b0425784b502c2041c774876f0ee21e743be900f1c86069c8c28ee2a01f01b40398db9007a02a2774c06d00e636e40378ec102c201c479b90b71e2626ce31093a692d71884148822a889b12b42168431070a10744b5815f089a0cac06e80cf278e07f40dc839b1b3a416c4d94deb9f4e22747744d9d8db61c92226c96b02be12b42188385083a0cac039806f1b3a05842268ed49b3b0e14256896b0862057c20e832b00e63a3c226c5650dba037406793c7089926ce0398029003615941ff8fb492d712b42168431070a12bc25a841d00e600a400d896b13663bb46ce83ff1bd53bb6070807300de152c2628713253e403a6cecd9d085a10c40398deb831e3ed26cec4310c42063c6ce4dd79172216a6cec07300e201bc76a8f511d1e3c8c01e8107216e1dbc3b8879d0efa05240e28eed034e02a472949b3885a10c4257832b11ce235c383888b1126218442c89b30bc935ce370872a93a7095c46249b38e2a163c2cb859111b2237426284fd07e6238c30985f90bf6239434489a388b619b24b5c181119512b6257832b095a14b429d852f0a7a268c4da88e70b56060494544ad870a01b40398ddd031e01cc1c2806d00e2365c0378d63095a12d406e80cf03fa0e2c6e381cb05fe0abc44e8d75034e069469c8d4d012a041c3b048f18172121a3c7c38b03f911360fe85ad22dd0e1625a84af095a109421383850eaa1a8420e87470f1e23c44b5844d13a525ae06e80cf00e201b46cd8d9110a7063c0fe444d899a159c03688530b0226cc6f4844d1bc1214e06f80dd00e601bc0368deb0a5618b437e86f906ee214c4b549b3865600a400d93b10a960ffc327806d136618b40c78dc2889b0eac98f913d089935a61ac905493a7107c213842501ba033c0368dd31b6e4f4485848f1883a12d42568425084e107c1c2871b0eaa1d1c350878f0ace038406e807100de01b493091651ad223c46ca8d611bae35cc15889d29ad3037406f807100de01b46b38d9b279635dc37e889d06ee372a478c0dd019e4f4447849d380c6025c08581c5212d23c6014801b08b60fea3c7c0e101ba01c4037806d00c6176c6ce8d691bd60ac431690811af2025c0e28e14870b107c21384ad096a038406e806d004a23c46db8dd521620e142ed89d30e4e01b40378d6100e236540318097038a22746e2873b1bae0ac43c7438580da310c6ea806f1ac201c46ca80df01ba131c2cf84fd0b9e49fc6b9889d1b8a0e14392527f80da310c93f50b180da107c21384251ba61074802505d875611324e9cfd51ae523c621384ad095e12d420e832b00e201bc036905d11e215940af89d3216236446e08d5f117e1c2c2e790811ae2423e0e2908ea163417420e900511e1420606e80251fa9274e03689d3200a37024ebc32d0d9a14aa1c2c38506e9274e195802900360ffc36d83fb01c2037c06e85db0b421c944e9835106e9274e2b2815f200a01c4037806d00c636446af88bf1b6a1c2c0e582ff216123c6014801b083a41741ff86210c9e1b6c1fd8427084a12b425a832b01c20374038806f00da1c4c6b38d9b1b7e36344e993cb0bb61bf42d0872513ae372c17f896b11e24fbc12a86a31b61275e06f80dd27b5274e03680711b36274c840873b27de26ce4d989d70e0e224c42c93bea10301c40368d9b040201bc6b380631b961cfc0e582ff055e1a8c6d882551172420282ec427084a01b482e87131b7e4f7c9ea49d380e201b46cd806f1ace1bdc39a86f30e724fbc4e98dcaa7bf1bd49ee53d58dba0cac07080dd2796176c37e929f0b3e4f5439253db870a0dda9eac35102720cea82ec4ef27aa4174195854b06814f5620f84270dba01b46db84ef27aa4f5e3aa902ca7ab037406793d18a9607f245fc06d012a026c45f8d3508f636ea9d6d08d0a9622da385c2b10546370c3518da486570cac385871111fe152420e807300da00a400d93d1275a36e29e8c41d00da00a400d8427083e4fdc6db53b3a47a36e247fc70b276623fc9e7c0dd019e057c0fe53bf8b2e179291dc017000e48ea9d9c5570e16154c46948ff91fe1c4438548ff8e16152447f499f8cf2267a7e0c42d1d9523fe3858fc10aae23fc385832b0aa601cc014801b11a64eb6213842d0cb60ffc7c24fc18e16154c47f8fc103de234a7e0c8ff00da00a400d8fc111b2196c1ff93cf11c53f062ab870a91ff1d4438586d901c20374039807100de057c388870911fe4e9419486cd0a563f042ed4d4b80e6352c213842d1d0d352e039806d1a9a107c6a54fc1a78e4eda4b3c59120d523fe38585491f824eb438593bf0052006c195865b07fe1c444b388f500da23e49e788fe92cf)))) (q (q (ReplayFast.packedGroup 6 0x6946f544f18b7621443d34407884e108c08693f900e63a242038189212d101e2138423021a4fe420e8e971f0e1c4411ec23d0aca13c48c2423d9aae4fe2086d3f9083a00a400d810d07f6152c00d841d005204349fc8d550e220fec27582fd0b6201cc037852b0dfa0cf2086cd5527f2009400d8d431a7e0bf461984991aaa10746a993f90a5a01c40378d450e22398c7378c7b039a101c701847d08f63a541d588ab1cea026c151825901e6018c9f190bf02be01ec85e810d081e004c11e87609157037c067839905ce1a9c90b4407883a354c231803b01da101c73a85af11560e661cc9200915701c473780df019e018c17386a304e23a6c15888aa880f03b401d80711cde018c00d802704b20a8c20388ab1cd209c4310822a9a8b01b46a84d3f85fa30cc24c8d5527f210742138d4d07e634fc2ee90049a7f01b46a783f327b601bc69f81cd08c6107406f80cf00c6500407880f71a52351423e90050bea0e5c17383531b39353e04a809b1a5211ec6a74d4d9aaa4fe420e802900360ffc2778d53031e15148c24c339aaa10746a993f905fa0374067807318663a346a685dd031e07f480293c70736398627787249a9b01cc0368d4d1ce61c440378e61039a123c07a80711cda107403180290036399474590bf0f22433c3df882f1d060ff4a01c46309753a0e3108e6704ae080485b824102be0bdc17f833b07163a0aa00c791105e12ea732c56700e601b46a68e7300de39840e6848f01ea018c73280ca9d2708041204e6580e6025404b8dff034e3992739c07100e639b415182b11ce61a8c7494e8b81c201cc04a809b1bfe4e247454c339aaa30cc9fc53ff8ed21c1a9fec07300de1b24361852a9aab4fe49fe8d551cfd4ff69fe806d27f2109c6aa8d46a7fb4fe40398d551cf94fee36686c70a554fe617e93f58b624bba9f9c0df01ba1d5c3a48376a7c703cc12c82a310b642343b7800501053ede0398fb723ef47dc21493e1884e3e6a8fbcf931a9310c47c849d39a2218a62168d0485fb107417e86291a924f8c4e98427084610a48fb93e11f7547de17e86291a924f8c4e981b723ed48fe1028230a3ef10742118429250e3c866a98d0a93a70bf43148d4927c61d4c039806f004e1e3c8fb842f08623ecc7c88ed3247e0594790818113a547de039841d1f7e344c2168fb527c247da860c2a921813bde12b920a9c5f4fbc079807300e23bdc717803f04f221f48788082a7df0b2412c93f0a7c7352431482fd083a01cc03693e31bba376c2158dcf0ea601b403993e1188a47da9f1c06d083a4f8c6258de3083e374c9f0875323ed4f8e036841d084a10846e8875327c54fae45490dea7c74f840368c4923ed4f86014801b09ea4f362d383fa9f6f01cc0368db91b7e10946de44078546080413c88ab0156101c3bf8eed8f7e090a76dc255273d3a6626292ae9d1f037c036802704e209bc7478d2d04e634c2747c27504f235f26a9c02900361b7436d83fe9a93352417e806d1d1e3a646f28dc1083e06246a98dd49d3317bc3144e97804a006c36e813e9d1f35243148e8f05f93a462c98eda9d1f01b40398db90312355a6a4c62905fa35242a2842d078a01cc012801b1a82425a6a4c62905fa17bc6a44d578a8a4f326a4cd49084e3ef46aac1831aa713cc9e64d4980e63edc7ca8c3389e630ca6a1c4f31a83062409f4c3383124f32480c64f07fd23f612b8f148c6f18dc79248c18b56483a314c62912811e3e03980711ea224047a743039e4610c479042fd86060bf4039806d1a9a18a4460862905fa01cc0368d4d1d1a10c41818eed00e601b46a68d4b00e239b420e8ee90c6e399a181c2fd00e601b46a68e8d08623a3c2f78e9085fb0bf431483030f1d23de12c88fc8f1f108c213878f1d11230646f808111f91e3e3c789b31cd11e3e0388e6f0c6f095c47e430385fa10a42138e990bde3a5a17ec06d1aaa0bf4181832a85fb18a40368d5505fa0c0c6a3841d1aa2109477690051aa50bf617e830311be15044e7430380da23da17ec06d1aa6140428488f700da01c46a1806f1a7e30cc6a3841d00c623044e78d511a96123431b878f05fa355c18186250d46351403680711a8623f433182550c423502181c8c1060627323c7c0dd019e01b407b8d45072e07f231bc06f00da34fc06e80cf03961e3c6a4430380da4f6c0388d4300de34fc6198c3500c60bf41818d5705d218da9edc06d00e2350c15882a31aae1a8c6a24303a17e42f42078015075e0eb43b0830327b50bf631682b1217e42f42078015075e0eb43b0830305fa4f6e38093d58ec6222247bc5ef1aa610946a8462980da177422688f70c5235429dfc80f217a404485f800d029118a62ee8628a63f13c49eb8340a4ff1c1c473462991ee1134195927f00da17a442b888d0f5205ac3148181030636fa314cfcf11cd0e4636486c30a4d050e353872507220d02086c2a300c61e2486d939f0eba41fc3178629021a043c12087630286222438088e6a16316047ea48f791ee4c7c20e832b216206242b284f10dba461298fc44d263e10a48c193bea7a317ec30953cb855e44aa9dfd31f0852108c47b844d065601c40138fbb277e48fe310923ea77f24149d8cf2504ae3d529d3c62d1ea94c7e47b832b24fe11340398fbea57f1be49ee527f8a7614bc29e89b50272239a8c2c853278e) (ReplayFast.packedGroup 6 0x391c8fa87b78052006c23e8d6286c70c0c213807300e20d8c84b8f3b216e26cc78a43638ee20d8c3db810d0606109c0378ec3020e1074841877d007a00a400d8da908c611ec0548e468f6f0434181842700de3b0c08380711e761dc4841876f007a10747cc809b07564c8c6ba8f148f1f041c0a4444d839a05221b1c3030846109c7c3430380e60d8c181844d247a3e42226c10d00de01cc1818ec106c605840388f370036009c7c880f5089a1dbc85b92cb1e2511361818363021a01bc0398ec102c2041c3c78f9101ea11342f78f95039a123c3db83550f3a051c17b930100e601c479b806304b20a8c6eb444d86060d8c086806f00e63b040b08107089a3e540e6814906c60c0c039841d021a00f40378ec102c23e4407a810700e23cdc3cf901121061dd409690b709ae3ba478947b780de01cc76080711e6e018c1918f7b055e0bfc45e90ae889b0c0c039806f1d821e3c7c8852d00e23cdc2d8832b089a273c3db87bd06aa0bfc19189628f7b01cc7b48f7b071a25ec1c0c38121d21c1a3dbc36300e60c0c7c885b1089a01c447b8f368f1f0d8c03991f706070d8c08680731cc61edc1818f7308623dc2181c7b7083a231c6a9810d06c600f403980f30f7a05840838d430f1e096415190c90ee2420c4d9830324160bdc708847d03761c941cd91489c2300a400d8da99b520fea6a6d29f07f5350e3de816101e600f420e80730f1e096486487710efa1ee44d983031a8639442188e529a870804014801b015209e423182210c1e0ff23dec07300de3b542188ed28f6f1074463810d06c6398c01e807300de1c444d98d431a9a058403f8eb71d4a1ef47638e3b1c221edc0d381091d3938ee037807300e20584756818f007a38be10082a3215638bc1bd877f0f7e090417b833a8f6f01bc03980711d5a0a8c20e8d531da6033c031801b034e38ec74e87b70f6a025c0e387e1229a122c16a8ed104e211ec05d4e3b80de01cc0388ead0546038406f8063004e069c74e8097038e0d140cc8eb50ace4e241378ed104e2122c83d837b1bd51ef6037807300e23ab44d98ea504020a8c388818f1aa60e2c71d82f704821ef43be8e2f1bd63842717c279014d35361b1810d1cc601cc46389b31a861c440c7803d00de353407a80830ede1e7471793a91d6e041c91492fd1ede214c71d85ef05ee3dd4732c1cd028d38be03989b30e22398c01e807100de3ab4796810700de01cc0388ead01ea063c45b80631a86020c3b7879d1cca3d1415281cb10b612ac24588d71c5e11ec7a64e6580de01cc0388ead031e0e2c71d885305ee17bc0a381cd1ea538ee1c5833a9a9b04341b18073031e398c0388f4f27523dc2463c363021a049420e80731cca231c80289d38b5a0622463c36300e604347328711031e39a40b088e70da614b44e98e63007a17cc2fa8725072637ac6a68353035238ec7fb88c706761c1c46b82f7111619ec8ad88731dd611c47104e6980e601bc7e08ed29cc710740398e631aa6274a731c1251cc60e5c3518e690e2239b60c783409cd3107407080730052006c73283fb07fa4a7c30e84610cd939967328431085e3eca732cfb5085a3efa731c0df0b5e47c41a993209bd7486c4294ddf8b5e22aa6ecc1071b53135c0964d75825a135c7744d6389de0fea6b0c5a1090535361a8835301be033c6a64d5786b24faa6a6c2e70fe6350e9f7807327e2350612b8f069a7301cc00d8027246a32ba3f9c01b23590d8e039806d021a0d8c6dc470f813208143ae436380e601b43878ddd00de358c0838d411bb6214c1bd806d00e601bc6b1838b1b8e072c0388d97072e36ac15182ff029e1e943f983630e4e03dc6a18761113a02546ba81a71a71350e0c793c700da01cc62280e101ba123c2458ddf1bb2176c2bb8d429a8b1c9c1bb4d4180e601b43878ddd031e1c440fb8340936b17c4977470f883a26d426b8029003601cc03684df1b9e0fec23185350a5e01bc6b18163020e049406f85af1a8a34e4021870f1aea07040e2835302921e7c3be80a901de3502387c52d00da01cc62281a90e4a0e6c9fa80dd019e01cc0368ddf0be207f438789ce9a8b1074014801b07f616bc038807300da365c0378d63188a4a9c6ec8ddb0136122c4558dab054603dc84681c51aad26d6036807300de358c0b18125136a351469c8d4d1aaf069c6ba4d4d824a26d4036807300de358c0b18107038a05243cf90830f62351469c80e1025a06640258dcf271237642b68d4d1bbd35562d6928a9a9b01b40398c4501c203740de81bb0e4a17c43a385da9a8b01b4039806f1ac6041c8408d75038a46c44b24d41a64236aa4dac52d00e601bc94f85290b62170419589ad935a14ec4da4965808604b217ec029003616949e6423d92ca1dea0c4c4c509f9043617e810d00e601b46a6810d05fa35149fc8d4103121c4420e823c9a77107c6cc4d379a76107c69b4d519b52107c6d74d4f80e601b46a6cdb91b6e107c6de4d4b80de01b46b0841f1ac935160368d4b1aa13506036802500361b746a08c349a7f0bdc0a644078b5e13f217ec2fd085a101c08693f900e63e4474689d31a7d350e94391849a7f1c440c4802500364c7c09f4c7b8df214aa619c27901550bf6203810d27f20bf40398f851d0e341491180731f66123c07a818900e601c47a5806f1d96037406781fd0716)) (q (ReplayFast.packedGroup 6 0xcee24c81cd0c6e01b43928143072635446f582a31a6e0cec04a80ef219922fe092841d0e22274c2b248bb8b5a13f2317c62f047a0d8c38888bb083a12c4296810d117e00f40b08901118a17a62f4902524fd2406014801b120122fe20e823d06c626cc317871111760f14258852d00e601c403684331b32362c40b8891117e17bc37c93fd0c9a1a8c3838daf04aa2412317c96b06c614b445d83c5021a05842198817112201c411e806d1b321c44181894b0c5e1c044a7496b8962232a4b1c5930986138a2f4c52d020e237c2b285e909ae0e1422644ad9116164c26184ac9237414c39548f784023b6a45dc41d09620d8c11e88bb117f354c014801b278e0e6c45f8e6107f522fe6a98fe2917722fc1818427083a12c41b1823d05fa17d46a989b30e221234038806d0e4a050c1c98deb06a606a46978d3306763a3c69580f705460bdc45d9140917f0c0c2588363021a08f409288bf1de213bc20e8d532309214e392839b8736214a462c1251de122fe0788043084e10746a981070052006c1fd88bf0e22118c03685f50bde3f641c981a901520cec3bf82f70f4242d40a781cd1af122fe20e91dc917b1afc35d852a916f089c31148ab8b5e12123dec7470e791c4e17b92c28e171a1c1c48d448c6f01c40368d3b1b2912c61b1818f047912b641984e286c712b40f8841d095a0c0c1b184270852108c7dd82fd00e23c840868161047a037c2588f7723e22314990828f276112c60388f5502c24ea2256d3f5060612b4258841d06c610a42118f21021a05842138107047a01c419585e910ba1ff431b8f551f761c4c4c0870b23e23ddc864876f0f3a48a41bf471380e23d541cb8f7704b22412385c02900364eea31bc39313020d4c48d90ef120912c64e793f5065512b608683630606109c2118429024a1074039806f1f7614a42d884b1230612b2258c06f00e614a407080dd096112b60388f551dd218da1c2d1cd0f3d0d8e181810d024a01b41b1842508423744256841d01c20374039806f0052006c294838507f612c694f93df0bb512b61818363084210940368dd1021a058c092841d095a12c4014801b1de24fda258c1f111cd12b61b1810d02c6049429a8ef103e223621c2c07300de14a447c85b1065626b42978535139d0d8e385823d0606043420e806d1bc6107c2468dd3117e0d8c17e84ad09620e14083806d00c6051c857879f012a026c00190831a7a378423d8e10896301b462580f101ee34f44558db0870b107403683031bc6107c6e9836305fa07146bb81a9070912b606e82f7047a0434083870b00da378c181848d0f7a037c0388d9b05fe372c1bb8363083a107c6e982fd27e60ef21b1c23d060622fc08681070e1601b46f1848d116e12c484680dd00da043411e81070e160c0c6f1848d117a372c3de80df095a0bdc1bb8363189607340e287131aee1ccc463c1ab0e4912b611e830300da378c08681070e16123425888b7117e018c85781cd095a250245fc07100da366c15182b11b621a8c6f444b180da312c25848bd80da22dc62580711b36018c15782ff039642bc258c4b5096203c407b899d1a7a377c6d848b7812a025c69e81a71aed1ef6038806d1b36018c1cb838b1b62372c15180f705fe072c85788b7065e22f23dbc7470e491c2e03683030e16374c20f8de28e1701b40af8c4b047a107406e80cf0052006c38581fd278e0e6c9de47398d9a0cb2385c41d047a01b462582fd0e160e6c1c987248e17107417e830300da378c1b1838580da312c4da872486c71234038806d1b36037c06e8027037606a41a98d3d1aee09bc04a80f11b460aa41a291412352372a11ec10d00da0d8c11e838502c2058c6df4385847a0c0c037806d1abe10a4762423d821a0d8c036830300de08f46af8427279108f6086836302c2353c1c2806d06c604340b08c3f060610746de848d0e164f3c17e85f50bde37040e6873908c622fc392807100da364406f8063004e06ec1a98d3504de03c4054823d1b411ce6014801b25791c2e20e8029003607dc39c83fb09de1c2a39cc5af0e170d8c0af810d278e01b40b08c3f24d50e160368363021a058461f815f083a03740678043009634d46db87b703761c942fa875503f90d8e181810d083a01bc036801b004e0d8c6af81071f6e36f420f848d1b6e0e140e687391b4a1c2c02180491a6a25ac6c0470b91ee1ef40368363083a04340378d5f020e36f4181848d083e36dc1c281cd118e1e7c84180711b22018c4b18ee91b0208043ae83ab1b7611ec69a80f10e1642324b1c06d00de37646af48f780da0d8c20e810d00de357c0838dbd0606107c6db88c70f3e420c014801b07f60ff426b86211b02012409647bd918e1e7c841836300da0c0c6de841f1b6e04340378d5f020e107400188bf08c6384239cc06d00de357c0388d910052006c15180f7211a4eb445f846307f50e161b1806d060636f47db80711b2201cc0378dc10bde0e1419589cf0f7a258c191835527d6274439d87391b860ca431686cb0c9a27323dec32b139e01b46e0806f1abe01c46c8807305fe1ef46da48c786c601b41818dbd1f6e04340378d5f020e01c46c88073245236d42268dc10bde0e1419589cf0f7b4fac4e8873b0e72370c31689cd0c0e19321b1c36301e60c0c2138f6b06c603b41818427083a01cc7db909719e2) (q (ReplayFast.packedGroup 6 0x165460c53d980be0ff29eac55d09f14f36613859918014f262cf84c700c2017427e53c786b64faa9dec2cf1fdd302e605859517dd2afe55f859115814eee1648382a76319e4439496d92da219a9d6c5930b362c4a9d4c24b0c994e8e29783d109c54e862c9859b17ed1fee43187faa73301841ff539589864cda9c0c3d525354dde2c9859716552fc62c9859b0b2e2fc29b8c5a70bed439601090e4a6df1bc419883249fbb17ec3718fdca6cb36a452153638a622cda828c35520a14cde36b9336a6bf1bf40ab8524a6ab1be420a8520a6971bb439e53318dc61c0a98fc67d0d51438e36990e2a63b06542c343c1806a008c1e0531381ce035498953179102218c19d531385ce4b2a1e0c3c1076622da987c623260f19741fd5301821a256a97ec2c9052d4bce2578f86a53b4a6c94e52cb89461aa2952c677060513a695284e8a567402430a52af831e0ca294cc2c70d51194604a80971c4e38843288097012a2534997862d1c2d4a1637c86cea4ff028c7e584f709f20ecc09b8036a4ef49945ec85411431499629d853f140d49360728376a497492c2f2523b8dea1b3a91cc5ab07ea4992915c34f2069487e36986d5167d486e1ab8f74a42f1d147845215821a265a4cac10d1329483e0868970a4170d6c7ba520183b60dd28ffc033004604fa790c6a71e4147de1f588f0a3eb0d0465451dd8dd20d6c39651cd83ca03a28e4c5af090d46c637c864c8fdf1fbc92451ad9072219a8c2c6f30c993dbe7b788aea307222c383516f8dde154c290515b82ba14aa8a4c4c320cd450657a8af315ee2bf457f91358986419c37092849063130c924883109c5444e2688159252143a694d888aa1c31b240ac8122a19b134409150ab81ee1e1a84bd3071b7d4206011822ca0f71aec392505385be0a7281ac6d925653f7e07181fc9fa7409438348a991521c027e0d27509c53ef603084869f6f0fb42434f75a4b23f327b7c88d21bd3d4e36986d7164d3d3e0e880e89e9b0b844e64f4b90e6222c86f4f458fda3f22796c10d12593c86310829c931304344c44f098dda1d02783c20904593bfe370924c9dd743843834edba5de03a276ac6e10dca2bb2769c33919e53b46297853116193b36298853313f53b2e37c93289d8f03d49ca4eb98a7e4dba75bc6e91fa51e0e07787829d6b03d49d04eaf899a4a62756c09527013a9e07b82d89d4b01a498b4e9d891e4c4a74dc0f52471229e24888a68ecb03d43b248a581e62292619c103243d25960848964808b0114619470f80d21c3a747c59326953a362d093549d171b749af4e8989364c72743c0f123913a0e15c930e9ceb164493b4e7381e247fa737c493113d22661568898912f00ec44b43738da60dca6b1c5a51dfd08461088d629a6f018469b4981831a26024b5c1dd12d523c62d788f09cd30d6c8224e638202221a43ec0ed10f93986316894c9baf1d2c6eb457f83ba15fa317c63b0c5d23863a788e0923319ec48c4e558e8e4d8a729c04f26e138ee19a93309c5f1d1481a4e13857a3f7a3adc62d0eb538462a3920e9b5b12a416080e89b1336b46c482591e1136b612a82571b5937ae2ac85f69bcb081c1254de18b824db26ecc5591bb1377e10e88ec9bb3131c9574dd786ca4e0a6eac5550a5136a610e8679256d368e15b82509af3087433c825f256e1f1e43087c69aeb00c400f822c9acb44d400180111ca9358e185824e9aa7081c1274d518d9a0ca26a7c38b25e5352e1cb88de8eb748ec3ad4d45840a4dda6a1c5cf24c1350641984e494a70f541e88a52936700ec4d9457f824215fa69dc201055e090269bc28314ef1884104822a944328840408a769a5716744e7c4c70b0d246e370891a939b1d5435449b58c7a4e424d9c0ed2226020a4d6c1210b063f524ced3d904b235024c0c0ff274525ee1ba921506dd25ae25085810bb5240608c90d291ff182c22c866c91bf040c0fe82e7118b16a41a99286917f008c1d9939690a70444186922a8c6f081c129462f8d861af436490610bd30adc12644b1885611bc02380f1091a0e8c9ce880b217a200c41483d90a6612da1cdc0970216071484a4393a17a10221b1c055088a023219dc6770c250c0e37185fb26ca1c0a17ec5fb27aa1c0a11ec8df00e601bc29888e70a5216c447f41438c5a4e62086c06f06060cec08681430852109c76b414380de01b46b384251ac90436037806d067608f4181841d021a0bf40a18c3707360d8c730900482871074014801b0846050c1c9836307f60e6c7304393883a108c2d7814310a50bf6086916f0479050e0378d531915043619d810d00de01b41818363028626cc6ac414380de0cec036810d083a08f418183631aa60bf43888551028635740388d5b04aa23aa086c41d06060cec1b1823d021a00f4213871100de0bf46a9818f136617d475381431d7203cc03780711d5e095c0c78725072637ac7178e1286c701bc6a58423084e3b3219dc30306c618bc19d8423084e12c42f78fbd039a18da258c363047a0c0c19d84270e2204340b0803d096214b420e85e88c6f1774086833b02c20c0c21184b106c614b408381250932113477887a70a9e236442888e70b7612b4383433b821a08f41b184b10c5e22fc039806f0bde22f403683030c5e0d8c086823d096222fc2f786370be617d40838711067518de6ea841f1bc9) (ReplayFast.packedGroup 6 0x1beca5a86ce96ab0d645aa54cf9f9e2f46449885917a22c72a66c03d0109532e0dd916aa9932ca44b18b32a0930d6476890490695531e1ac8ed0a98b0d7c1ac8a46a75f52c493e497192e236049d78ef2a987131ca5254c181a603441ba4e9b8dfa443c1a08e9a9ec33db478b82731ec114062808509200d52c6339868f04dd488655785311555234e469922108f652c2a5ac2f12969525e03880df292d413e889904f1d150dce1ac8372a97f0c343674d659eca36d47bd80f700ca3592a5ec4cd2949488646986db24fa1a84a5885af244152c607d932a92e325c4a584295852a19baa5ac2f3006d528608688f4977b0b1412647318e62280c29f8bcc8e6314e42988a048e571cac39886e706b22ef29f1c06927c55096370870111123f446b453538b322f427d2c1d7281d2d561af8b549d370ca474d832497a312bc2f5498f9e7e3e544c78fa4941350945048bd1181d3e7e0cf858a9d370afc0ef837498233e7c3948f7e931f18b474d48d3817230441a986db24fa4d4ca4c92a711a640eca55497184b609546c848d3a54e02b404e938929424854a5a810d132a263c4b888d329730d6475c54b5a0764a9aa50c4c70b5a03a40ce81d70b0d30461a986db13b6168c8b549db8cba30424e8c9b913b614c44e853118dfa134417986ce9823196c36d8353182216b48b54bb78b5a3f2c01b813709f12ec65f38bb1176d3ee60e081e51fa9304614a866906a61b6c35086a30e4a163c2d49311037a0a743108bad182139362d88f6e9823393433e8c11293a3932608d4a116362ce4593949316192f76a5a8bdd18213936a5b8e4d1f763ee42348b1ca6231b6c1a986a10e4a16a414a82690d1a0284a5c4c298e624c4461185b3185152e6a5c8564982f2f8c1e68c16a9772e4c5d083cd175552e679691cca0b31bf482c54b7963a2ca41e68b0e895b1c1c59984ad16514a4e05c93509753055c1914b91a526159250dca1b17222ea42978bb69437286c29a8531171952d65f18c170a5e30b25eec5350a622f725c0d1dd296a1b9c5c054b586b21cb2a50c35920dd2dde3f6883316ee258c7e48b7096ef3f245bb4bb1976252825d9cbc1177e2eac5d984ad20ad52ce1ac8346a9633cac9d78da4a95f017c09f4f1986be2d3274dcf191b823cfc7ca8f9d007e4ebc74d543782b64a425d8cbb10b662eda5b7cb7516d62dbc5b1943716f552b608a81170d9d52ae06a80e503f952a604781ed012147360f691cca94f07541ba54a58b4616121e1c4cf0785528ea1892a90b461182811c2eb0476408a14ac3530db61a843518294a9432e7c5d88ba9286e2e42a4fc7111f0d524e2579492a93b2bdc5778af515e22bcc2d99436a93729c411d8c28a93316a4943549780de03741ba8322a92b13542c354238e06437ca11547f86be2b6a605d47f1ede302aa49c3cd0a5e3eea7b7cf6f1ae54e86056829898174e8460549e7a076279aa48c9f10a822c0aa47c52723e61482487c10d121d35962138d64a91b0d04191548ba83e1c02a44c6c10e49521e32b8b18a90b171c72a43bd8e920ef2a41c5a9255151460f88d4e850351441405481a7821cb2a3fd47f0b2616545f6547f9812166c5fa547d87a2267aa3dc3cf133d497e3a4925e8edb16c43b654798b5a13e27a5c6d31e9551de540903b13bd22a637088a8a8eb0d6c29f8f74a8e7151c945547180c24692a37c7d70ff151b629f8706a8d743ac25b546981ee12e2a33c7470e7d51962eb873ca8c71d1c9c1546181ee0a9c863545f8d2e417aa2ec3d507a22f12a2dc54925155166167827c9d77058475d54578b2e2afaa2ac1390abe13e2a29c6e720d551463ec8868a89f165c2c88b1ea89b08744ee544b8f5a2172a24c23b0c65511e1f49406a88b0f44580544381fe024aa20c057027d2f4629e8bd0a87f14dc583543d899e48eaa1dc6d31dfd50e6841880aa86f0f34257852f207a258a41ac843106a258aa1ac05b038150ce2d192a8a0db018483683faa86316bc954542f8b32165c588542d90e622b43984bf18b323d2a3acc75910020f6a5f3cbf117cd50ae29783cd095e138c23a8823106d50a62d88e54a4eb49d44b15027a04e1c02a13c0fb0175443e0ab910e980f008401a83fa97cf2f9c2cc859117c92f9e5f38595180d5096a128a089f8314c429a853914091ac635b86b11f815096299853717b53046608853b17a5286e50d8ba4a8471b8c5a24ed1859e0df25d6cbad161a2ce42978b26975b2eb4768853b16052eb658385351641286e29d8b88942b165c2c98bac9413286c504852f1429508608688d29063164c418541f8dc21b943718b82916f00d40118603116d507629d89eca837150458354198b5a04e40f6932b0381505e25084a3269550562cc85911625504e06680d703f9504604f809d03814b8604d92e0a81f070407d81fca81b1b6c3db540b895e4d82a04c53f0a7640ec50554078b5a04e42ae84fea7874f0c39654058b5a4fde26293f6a80306542ba534b8e8a4d2a450c67711414fe633c830297e716642c88bf2a7ef152427b4c1d983a16542c88bfa983b30742cc8bf4984b2dd45d8835b18494fd637d86090d9d4fce58a859516554fc659b8591165d4fbe2d580b507ea121a60fc6d31dd52fde60f85910b322fda60fcbfd0b2a307a9edd3db173216545d653db8b2216645cb4c1997f2))))) (q (q (q (ReplayFast.packedGroup 6 0x28f451b86d30cf62fc25c0d515152929d653a94c892370f1445b8edb184616d44f09271111622343698b81089649f433e891b0b62530c9ed8881176319ec5784b8195ee20845788aef0b32502a53acc1701ce039413780311faa5064a5549e1a4e2180436d89e10c4629ec53a871d15aa131c9e484fd09ee089c0d78bb095ab5324982951294eb45ac337826521fe04f453a41898e4a1a8433790ff027a06224f0d2711122205c1e289e106b22a1426b8eb928ed2a56a7f950894eb222c3f681c1144b065494a49e195362a645128aa1095e10cc040903b13c1297e0ea94c103f922d656a8a9520461f943b587ed116a3f245c0826529e9263e2cb8b268e570f3458645b58b6a2d1c61188b70e56120c4c78a598c42121a4c7c72b0c02188c61185b52976193c76d88b70db6028c9558457131e1c74a5486a90d1e19a452c49ab9eae26ac77e4a59932a30248e6856506823d847c98f9b1b7e109c558498f88b64aac392916b0d4e19bc997898f03823fe487a901512e23e8c7c98a751e79263e4b581d1181226b47ea81190a4640144b88a5f131d1cae32786010b6a3b6c61186db14b238dc02e951521fe19bc33e916b035249842d8872b116a1ff457e835929d138de3008fa12a0529666118ca50c0216d44ca8edb116e1b6c52c906d29c6028c7c6871d1c922fd4354868f035238dc8e6834125f62f1a7c6c1c122d6065433782651516509c57e4e3d9ef23e2c3948f8c94b3308c652864f0c0216d44ca8edb116e1b6ca8186231c7a028c02a802114b21c747248bf50d521a3c3348bbd035238dc8e683411ec225c45164e378aca07b493085d101d1296695581c122d625ac0e8866f135a49bc997826f01a607f452c935f1c6d2966802898f12e229646084fa18c46017c71e4f59a41e0d64a7b4f018146542a71ed505261d299e2cb8a669c5738ac7ac8e3d04ee3c32757c5b10bc938de1b894de9c5738ac13982791c6d38ae71582751e01392e1ac83489acb07047fc90f51f41291ea768706931b43d40e045b5984622dc2da84831db61c1c44a87fd148e16d476d845b08961c1c44a87fd29b245024c4c989021a258c4c645b58b6a00d401183c1044e540a2dacc230db616d493e916b0512540a2dac707112a1ff42da8edb148f2bfca7383828b6b549ca878c230b6a1c7460b86a90cfa246c2d881a924c116d6a938c170c9e4aac76d87071126216444587ed0c02543c61188b70db645ac3378265148e41b487f8053041201740e0819503a225ac815826f01a60a7c0fe929502be3abc19c8af70b6a165c2cc8b948b6b17942f585b50b6e3594a7d89b11f1a392c2378b86948f193c1328edb18461c1c44587ed2a1e22dc311930f0042015402f81c1032a07444b5826f01a607f494a932f11161fb4757833912e24364523552781ce1a34300866f26064c3c010826eaa4b033406c82e6aa470c948878340aa430d5c576551fa96a4d72a4ac19f29294d76266935caa3b45942c44f8981ce3e22a8cd0ff0cdd543e76d8601295340c47a1c2b5057619ba652c6012a1e540c1e086a3261e19bc0108c5b856a09ba611c5af0b5a168c38d8edb2a322fd6a898bf498130154a5446ab86fa3fbc3fc86ab194a316c3f68277068d2fd67248c172a052dd67b28e3f04f23c3a535cbd5184629ac6048bf516ea0f3411d8f42aa370b3c131509181c64242a8cd50f29fd545ea609244aa2b43fca6454ff8c02188c351927d0cde0ecc15a84611f1303541734edb83ee1d541a886db20723b6a743c0471d0d3b6e3aa83510db61c941a888b70b4607bc0f981e70aca3e2417082990eaa0b844d282691c92176c76d4f89a9fe16bc2d18f890eaa544ea718e49182d3e26a8794fe9c931a34965927c978f39247cd8f89212e11bc5e34bc99c923e6c7c4909708de2f22a88c1d902320572a87d3050c021a8c337550d83b63f52921c031248553fe3aa83510db653fc392550b876600daa84c3b325961182a7fc5af0b4622dc1a88c0f29fe540aa83c461094214a2a82c3b30c45540e93e8601296254060108035261d53fe1e0860129924c3c230802129fb039c13754fb8e521792a64c6010cde19cc3468c1787821182607c2e105392fee60b8c0497b7303c5fd83cd17b522de45b81bd29f152de41994b7299153e63aa83511b3930961df846097cf180414a4bb18a02161a5b7cbb117ce30941ad8b7b0b662dbaa7bc90f29423b4490754f58cfa19baa79c15720b24a3ca78c2c304993b9e10386fd0a3a14041b883391d8a3e6c7c08f931dce36fc7b68f3d091a03cc44e54dd894a106aa13d0491485234e1968338916f22dca6e88d30c02188c02c94e308b6509a0cdc19b03a6048aa72d25921bd2e161ab8b84a997078c2ed80e706e922de45b94dd11a61b6c300862300b2538ca7285af299553be86f94ed912a53ae3fe94d8a9974404a65866ea9d32a2c7688a42a9cf29141678a8ca9cb02ec06a8460a9c7180493e8673041252c245bd4dd11a622daa70c45f24f952ee301803508b24eba5d9d4bb1765537630094dca9bf0ce47d0cf811f421ca47d1419d833a161aa6ec8d30c460a2c14a54db8ff253661ac837ea9af1b6c8b5927ca9ab04344b888f4a4d32d6c5af853116c52e465c8926894eb18b453a4a5f94e216cc5354a5994b229c42578a5ea9a7293c2d98a4ca9a3) (ReplayFast.packedGroup 6 0x14aa4ebc707111652dc3f683711e5a28946b2898d894247324c4c339131a1bf40ab920112d6275a45ac28317cd20d614e86db23e10dce1b98edb0b461c6c0c482958c020a544ed89e086e7168c0c48edb0e5a062445b835305364cbc48d83730b52168c2c78edb07661184072926f17522eb4a0f870311160f1414e82c90536099441a8b77176520d6a0f8703112a1ff41c1949c86e73b6c2c785a30b52062441a891b116a2624a4e860306e619f438d829513c34c1435449899db6163c2d185a9031220d448d949d0672187c0ab891b0446089436d8d570b624c442d4900d200a14a248dc6010c4520d62d485a3106a22d65ee94b7230520d676d85a3031220d41d9872c906b20d40c48353116e0fec112829d059243ec86f483b9642258c59548359db616a42d1858f143652745d9472d93b649f22dad00502ea14a2144c8352291062632786db05121d4c76d88b7031225247fb900107e6302498981f103ea07a41a085b50c3a12b22dad36711be03a477494d4895b1a3c7a186a883130a240c4852d0db612b4a4c85b5036e4a7a2dacedb0b6a0a22256c289184612b436d94990e5706a4358c5c124c112b6144875309591aae9d68b1f0b2a2c42256cca517e90a261448c23116e2fc4256428983120a245ee8b4728122cea144c1890a5a308c14486ab255a2eb2355c289031214b4256929f036e12b41fb8289031214b494f813901223b6c1a083e7098e3b643008c230db6535c95586b1132a2bf4355858703ae07f4a8f80d301d6040ca60908b04a20d647708f651ef636d47998f7f1d7a025c24681650546423a355c4c71db214b435546b185123b6c25683f71846535c95581890a5a4a7c09c809106820f9c2638ed90c021b6c35592610b6217440fe80cf01a6040ca8f82510c424fac4b894c48d5725ac9778523209e5442256cbad03110a26144860113c2188a144cedb0312308c144871d0a5a53244f0932f29fe2a545fa927d07ee19f45c0928b1ede04e41a0809112e20dcca6942899db6308c36d86012992278439286a124fa29d460b950129f906263278189116e12b414483f31fed0a262568edb0512062461185b50d620f143558b468d63131c36d86b129311aae2568edb184606242da84c70512180457f86ab0c4613f49e490ff027219bc1a094e70d463d9a355caff0e0e22543fe8ed9242a1b6c1f383f7151a291476883572a3e2bb2256c289031222dc3558ff720020f1422d84ad168d1aae1448b47151a3d4c58e867b1dd6166c5944289984622dc1448bf10d551ac60db84fc8d570a2476d81890b6a1aac35884c70db64f2411390070dbe180487f866f0cfa2bf41ac948129d11ac630086db0c460f9c1fb86b11686290c57e86e706b253a43fb8fd10e5a1cbc33e85b10cde34ac132819520911ac64ca8ed9116a2a92355c2891db606242da8ed90c021b8438088950ffa3d6435586230d624f24a8c46ab85120fdc1f38edb03121b6c3708701112a1ff47ac85b51db2180435886ab24f91ac634686b08d571b8438088950ffa3d64355845d0dc21c0444a87fd1eb23b643a986b127761aa2355ced90d560d7ca8f8ada8d571b8438088891fa2222c3f6906f20aa19f42d8866f1a5609940ca834a8b6b18043a994c913c2028431194ff152a392493e93af0d1e009c92b42898c02062445b85b50c463fdc0c48c231db6278414486ab16361cac59346aba1be22543fe86ab10760d647688a39146a0f3451b483b95e62bc41e68aee8d572a0453f83cd14f90a267a982891ea62a2c57e8b271636290c1ac867b0b364ef22dac1891db622dc1e285b52002116c3558b2716622bf44b1835910761ff4a7446aba002115c22d89490ea61b84380888b1066262435886ab0d511ac634792568d57400422b89490c023d0c92b45b5878a06243a98c231db622dc652906d17ea3d4c1448a8b15fa2c9c58d8a4306b219ec2cd82cf0d550a2693888950ffa0a242da86b106b23b4451c859b146d205e139837c8d6349c444a87fd1dfe19eca638a368b6b16d4579859b15e116d65d88efe851349c444588330fda29ec5408a7f0b361ac427184c11c96170498e41898c9e308c45b8817090e16d476d891b242a180440b86232486308c36d81890e3a0a2456a80a307824aac26393c9006e13f487f9007027206bc33780910b0e1a8c77341898c02062440bc91b0b6a0f141f98b47102e2c7459d86d30cf61664775481795b22af45678a2f15661c1c2578891102e10cc04089e696eb0f9c26484fc9237193c48d4a2d8d1219ba48dc5b5184622dc5f8891b132a18042da8c231db61b6c51686232486538c4f080a307824aac26393c9006e13f427b90ff200e04e4337901d0d4645ac0d48ee70b0d28b648d89950c0216d476d88b70db60f9c1fb8afd16ea473c93e94e3014219f43518b81145a22d25c0cafd06b230a49e094e896eb265457e83f707ce0f1430086db0896028c53a88b516720d645868b1b29d212bc2cc87f910424d82516c99506b240eca8f834106e22dd245aca2d2a3e22d253ac3f714ea1c745c0491b8b6a308c45b891b17e30fcc243491b8c0216d461186db1236188c4f084c7279213dc87f82270cde45ac0d4850124c12786a7194c9182e0824a7e41898c4616d461186db0311246e76d88b7184616d44f0891b24e222543fe83591da2)) (q (ReplayFast.packedGroup 6 0x1d6e24d875aa60b03b404352f38dd608ec5fa52ef8b5613fa956c21d167d4976573821d14f143fe01f90fea4b700fc042525582160662925c69d04da19ba921d32904dd483e2b391f189424e1a8a4c20f22ad45061db83fca2634ca481542d3a1120b4a88bc63b0d9d43fe12d8082a1f70abc42d50af80760212849c01f21250d261758348a0f3026404b8e189ca3124424d8e5097c70a9c83c8be2a12700cc1fe508f892209e4a30506d900e1e1282ac3532905414e07f81d303f9413e10782bd04954126028813ea04703fc0fe501d8022005c118500d88b649027fbc59d0b86161a7efc2c504a1350e2cf8d429f4303cc9f680869f1b122c25c422f80c208ba6f5c5a50ea637aa7c1c6d526661ab49594f678dea1cf42e78f6189421182425c5bb03321ec44254f598b56121a7abcfcb09ed3d16965868d0cd922c643788b09e43117c2c24f0980c23c0277fc5cf29793bf60ea90929dd7019488b4ee9a0c2093a773c645240d3b860e6878e9db712649ce4eb5891a4e72757c0a1057a03a2753c4930756102210bc26f042e19b23cac03d0f293a6e1c783870e493a060e6814e9c970e8c21084df07b13926300866e98531a2c33749cf8b3e273a4e8cf3d05fe3e024bac0f3010d256642c8eae91a31dd404248cf8dde25044ac894f0a7e14c461488d10dea233a468c97520762342467c94112b2253c29f85310a5a1bf497785b113a24f1c4ae903b119d27464e8903b11d1261673493c129b125664ac86ef129d256e039806f12b63754467495992b230a44c28f2c9c7b0bac9b449858b620374067807300de37540fe496f8b3221ca4accc290dfa1bd44b789591d6e26124b7c6fd0dea1b7c92d835706b225ba71bc44b0cd935962d6925489cb16b409c93d4821f043c08384e491c74a944714d5785d60c12695c19521b132962d6902c985b165c298924a9853038437a80dd185a4bbc61485da985b1bd437c86fd0dde037c06e8071124225544a58f2d0aaa0de41af88eb067a4ae2614c3510d76168c9354c238dea01cc0378c11899a304260bc54727b930462e7852a981336443168db8980b4ad431a4bfb888213f25fbc55325dd2fd6175835706092fc63248bbc97cf123475a4be3854e3a9a455c0b911552f6e2d69454808b03bc0224a758e8a29d2358c59d0d612f462d19494917f0efc45f423f80d208fa17ec6d505f92f2603390ae978f0d448984bc180ce4efa5d9c62d2176050a5d8c42d008202125c2c097211d2e0636a93b096ef178c459872e89d31b5c2744b6f8daa21ca56ac59511012a562d2936a94eb1bb439e82c71e1129ae028808c94b3017c1fd4a25a4b21c0a34ac69524b917262e4938c94430aec98549e186d20d9c07449db9d0236fc0b08ec493af16cc82249b1815a414a4cac055012126263378e130c99121604e80a30909162e04f80a30b1522de0ac8328916b1b349474835815e120a07cc0f901751eaea0a93f28447168c11142958b264e52112c1e306e9088ea52858b0b9a07740744189916e0a542d68bf10c9e06241a986db293222dc76d818906a60a5441a89b11236088c11285ad0db622d44ca94971f9613f427b81390e4a1a9c3508299265e1eac0ea926e8f574d6c296812506460504287850b0f562c3c59d935b034a161c5fb8bd10e0e301451084af1b791eae4c48b0d24e2224c4f687ab02d126c62d683410272063c27f49959e5a062445b8353106a246c1118edb052a22d411285ad0db63f2c27e84f7026e04e49ad852d006e0bd430187250d9e1a9c350850d0a120a641328995034a49824cac371067226545fb8b47161e522ca67888b16fa3d145dc499593122c344f68add160e51d4577498993123e7491e8dc0931330444d8923d0e5236d241ac18906a60a5445b85ad106922d62d694110272504a41ac6db1e421c9214ac64f03120d4c45b82950b5e22d441a437381a63f7a14ac189116e0d4c1b982950db61c943538299265e3b6c45b818906a620d41a082991e5a1b6c1128091293252aca0985650e4a088c350862124fa2654a708037292a067c2d881d7038249bc08a8e9b13122eb44eb8bc8931315944c449d78aca0d045d693eb284a425c1af8b48932b118401992e5131b0704396c1d11fa90a5676d83730312168c2d4872d0e360a52396c91b29564e1c396498994122f1a1b9c8b706e616bc2438189116e0dcc31089d6916b16bc52c45b585e63f521b9c6db116e06241a98a250b6a0a640508373132a09a439288b50d42278245aca2503120d4c45b85b5053209a40f8829d04124cbc0508373132a3b6c39689db25562624310898d14d622d46028c2d17c62fec9794a6b97221b34a7948b586e222d2512c8b703120d4c2da829901420dcc4ca871b04d239248e648b586722dbc71e8a6b1f0616cc5ed45b5916a246c310818906a622dc41a8edb0b52168c0c488b706a60a6c997837304e248b439692ab0766118407284a124de057c2da8ba9144a2dbc517cb85178128967878e3f1b6a26cc4f3cf3304ae36d24ebc5af06a620d21b9c3730b5e22dc24383730c42275a45ac8b50311275e2d7818906a622dc41a4373831222dc1a98edb06e620d445a8299265e028413286db04d2526439286a124fa3cb44f08bad13ad278693e845d2399275e9558989089645044eb90590dfa2ea40ab86cd2996) (q (ReplayFast.packedGroup 6 0x348466481cd05624c62a79c3430066007c36d86d90dba496c85b841d19920ffc33186451a1253862118d10a7e703d40c78cf082a3057c5f6834300ea1b6c6ba810505c232d401f8ed305ee05440c98c9327e6051c808877529c2021407a8d1ea9c30d0c019801f0db61b7420e83ff1a1610b468f53f385ee031c05f81cb1dee34041878cca9da71b647694bed804a00ac35d86bf05c214b409892af27e6054c5f69136a55f1b641a08c74a3f703d48fd4e63826231d21a1c01f05c60b84a7092af011e398c223815306854abe62482e105c6007ca7094e702a200cc01886db0d761b0436e82db255e0ffc32b8441049a312c19494e9830253ca957d2af05c20b8c16d8c43003e5384a73815100621aec36086a3189e1244a748657049a0ca4a7bc18f030253d662594f3826230d2a74c01f29c2539c0a88c3705ee057c08286db0db2198c31294e9188a0e8c205880f2022052aa74c151004a00ac35d86c10c8a0cb420c8e82a55f0b84171801f29c2539c0a880330db61aec36086d90dba10741ff86631886107c2158c451896191495754e78db20ce461f54e1a13a534aa6fd0eb0971535e997932d053553561a0928ea9a71b641a08c3ea817016ca0554cf855a1a12a65d08d1782532600a8408a987176c69980e8a977137c2108a02a93b2dc41ab8baaa92b36a451a54838202520602a808ea82b0404049457788f215dc8f8422f87fe00d41175411804200d41ff5285898a4a12819cfcd20663f229f4c09d0142475273cc3ef1c2134ce06d80d70146027ca8e4d3182c239e2696cd3127d234b41398d32a7d309d413b8d7ea6db028c05086729afb13cc1ff4d319a6235f413c8d9ea39f00d401982f4a31b028405191cea217173c8c950c986b25204a6c5087a65e18bc3374fb98dc627e2677d0f110f9234e4698b2694b7296c0414c558a9a0ef25f7c4570cd92fb629284a50a4d296e08390870295234e1ea8b1a882732446468c8b01ea48c21c2c6bd0e32104c25680e885fb00b4050801d013a463446d413191a60bf429681250d761afc0988cef070a064c21f852691a714b49f4438599de04c429681250d761afc1c2936d0a4e104c469438599de04c429686bb0d7e0e142098526870b0bf40c58cef0262057c29686bb0e321afc9b685270a4a10dc3548a5b290630dc26f804b020e2fb4620838528ed2fb662485b10e3e1b6436e8355058e1cec8978c31090e11bc5f693eb17dd296e677852d02621afc35d8527082a1c6435484370a4a4db47dc82fd02be00f48e280850ede1e74a0890c905ee442c18782c7225e12fc38f84870dba32446428c8b18aa096426f846f14b5442e17e86bb0d820cb416281ed26cd432617e815f0db20ce47ef837b0716442c864541185fa057c643810728ee052c66d82f7235f0e2c8d751c581ea03cc671510b8ede1ddc3ce87e128ee32446428c8701ea096488550c999b63304079825921920a8c3b948d38e3e1c8408194110d761b0436c8e83072e44cc4694fb9883a33be36c91c5282912fe083814a848b080412b824482630bf40ba8173187e12fc6778cf101ea0bf40ba8173187e00f40af80850ee2420c0984cef987e10c467844bf85fa05d40b98c3f007a47140af81250db21b7426f8cef097e10745d644bf99d633c407a80850ef220bc25e8489097a12fc247848b08c6527467a4cef82ea33ac2978cf102a605d40b98c3f02be03d42f0808519ea1dbc28d909b19da3a9c67794951f7147160f882fc8ae328f459a821d1509137603091c507fd13663b5887086871aec35f852685fb0bf426c85390a7e059c26e83430ae1502610e8a80868703fc04991770db207dc1a1834118ba10fc67884b119d915c636e8b2089bb1b6417e8167187e0d0426c85390a7e1b740fb8b2089b3059c36c86dd09b2502459344d98db21b741a184df164d0d0e36c81f7068233ac61f81f506c50bf617e86d913f50bf629686db0db21b744f88ecd13ee27d426c84dd0a6a52ec4f689fd29861b842d885c113e6195c4fc90df27d60bf44458841068615c2a61c71f0e3217da88dd11b1d4d17169b681f50b8952ee38f83bc8b8b1c7c38c85c501d152de21784311a1152a684d8800a94b11ec2005495894211eca4a4de781e23a9c2348de69f731c8438f81c10b023ee2a4eccef292b1c7c36d87210dba0ecc9c384010b0250d2a41c437188551de0e5878ea8eb17ec7be5461886e33aaa2ac0f5176151261048f08a7b700bc9ed54278d2a450a512c6e5144950662eb938ca82b1b745d6540b8db61b748bf54098db214cc59c536d8d761afc0eb81d30a4917162e2936ca7e71aec35f815503ae14929f4c6bb0d7e4fa29edc71f0db61b7400e80a3090610029eac3f91885392e0258e4a97c703dc5f153c78df60cb29e0c6070cdd4efe3759448a5fb0d5c7e4837d04ca4bf281cc6dd06a640e294dd29b24d946fe01091bea6274c4c94553bd8d32375a1f9c5ab07e613da510c4a914414eee37a85d90e814ec61af86e51aae25dc86f529d879a166c33b929ca75f12a42509232a75b13346124d578476355a169d0ff04b60b4a9cac4c526d71bf40ab8526a6d31b742cf87249ae716cc6b953618e460a627abc5ad1ead03e602780f8a63b3bc42d285452627017c27b530f86be0bac1a34a2d8c0e28b25dfc68924652d4e5df835f16a5) (ReplayFast.packedGroup 6 0x2af24f1c67713c52e0e29c853f18192d4e5a9835717052dfe5bf835717752d461ac835f16a12a5e1ac8b52951f2a5c547835f154d2a5e1ac8357152d31d6289851920c12d563248fde945f2d545174c719f9a2dfa5a7c35f169d18d62fd863495b32b645678531158d31ae2e8819c98cf123c8fd4aa5954a09dc1398e0e954b382c13a8ea2953b2a7455085311549317e28f86ce98b352d494748498dfa14920cec5a3033912ae3a393ba879316bc23f4245848a3a542358e02848b11bc2328e0082a303d48d1834282670b840a8813329a653dc0a88c3f02671b64170813303160d02099c133130233ca099ce6302661b740bf90488443398c67941e58046106a0a8c1e50db20b841a0817503020ce417b815f02a20a1c110824518e231a40d38c6b21461e941a2907f18ee0c3c90c8c6e848b079436c82e10682063c0a88131050e335435e82db034e327c1a28d0118523bf20f2c151050e027411082e305b60b840da81e5255e33441e48c89095607f40d381d5048a326a255c8490bba058401f871f0e3233c407a84ab19e617dc8fd930b091a01cc67648498bba058401f848919e203d48fd84ab19e50f26668809d00de45540e994ab034e509c1e48c9a83cb057c0a881b5050e027417182db05c2334463a81a703ca326c0988cf302ee09146448c9b19a21aec360836f06ea0bdc1948727214601c489987a50d2a122442794cf19ed12ae2ee85ef19ea123c424876f104a500c255484999ea07343ce878e89571b6c36e925b176210741fc8cea82a30b840a88c5d1a06063c2558c5302623192255c6d921e905460a88d0f095603d40a88721044200fc36c82e104e2057c1a08d03014e1dfc85e90cf010e095c65f86a329ae191467b862519da124420644ab8db20b84646815104e2225c631415184421b6c36c82e104e2107435186630c4a05446318d23095633243228d110852347c7368cf0895703b401f825722464e6a0a8c6d90db6107433186a3044204cc36e82e101ea10b4218842718b20544255815f068232e46798ced295e4abc2878161191112ae36c86db0cc642dc25586451a2639b467644ab8db232fc7368cca82a3109c218842d083a1b6c36e82710ede1dc4424877d10fa118c25784ab08d20fe46838d0b1a0a127c7f880730a0e05442b38d0d038616ea62cc6251a06319c62f815f0c8a316412b90b7210a4e6a110c2210506321268bc061080132e636c8cb8923b03b448e4d0f84e2225a681c6d90682317265cc34119d532360af834119e1088664682e104e2315c65c822099af1b648fa4cb9991a315c07680950e420a6c032871f0db61b6436e82e304e2107433186a3196632e42168427092232b46578d3907f219142318483194221f424f82b10ef644ec0e1885a990b1a8c6424ccf874a2fb2646c6a31919325e47d84b88827016c36d86dd082532361438c858d7a19ba5f6c465068623ee41386299036113a110c221112d104e1d994a484431b64110434388ca3e32110c15f23e9054636d872105c644dc89d809d1eb504ce36c82e102a208840998340844305441a1822101da06d462e4221804a00ac110913702a20d0c36d8d75195200fc17182e104e200cc00f813309121b6c36e81b503fa31742ee80a719e21e1441784bd083a10b41ff8cea84430d0c36d8d75195200fc0a881111912009401580310d761b0416d827101ca3a0c0da832719d2317412580ed014e32fc3bf825705fe1efc69d4151804a00ac36086bf05c60b6c0a8819b01d1054636086bf0826048c314834305c21b640a883410db635d46548bed19e633c407a81050066007c01886dd05b60882209c11903a6009401582e10db205441a08c9b17da33cc38f86bb0e420b8c16d841303f918a61a182e10db205441a092af17da33cc012802b0e3e1aec39082e305b60584644811922aa074c64d94ab082717bc92f81c1050e33441e4c375048b0d14674415182a21b0435f819a82a3054c08286db1aea0d0c0a88025005644dc9f9848902be00cc00f86dd048a32cc6368c83007a0f2420e80850ede1de43ce882f089a12e465b846309421004658846519590f2624486db0d761b7435f83ff195a10b45d88779105e12e42328cb10942127c29542458d821afc09182e1020a1b6c1a1815105b60094015913727e6057c5f68033003e00c436e9323044308841ff84890db61b643518663079209143b7925b216e2ec42138cc30c8a3412122c6d90db6198c31284890f3a206412284130832189435e86bb27520bdc0a380c7039a072c34388a911f6109c31448fb8db22c32209c6251a1e333c91886451a2d091684f879d04ae48a4122939b21820bdc68192c319ad0f263128c971916104c5d886450ede321484f8257273508861a1803f09120414019801f00621b6c36e82db04e2107421d80850ede1dc43bc879d213e20bc25c846308021a8c32b824d0442325c6468c850c5a104a110c221198611342328ccd0942331a110c7b9007e019436e82570402088468e8d0507aa0f2447d875c9a3b11340a18d0f1a4e11942508d1ca6470d0c01f810502a20b6c012802b226e4fcc0af8033003e00c464894f30ede1e74a7d843b1a22113469084a10cae3464126809b07564c8c66454fb8912019436d86d90dba0ffc68486a30cc6348c31292311a22127c25286451a32)))) (q (q (ReplayFast.packedGroup 6 0x2026404840caa13380c24686871be6087c0e881d51a5237bc6fd80f5113934ee17f8d3aaa071264a818dfeaa0b07546fd5503893a12547048e01077226d2a80d4a30d0e37cc03481c320ee025c6f781d903b6341c6fd54ff81e653eaa7ec0f321fd53ee10f8d288d0f074c10f8686a9ef102c6fd54a58c8a0932343d4a51c1237b43438d28a94b52941078df503a207546f783451bf553ce24d8e08a99f074c6f654a581c6455aa51c1d325e95146a5181d303a207546f68def1bf61a1c6f994511139528e24e94a31c0e078497a54a3893612746ff85071c0d1a1e033868728a303d4701468783aa37ec15981d71c0e1ca424e81d11bde025c0e187910fea1a1c312932f284f0d146fa5403802237d42078625265d4fce82780991be94e7617b824aa5f703d477551a3820637da88cc6252231439615b932d04a2468c6f84ff38206455264dc48b074a113a10fd0e51bfe326c70493f31302381410f8eaf891a380a10fc0ff1fe637f47578df31936382485b939d043e20446f6907f228a05cc17b92fb280637c2872c43f21c9500e100824104aa4fce3518df6a1cb03fc87248779c12124407b8625053e039c20a88771bda019c0e593231be60af46fa93272753213c34153238396019c17f87c1217e1d843df8013048d1f06006800f0f81406e07b829f05860afc6f98df51c1e398c6f890c12036421243bc41710ed4b4e14f82b7057237cc6fd820505fe091c3d190b4a59f099434e93c0a59337b418e8dfa85ab0a8413982d4a55f314c246848f1bfe31d4703518182ba37b2169c2a104e646041695169839a07246f68def22d23ff67fe8d28a47f47ac6fc52299bf2429c6f852198a0e38128fac099055642fa8d1c2571bf20c4c6f95167876a4b228a4c1cb1bf20c4c6f651238a16381285dc6a31c1142de14f82a105460a9c6fa8df32292382284ec25504020a8c07b84a90946381c700809b091a01ac8518ea7102242f483f90bf048207340e482f71bda45a46f74ffda14637dc07b825b007e021c3b7909b1ffa37cc69c909c9ffb428c6fb80f704b600fc04387770fc21dbc84d8ffd0c4a407c84ece0909463a9c700501f9bee096c07b82a7265e0b541398df49ffb448470084a31f7638223dcc0ff25d634a4851825b007e43d21cdc3891bf1087e7578df3054603fc03589811fe638146fe83a31bf2452c7fe8df10072080412a8e03091a03dc75a839b101620446f787b920fe090417b82ff1bf6087c1c592c31be93abe64d8e09058a18fc1268021216d326e33e8c9b1bda407c6fb90bb1d5d407e85d922d1bfa126c4c08e05273a204483f80ff203e024c84e8df10042448c15b86570499448e6298df3056218b410082471bf20bfc1cb8dfb0572435e0ea88de9d5f03fc84e80ff06c637f424d806d00a637c486b8df31302024c702841d273a380c40590bd01ee430c41484b9097a09142f08e0703ae128475792c51be9435e12a8c8d0c5a204483f939a9937380c70480ff02e6074c62991231bee435c00e8c9b01ce237c895c3971bf1326e0369133227637cc64d8df4a247382424d80ff02e60d8c6fe83a32146102485e882903a6260407b94691c0a451425e82450bba17840fe8e071bae0d4425085db12d64b4a87ac0f5010d439604990bb831637e285bcffd1bf142c607b84bca147109c212841f1a5238147fd8dfca10b09cc8b348759c1e37cc10380f710ea42f4427849b00d63eec312932f264a37d416193271bf6072c6f6824f1f830c4c6fc4fbb884e126c2064f8da1ca023a3eacde51be115e615687d4818319a47048e07093a0ad41738283050a03046f88df3040215e415883bf0d0621d43df824705ee37e4a5183388af337cc70482b10d921b140728489093e12846ff864d1c0e4e3431683750d0637ec43a87290f7e2d4c17b824681834cbc70186450181102e1878df881830ad499786891c12124431282e7050a0efc6298dff0d4e1c942bc8f8d01ca118423184791bfa0e8c20f840b102242f442788290d06030425c4f8da65e1b146ff806b0d12195470484910c4a01c47c689ad1bf637bc1598097038e1a0c3fa8df90f220d0407a818b1a513e3689d926f275e4e327adc43929013a5604c923e9cdb4b0c6f74e6384aa39466f88e031c1f34e4694914b1bf1382e316849b217a1efc2058017028534e607b82b104b2349e213875a90f70954139887a9a470a8c0348231218e07fc1028271205637d268ecded1a1f146c7034901920237e2683cded25ea44aa681c1d7216133560e18cd51bf6071c0e58def1bda16040d14cd58386314c39d8e9b06e932e63878df8993f096c6f84bb39bf222660bc817d1a5210a4702470f838645cc0ba81191bde071c6fd838b259e353a03bc49b0c5a081404c82b100d22ecc20582591016204485e8df720fe226417b8077217e05d464f407780ee1c3c0829172993f54446f781c71bf6040ca288c329937326c20e922d1bfa10fc6ff8e510c5a0e8c85d8c9e9937040464d8092993f226417b914490ef0acc248841b0a36143c3128e071c0a1ca40e786871d3a213443b4c9b82f237e2646c62d0746126c207421f840609cc10f4c8986a640aa642c437136928463a386950d5128265048dd3084e3eea504c41f0846378a398ca090e623f042a0853b142127964f28c0d8cf6283a5ddc6790cee) (q (ReplayFast.packedGroup 6 0x380c40f8c5188764bd240fd4ff17623b9c6fe475b8062207c15b875a8187087c694888720221dd43d2907f083a0b7c50e8c511bee030c40f4c51823a10ec21b92f52a12380a44fc89f010d287612c8809113f001c1204887823a37b444381cd1c0e087c694814b823a37b4082850725ea052a443c11d1bda04140a7481f823a37b403382df020a207c15c82b51bf637d40e5809921a20be485f47a38f46351240fc02500561a1c896475ba9463824324824c8e6f0b7c08280310ec20ebe17b824e82a70bcc866411d823237bc0a9811d075b382416382c1284e37ea08ec1191bde054c08e8df7057237ec15a9426823b0eb46f98df9023604740188313222e093a1d6c15301a6007c1d682591cc634a44438dfe875b53fc1d68e07093a0ebca7d470f887e106a228d4ff0c5a23dc72843af875e01a408c8def012e0b7c85f90bd21b641fc2288dff0c5a050e9d5814288a30ebc08c8def012e0b7c0a980e7023a046c0198c5308a2192e20e864088a344e47758625008254021d6cefd29fe53ec1d78069023237bc04b82df217e146c6ff83ad1c150ebe0a980e701a604646f782df004a00ac05f81c9038e381c6fd9003043e3a0c1618e091a5237dc6f982590a3637fc3ad83ad8852448a0a9c1191bde1c3c6ff81530392343a0a9c02b004a1a1c22880e925d60ebc7048ff31bee12441d680eb02a637ec3258df3023237bc04b8d230e1e37fc22881191bde025c08d82df0066189420d850f20421074903843f1c0a381c6fe8e030f1634a2387c3af1c120eb401580250d0e1144074864b1be60b7c075821f25d6428c3ad8d28875f1a1c0a98dfb075e05641bc43af80560094343845101d203ac0a98dfb0c9637cc03481191bde025c08e811b05be314c39387370e761b3c70381c90cca380424a856d229a21342df43ad8056009422881531bf6192c6f9811d023600cc62983ad1bfe190421f8d2904b23a0c6fb43ad82a637ec3258df3075a1c3c70443ad8232046c08e84510056009434380e918a6192c6f983ad01d6054c6fd80691bde025c16f889f0d9e287439d8e0703921e4440f83af0cca380250ec68706f20c446fc489f8e6e0c841bc470f9cc637e48f48df688a30be40a98dfb08a237e4188870e88a312243258df300d204646f7809705be436c3c8884f103e227c7048451093e2872228c1191bde025c16f84890c9637cc0348791103e227c7008e090912025c16f80690f22207c86d884f24fa11442b68e07094a28766ff862d0d0511462448033003e114c22883ab074a118c6ff8dfd086e0ff244fc489094e12a42518dff1c0e38041d7c56d113d054e0a983af023237bc08d811d18a614743678667284d0ebe0a982f9023237bc04b82df038e192c6f98069023604741d68791103e314c70383af1c0215b41a28df50cce1b3c22983ab0a3e37fa1d7cdef0cd2509a1d6cc53075a381c24c84951bfe38043328c5e875b146c7578dfe86034bac074415382a60be6a828e0282a7382408c8def038e192c6f98069012e0b7c62894f71dfa436c8a690bf20fe213485e81532a1e37fc3168c8d1d12103c6fe841d002e0ebc1d68231048e0c0417c89951bf21d8c6948889085202043808e050e222872a87c1191bde071c28d850f1c0e38143948e9d1c0553de37c811d0236314c30386ce9dfb046c08c849d0936381c8108dfe8c973f0477e46478c8e192c367511798a61be488b4efd8062092a16fc2df053e00c412582df1dfa382415994f6a2af053c8098ea69dfb0b7c14f803122ad0b7e6f982a31bee1a1c015829f1dfa0abc6fd802501d20aa46fa82b11c1200c4629902b0cce0b7c988836e9dfb37cc1518df7055e37ec14f8efd05621a7c7045503839e1c3c1888dfaa22b10742f0848f105e42c2633d115216124060e681c9039e37b46f78dfb18ce057c4804c678082228e2f08c668f1701942f0848f2a0a216c41288a30f16118c7f885670195533e109820f0cdd23ee2488e01048a1e2c1d288faa9471244701545189220acc85f50e59bf6073c703810321c944660348df5013237ec3b790cf10b63a947038df921cb37ec0e58ded038e37bc08c868702ea0e5c0fe85c11fa9202612c89748f1754147008245091612da1cdc42709361e2c0e781cd1bf637b415c839b21ca189440450e58572109c24d90e5101354143438c5311be05dc70285e1101143963168df3063a368a3c5c4272a0a126c03582ad0132453442d879120221dbc40991190f1618b46f9932d1b4637c417b803f010e43946f694c91d011e2e04c82ad093601aca82878aa23301aca828791102644625e0c2ad04cd2e165e084088d0f53eca51841d1c065414a678dff0d0e37cc0728431085a38146fe92070a0e189431e850f1c0e38246f6950328a20ac49918b851bf6076c6f75509976237f2a51ce032946123c0eb8e06a947380ca8294a30d0e37cc0e1821f03a607440ea8d291bda37bc96d8dfb012e0abc17f913917920964a2890bb1bed541607a94faa94753ec31294cf1bfe380c3438df300d2070c07295052946106c95583b11c02026c97b8786aa0b1a1c6f982af2a09528e31294cf1bfe0394a8494a32a03481c6fe54a3a946380c3438df300d2070c0208bb12a021dbc11d879d10b6025c0068def028e07646f65509a99e10ec6ff54cfaa12533aa85c41f23b1) (ReplayFast.packedGroup 6 0x2f408e88791bd904763b7864b1bf61e740e58d3f01d6034c08e8253255e4baa325c0d3264a37c40758687061e3f1c1698df48c6f00fc07580870bd3096c8d145118a5a02f40af92f521a637e2268c259054653fc05e8687219e1efc0448a1d02be4bd4228c2f702b9103ea7f84bc875f37f4020843104b205447008779105e1dbc3ce84310a5a096405e849f2556481c6fe91151c0e146c6f692f5075e052468192da875f03240e287a51bdd0eb66f681cb1a0d0be67028429214e354c6fd83131bda4bd40e594ca85bf026c700415382fa05742828511297d050e162863f26cd04861d88c84823b01947e386371bea37c404c82ab007e41da061c30b1bf102f60618dff1d5e00940158687017a381c0a983af1c1212a407492eb081e0ebc70483ad017a381c17c81211be6030c6ff811d1bda019c16f80250056087c51090a31a5237dc8dd81431022204c83f8779143a05140444143818637fc85183af1c1202f4703840f043e34a408e8ded05be019c0a982f9075a46ec25481431bde00cc75384091c020e8c2c084611bfa11e466a440f875e38240908df3017a381c012802b043e288469482591bed0ebe70181211be60b7c0618dff0c5a428c74493a91021054e0908df3018637fc08e8ded05be0be40a98e090c5a4c8c6fd82b91bee406c7014153824237cc08e8ded05be041416382c11bf637d40e582ff101904860a981431bde048408f911682a7054c15b8df729fe04746f682c31bf6072c15e8df501321cda0a9c1431bde0484019801f004a00ac0188c530496093431d94d0817b00c405e8df302a60b0c9ce80bd1be6054c161811d1bda07340618dff028637bc090811f05be04140188c531d021e9c40982f90ec2026404d80111bea3804207862504a619ac18f86ce8603189412641539bf6030c6ff8105023a37b40a98e810f4e204c3d080bd1be6073403382df05f21d848fa940282a702f46f982f7023a030c2d881431bde04840188c7b049d02f61808df7018637fc1d78e090c5a134408e8ded039a0b7c3438451017a1f0499182f702a511461808df7018637fc1d78e090c5a134417c845089a304746f68105056a0ae46fa8dfb05fe1e8c7404451818637fc1d78e090c5a0c046fb811d1bda073416f81050d0e314c991908d1bf637e40af838911bd0ebe1808df7023a37b40e682df020a1a1c15d82f9075a1d8417b83ae860353eca7f811d1bda07340618dff05be09640a5862d1c120c041d6c099013637d43348e00860304746f682df039a37e4082908d0ec2057c97a82f705fe37ec1c5910c8297491c80e840e8287052c0a18e09004a00ac34382bb05f244b40a18e09023a37b40e28097018637fc03382df0912128c3c88e011c06204c1d590a30811052e08e8ded029637cc1808df905fe37ec17b83ad0d0e4b52180c3ad018637fc012802b0d0e0c046fb94ff09a10c06244848d06010eb61d68143829637cc08e8ded038a025c0618dff0936050c2288df68287050c0618dff029637cc316811d1bda0ad49698df482870be40a143af85fe054e91f8dfa8287030c6ff849b029637cc316811d1bda071404b806705be436c3c8907f1026054c6fb8e630285054e08e8ded029637cc1d78df905fe37ec0618dff0936071416f809700ce436c42781530c5a1a1c38543af8186192c6ff4153818637fc24d811d1bda071404b82df020a0bdc17c8760829700c40a5815329fe17a46fb4153832a052c0a98031075e13420a9c0c31bfe0474018849b1c120b140a98252829700c40a582c30816092a0a5c2f91bf618fc0a580c31bfe3824325c49b09a304746f68097038a041416f876082970bdc82794268187087c694814b0c4a030c17b811d1bda0b7c01980250056314c3878df305fe37ec6fc84d1017e07340e281451c0e37bc252838b023e04849618e831bea37dc10282590486427c3b7864b0111134608e8ded01861c3c6f98df905fe37ec10f8d2909a2052c31282f705be1a1c3ad888723d637da443c2df29fe13440a58625043e34a412c8e951bea04746f680c305fe37ec17b8d23110e025c1bd8e6c910f53fc69182d9001e3bb43ef475b85720afc6fb8df529fe096474a470f8c8a052a268c14b0c7a528c704414b9c0600cc0a5841b083a04746f695050eb6381c283870f1a524bd426880c9038a37bc21b8dfd17621de441784b908c64de412247a5808254140a884b91c02118c9bc44d180661d6c7038507023a1c3c69492f52a0a37b4082814909a2404424887751c122ec46428dfc8e1f00cc0a5870e8eb7541408e8ded039a123ca7d84d18066052c20d841d023a37b416f810509a20524846901100062342268c0330296106c08e8c508297030c17b811d1bda0b7c082803101ce035424484a5093e094c7038e011c0637cc0e6809b2a0a0bfc6fd8df9211a057c6a740c3823a37b416f810501861224252849f1c0e380470181cd013654143b040c39c0600cc061841b0c4a047416f950509a2381c2838e05043e34a4443814b25ea10c46fb87a520221d6c83f87751be602140038246910f134470385071c0a047416f814b0f4a404497a907f08621dd440f8a1d1be51346a8280330186106c31284d1023a37b416f810518a607342478761012e1f046f78df3023e191a061c11d110e40443ba821f1a52030c6f9875b1bee))) (q (ReplayFast.packedGroup 6 0x484a0a8c1cb0735030e03b94ff043e34a4061829f058a0af47048df51c0612440a88dff084e0a3c6f8887502a618943414153843e34a403b94ff01860a7c1628e09057a37d470181511bfe109c1478df10592124404c86871bf20be40c789cd0d5217d40fe415182a2380c06182c51c12039c03b94ff043e34a477386451bfa4aac40f8e0082a3030c1628e0900ee380c15e8df501320b0c6fd829f01b253fc10f8d29083a0a3c6f8815302a2094c6ff4151883a1244a7f821f1a5208ac3128d5302a2081c038821f1a5202f401c8041006e37f41f1822c845708c4115415380ee030c14f82bd1bea380c04c82531bfe09140a94253843e34a4322878b029a381a0a9cdfd043e34a403b8df929fe030c1628e09057a37d420e828f1be2380c2488065080a0e8c22481531aa60c4c6f6839304a5054e10f8d2900ca02f43438c530c4a18ec43f8153217a094c6f6428f807e096c04387770fc20b52122c21f1a52096c6f88207259905468a48eea8187030c701414382a237e2061c077043e34a40618dff091a050c312863f1c120a9c118822b04b637c443a8682845753fc10f8d290be600e40048041007e21fc6fe8df11022188410387e1222208aa118c21f1a521dbc84d8fba8287030c6ff80770592087c6948687264a37c401f825b0be61ddc3f0901f049a1c3c9b340c38e16191434384a726cd01de6fb8077018637cc15b86450c95030e7018df700ee01cc3438231018612442458e091c020aec05180e8818737dc85d8df7048a030c6fa82a91c06541410f8d2900ca050c0618df5040a37e46fb82450192439415c83890d460b9c70482710af108c60618df50552087c6948df91c0654146fb8077048a019424484a5094e381c704814302a3540c0e68dec8287026470a40c3843e34a40a18df904ae37c46fb83970185050e70195051bee01dc03982450d0e37e40a8913b02861224252849f094e37c47038e011c12080404d939b056241fc1cc823082a337e470195051bee01dc0398245043e34a403286871bea026415490c10f7e41fc147815101d2122425290db1c0e0e66a81937d1bd90546051815112050a3e6fa80992a0a087c694806505760ae47048dfb21ca51420a8c6390c7a19d20a1ce031bee01dc039821f1a521a1c89d8d37093e37f470080c1808210b40a84077818237fc122821f1a521a1c7019505084e123403b8e01224242f441481431bea02848998df30d4612e470492f7056223ec69b82571be1050e6ff8245043e34a470180771c024484408907f0732050c6f982a91a8a0a3c3b2839b85ee32e46f641439bfe091410f8d291c0601dc70091211016206c0608687028644cc704809f055a39bc6f781970ec90e6613280771c0237fc70180c10d0e0e646f9862f028619d21ccc245043e34a4890880b2186081415487650d4637e470490e517820ae4884428f891a087c694950500ca37e41c48dfb21ca0bfc8fa87bf1a8901de0608687014644cc6f98e031bfe087c69486a31c120ac447d82571be201dc17087f3205d01de10f8d290d46382470182b111f6095c6f886a718a6030c03b8725051e39241144077843e34a415888fb04ae37c40618df50736381c6fc848d084e541412286870aee37f41d1923100ee057c97a85ed03f9030e15a93b8818337fc122821f1a52314c24483990e461e8c46886a31c12380c4808df30c5e535c44386430cae193c6288e010942381c1cd8df50182030c3674c51843e34a42139505224242f44148343097237f423185ad07f124061388489043e34a415888fb04ae37c41418df5040a15e247dc21f1a52541469348d185c21e8a443d04f20e60a6a3d1d12b1f110e6662987a307323e223d1c271048a122462986a31c121a9c3928285051e37d46f882030af10e661cc8df88be7109c87a42459c0644ac3518e090f4637cc3168dff0c4a09149558e01092e026c03982b1043e34a4032868718a6541444382b522760b9c2528283050a1a9c7038df10e4a095c01f889f1c0a17cc83b815f11bd17ce0e68ded0be64e2a44fc4310bc247e487a48878d4638243d18df30c5a37fc3128245255619c240fc497085a333a122c41d0f4637cc89586a31c120ac43438073087610dc7018dfd103e44ec1228df51c0e02643c542458d0e01cc89d821f1a52010470195050f4637cc2488245014603a428d82b925ea446404242459c061244a82821f1a521a1c700824511f60e942ee844f103a07f4867815f1761207e252849f1c0e380404d878b886e37f421d8e05083a087c69489010f15203688d80868f47380c312932f1bea1a1c3518e09056e4d9c3d18dff043e34a4317839b1c0e128433947a3856e192a3add06104991cde246841f232d11466ff8df308a237c439b8e091a7253ea228c2a300d654142448e0f1c12128c2548e011c0e026c1d590a3213202f434381cd1bda087c6948ea71022204c83f87790112227c0af84508e6f0b2484e8ffc8e1f0b2470484a31c0212a470390a30756026c03595050912081c1078df11bea0a8484c9169039a073c964464b8c96129c385d4cf2949192e081868726cd053634384a5029a0adc0819366829b141c2528c531bee146c63a8ded25ea207c3b7879d0299094ea8282c3057a0b146fd8df51c12072c04c9450829b093c12682f7058605340e58dfa823b) (q (ReplayFast.packedGroup 6 0x37bc38987c2823b01dc10f8d2904b2468a009c0772346047410f8d290026096c12c828f1be2081c6f9401380ee03ac10f8d2900ca030c6f68dfb039608c485f87bf0f4208ac6f982ff0562004c9ba4247840e01dc069824a845704740618ded1bf6072c10f8d2900ca01dc075823110b61dbc1238dfd01a637941158df0846304746fd80c31bda01dc06980cf017a026404d800f1bea38041188df104123c246fe828f048e1dbc84f82b11bca37ca158c2ff04810a3e03b80d3043e34a412c824b1be5091e03b821f1a52094c9754231823a030c6f68dfb043e34a412d82311be60bfc4794231a7e604766fd811d1be608c41238dfd017a02646fa820f0136380403b80cf1e1237c400682f7018637b40a18df704561dbc3ce9374845701dc06a822a848f01dc8d18231012e37bc04d8e01013237d403b92eb051e426c107807701a64cbca528246851f087c694842d00ee03546298825265e37e431d86fb06161b3ca34858308c63092118c0c31bda072c03b80eb01a6087c694806510b642fc3b790bd048a050c1188df71bfa094c12d8df1271e4c94123cdff0c4a1cda122d2eb00ed08c60618ded0396087c694806500ee03ac42d876f01aa033c06680bd18a6050c6fb8df906160c540a88df104571ee47738dfe82a3081c8b34143820601da08ec2f7018637b46fd81cb00ee03ac06a821f1a52019408e93cb1dee09646f88df71c06050c42d90bf17921dbc3df800500262ec404282471bfa109c31292071bfd050e03b8e03018637b4075821f1a5202640068df5028e34dc8088dfd0eea2ec208ec21f1a5201dc0618ded25ea057c11983231bf6072c07580bd0d0e1bf444e9323065a37bc31286cd1faa07cc2d1811d0a0e4d642a98340823b087c6948077020637dc12c92eb018603ac6ff9291084e054c2c082de818701dc081811d1bfe143c702821f1a5201dc061843125d5030e08e8dff0a36381c2878e05043e34a46fb80c31be601dc07584d11052380c24785e10979047608e876f2136050c6fb80c31be60a8c10f8d2904b2427c05e8e03091a102400b824105ee45cc6fc4143843e34a42138e02823b087c6948df7018637cc12c807701d602f4343811d02ba057c5d98088823b087c6948df7018637cc12c807701d6033c06680bd18a60bdc37e811d1c0e14542858e05085218dc04380891be20104118900722ce37f208ec2a3043e34a412c807709324bac85185f3143a002490987c4818702f434380c31f820572061c07701a6314c0ab80c31bfe145c28f937e8187055c0af8df700ee03ac069821f1a52030c3b790ff0fa9030e0ab815f1bee01dc07580d3043e34a484d8df9113237946f8825b21fe0474312840d093618fc704407782a237fc1478077094a050c70340779c0605446ff8073043e34a403b80c31be60964a7f8687048a37ec96f8df504561894860909f0ede0ac42878e050a2246f2158c68702a237fc03982451bf64b7c6fa822b051e37b40e28def013e4b3c074422b851e380c0a88dff043e34a403b80c31be60964a7f822b1bda073470385071c0a4bd42188089240e0eba115ce03045605446ff80c31be601dc10f8d290a1e146c7028e07086217842688829081d09161478151048a37fa147ce03045605446ff807300ee030c6f982a3043e34a412c94ff017a1a1c1588df5051e37f4020842d04a63bac3b7809b001e427c7008241093e0bdc96f8dfb05fe37e48b98dec851f0ac46fa80a11c0608ac0a88dff00e601dc0618df30546087c69494ff00ca1a1c1d8828f217e026c700849f25be03a46fd82c110ee05446ff809b1c02127c903428f856237d40508e0302a237fc03980770d0e0a3c15d841b25be03a46fd82c110ed0aee10f8d2900ca01dca7f80c31be60a8c0a88dff093e380412c84a51c0e4c643ed82d906f60ac46fa8687057637ec15e872724dd0af603b80c31be60a8ca7f821f1a52019411581511bfe127c700809b0f221fd425386851c110aee03b80c31be60a8ca7f821f1a52019411581511bfe127c700809b0f22214412c84a51c0e4c643ed8e03094e382416c837b0e523a742de8df91c0a17740c794aa8563380c11581511bfe01dc0618df30546087c694825929fe019434380991d2a4c9c85f8625109e433c1298dfd07620a3c9c8841b1c12039c5f1868506f60d648d58dfa851f087c6948077018637cc12c8e03219e094c6fe81511bfe107421a84d084a7010421690f4848b072c0e78d1c846302f4343815f02ba0c346fc422b9c0608ac7038077018637cc15194ff043e34a412c824504620eb46fd81511bfe01cc248848b1c1238040519002846308c40a885071bfd09160a88dff0a3608c6703822b891e380a0cbc2f7017a1a1c0af814523010546701840500ee030c6f982a3043e34a412c94ff0d0e34e42288427091a38240a88df501420b04074806f1bda08c445c815282a3030c6f9821f1a5201dc12c848d084e34e4704840508a205446fd82c7045608c46f69203013e028c6f78e0103920eac703850b09a220740cb84528463314c0e28def0d4206a4463422b818637cc04c848d043e34a4213807705460964a7f815380ca46ea0a8c0c31be6081404c848d043e34a4213807705460964a7f80652376123410f8d29084e01dc0618df3054609640a882410f8a427c3b788090012) (ReplayFast.packedGroup 6 0x10c46e7420f841e3ed243fd3b31f2121de3a9937085870b0c12848758b320f54298929a90a71b4c440933310c61ab49ab48518ade112c1e4484fa1d21c1a1dbc549076e418a3acc5fb0bfa1d62228c74b08a1207e3758d56902310ec4da47f583e627822e9c5d327191f6e2d68e108fab08ec13047c586a64aa23e1c4c709c91f066d487fb21dd100e1a984028f73166c9c047a58bf64efa3d1c6f524bd1e5636a85fb0cee40249ab478d8bf64d5a158c6dd05611e2e29a929c841f083c7df4773a792469210fc34f0eaa087a3b2c3f907fe016c80047378316024a389c22308ba31ac074470f8daa1b5c5e7470b8cba062236fc5ab09ed1a1e27984a68ceb017c6be4495892a2a94706464b820607f2324d1cf0775191e2938111291d0c9e378904d06624d046eb83650caa142c193832305e22ef2321c491215518ee193832905861d6a31cc5492099092e2fd824a88a311443a043b7898a4a2c27b805f07fa00cc1db83b10a42149c0f0817102ba214c7454637a07e0c12317c6e521c517d617588828bdb173c2f4c4cd24f512e624684b88b7b011c1ec906d0151160e2fc86ad269a19ba2bcc0c90d92403228fc53f24e114661998557267114468b8867289b32784255869489a318fc7ef44518e960e7c510873e881f103c2288a5c894f017c8ff83fe892b02945528ea104f23aca244c0a504ea26aa229c3d51605114652a840f079a295a207ca5314a910363458dd6881746643a044079fe211221fac35706be2e4a1f1c1090f290ebe24a92e6875b17cc24690f68737017487343999aae13649df431f8e9a418a18cc34f26d10c562aa878c86031a2c17cc6f528cd0b7e339829b09464e2216ac03504de0b0447f42d388b6479a029c05301210a061408614857b078c4d742bb8ea63f62158c75325610a3e5968a3b150636a459742538d1e475a125c3d50675091e1fa8406848b091c8a18245048f1b8459942458d221b8c60d86e30b8e270c4e286df24bd090e05184a1261109067618e7f02c236f211fc1dd1fa908c64ed82311cbe059c6af423182ca058c6a3422b977a19ba10fc2e1073d083e504842d1bb9065e93e91410cd9054626283f2829b152c94541478216441a0a1d0d906be065494088a8823b0d6c76840c988b619ca062c0371f96030e1f288ba817b1b0c1924077891e073c42d4013858e4c32007d3d705cd00360289208800f016c780400588ae48ca001c00300ee040c85b8df68007030c03b80eb043e34a40018eaf1bfe003400292eb091e12440038e071c1237cc28383ad1bf246bc6fd4005801e37dc10f8d2904b237cc0078df70006087c6948005193d003e00194a32175003603b810300060bdc0068df3048a123c7038eaf1bfe03240618ded00ee03ac10f8d291bee09643e1850725e9003603b92eb000f3abc6ff821f1a52123c2488e071c1219240a64005840e01dc069824d271e18fca798dfe8007004c0038df30006102c03b821f1a5241d42f48df08007001c6f980130006057c6fc830f2329000e001824b0eee1f843b7909b0026001c6f981431bee001418c831f001a37fc0078df1017a37d4107902b19120a7205ec07701d60b52007c07725d6034c06780cd017a314c10381511bfa0c0439b400d80ee4bac0618ded039a381c10f8d2918a605342898646800b01dc00180c31bda07146f78013000e37cc0a18df701d6034c10f8d290d0e00146fa82d3245100160f992c28007004c0038df30006030c6f6807701d6087c694806520ee001401f8bc91be20bdc1234003818637b403b80eb01a6087c69480bd0d0e314c04d8097018a000c0068e011bde020c3b78fd50f3a15ec0a38e9b2351001e0098df90716087c6948687000e37c4100807701d6034c009811d04621dbc84f824105ee003c0a18df705a637d412180c31bda08ac961823f038a37ba007c0071be2080408e82310ede427c1208df9002601dc075821f1a5201940cb885b0716003a118c0071be2080410f8d29007e047400980c31bda01dc07580d518a6020c04392f5083a37e4975810304a617cc6fb8dfd1bfe0a3c1d892070a061894320939f25a21f02003c11d00ee033c10f8d29017a08c497582b10ede094c6fe80070f8a41fc40982bb0132026c6fa94491c010aee10f8d2900ee030c6f692eb25ea03ac9be8e070a0e37fc21391b90be5001e08e80770186087c694823125d60ac43b782531bfa018400380131bf20e2c97a815f04820bdc8864007843e34a41298dfd00ee033c06680bd03fe001c01b85f3076237fa158c013043e34a40618ded046237e41c5811d00ee03ac0328c53213e003c42d8197038a073483e8def1c0e37d492881ab236a5302007c099012e003c6fa8def0e260902118c11d00ee03ac0a18df705620dec3b9811d00ee03ac10f8d290106092c00182308563050c6fb811d0026030c6f6807701a6087c6948687045608c40e68e0725d6092c3bc882f056237fc69c919b1c110ac603b80c31bda4bac0e68e07038a37bc08e80cf019a087c69480bd18a6144c14782b10f4a37f2158c061076200dc28c9006851f01dc0618ded25d60734703821f1a5210c490c424b80ee030c6f692eb039a381c075821f1a5202248518431243237fa118c1431bee030c6f6821f27c634a2115c0c31bda01dc075821f1a52026404b80c51bea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9406f80dd04b2095c3f98cd71a95043606788e30816037c06e807119963bec46f892d1e61033e4a588e30816037c06e865f121e3a5c46f80cf0fe6096412d8e9e819f037c20588e301ba197c4878e9711be01c4037806d019e35746ad82551ab1033e06f840b11c6037432f890f1d2e237c0da81a51296249c039807100da018c0678d8f1b2e35b46978e9f05a20b3404b81c522be1dec42d848d1e5d033e06f840b11c6037432f890f1d2e237c06781b5034a0094036849504aa35bc08682f705fe353c6d3410d8216071403680731b56238c086814f22ae1e7c3d38d892186204c7448db30cd234b41028d9e892b037c20588e301ba197c4878e9711be00940d28495124e01cc0368d871afe35ac16882cd012e07140858661067e0bdc3b0848d1b15243e4a588e30816037c06e806f00da396c4e894d311be243c12a93e693a3059c0b282571cb126e60b381651cb9243e037806d27c9197e01384950036197c11644958816037406781fd092a102c012905506811fce4a588e300e21fcc0b28f0d04ae3cc23f9c07100de3a8c12b8ea8892b033c48780df05ce252c037806d004e1fcc4dc81bb04de34b47158165092926e62d4802508164aa41a0494b9296102c33094208cbf197c4a54997a13e1dbc4044993891a102213dc27b22f5252e2058341004924164cb865713b1238e47189050cc2528240bc357102e3f22471c0250dfe0d04205c40b004a0ccc4a788e30dc63cb4205807300de375452985b103e22504616893491c7238c4a5492d80e201b412d82551b35238e32b8f2c8817102c79648cb9ca2252a43ac0bf010911b633b88748817457401242318cee17ec98b40259e5a102c012823108da239c46c88cb0b4a15643f48e99257e39e446b83c511c62392465c025046211b446c8f2d0abb151c5bf446d88da08c449a446d9e5a157409c8e0e8463102c4a78025119608c40f88940846300944658f2d0a62165c039806f0aaa375470785b1024a3fb2012cf2d00de01b4012801b02be11b426b823088db057c796806f00da009400d846d046304fc118854d279d11b62368f2d0a8e4f7a236c40b129e249c496815f1e5a037c06e80cf00e201bc0fe855913260bdc1bb846d13a23b12236c0df01ba264c17b837700da249c038846d02ca36d417f8d909327525c490492d82be01c4037806d004a006c09f89b904621b842968701241622544ae87fd24a60c8a443c07300e201bc44392908ac313cca57440b8816525c7fa85530ac2102ca4b87450a3250822b0c10d0ac224b247ace631e25158620594971fea15849e7440b924e037c06e866108160ddc736865511ea0d6c90a48f5821a01c44c992b911e939b6330930088173fd43a286ed01ba39b42b1832b0b62102a736c66128424f3c3a286ed1fea03742f7840a9cc718b478d4e5f8ea61aa2728c07300e2181c34c91849c47268c364927a9c2b096c6cd4e1180be50d2707c06d00de064a706c66d0ce60b049214d579e061c4478644ab86da12aa26cc4d913c20be24bbc3571aae25dc9984e0b8a622a02704c46910f9381e028808e9c0b027c7a74e03893e4eb2139c2731c512e161a9829c8023532c0088b849c03025404d8e228afb15f42508c249bff122c23484b721d602aa269c4d509a600da6fec49109790aa60eb85f6840b081415482669bf71834135866e9a6334c46da4dad814236b26fcc09722f137de01f82571d8d37d636e91de98b331647ff4df38a6a14c45574df1948a37be10e8a8c9bdb01542004de58e7e28843a04bffa026463a5f1c099054242fa568cbe3227a3a9a140c679059e08741404abb95762ffc33d8ad0957719e433b8aba9bb7128c9c34dd188b648ca1f9c3f30d924a2231bc63706fd35f66be8d459a8a50fc5904d7d93da27d429789f09aa30d5c8f792f29a8b14f42998b0282a315240a84c5388962efa3f5c3570fd631ea3ddc6f50762314c20d44f7808a42cc3dd4135898a05342a58a53026a0ec427b4d3f8dc62cba69cc5311d2134de07f91529a5352d401b860d1d15214e33b885298a34ffc6284d278b665092691c52d25161cc268ec7230e3a343e2fb85b11309341e25184609a070dd415c929899ab0a8c07b945504b24fb2667c265278132e61348670993f1b2c8704c8d84ca28b262cd4dd0721036606c94b518b1322603086212315316637e90a118b13216076934298f70d5c1a4463b8d9618ea63ac5c110ed0abe33586ce85570abc1558f2696ff233c9ee4b5196a22dfa62fc68b2215314e2eb92ec82770d7c8224135826a04ec01b47b98cee1ee218ac6f9062931462cb93a298371b749424c0f892251a24d8c35113611cae2d4872a97c7124c82e4bcf88ca326a18cc75506312f26246950a848b17741224bc18e8e493a5d9c28b208d2ec60808f8c801b061c00646098c12492a5c9c0ed215d2a96170916c94af00ec9824a5582e6414a529c54b272928260b18ee093b71bd4a0c49c5812a41e2481c4c52639027604e93da834707640d146b98dae1ae2111c4cd044524063a692f091ff165ca1548fb8b5a49fa11ec52d04791e0e150878291e70d3c60748d18bba515a463c2f127e913c6278878e91730174825489d84ea42e244cc05b076611ec1fe48878d8a3542107c20f141210a421284211ba1083e1078887085e10ac6ed48879f66) (ReplayFast.packedGroup 6 0x2d7c2c88b5c8c5f1d1c4b0895f1a8606a46fa424792b6057c3a382952072269c31789c3048e19e4558853f155d270e4e186791532486c55849c3971e486c5ef462f934e18bc58649a7852a1d1c81c89a70e8e2c2433c8a9915222ac4557868b27060d5475c49a7934e2c3429f8b06934f307c58644b38966033a123cbdf24ca2f62091c123048e00da2ebc5d701d126262b68ad092db1d2c1c6893489ff16b494f84f909fe132c264872d1c220ff24b0cb070b222c124afcb070b322c024aed03b0529077e0ef852a92b72a5414a49599fba2c2a4aac279144d13664ed84d8929f08746d482cf129721a43e58fc48037006c6d6494180363812269c01b09a504d600d81349273006c69448b9803622e249ac01b1bc9036600d80d88e27006c389445180361142288c01b0a21090e00d824284a7006c12944d980361362003c01b000d24c600d8f088027006c00940c580360312496c01b14210e1600d8384924f006c82f492180365342487c01b24c5241600d94c28b8b006c2e248fb80363d5a475c01b13c11a5600d869491d3006c51048e780364732111c01b0445239600d8f0091c7006ca8f48dd80362eda46cc01b2969235e00d945e919f006c47d461980361862465c01b2275230e00d930a9157006c96f488780363a0a433c01b226d1fd600d912e8fe7006c92b47d58036400a3d3c01b205d03a600d80e8806f006c01b47a380363f2a17cc35505f11d96305943c8ec70f5450042d38d16116c16989a3042e1b0c3acc2bf17811ce600d83510b461d1c4c187250d76174c3fa8bc08e1f006c37b925e8b87006c4af85c30f450a5611e8294828b1a2c2e180df028a458436286f718524b0c7fb46df86a2168c81a459fa66e1abc999433b8b360f5423686ad0d5e25b419d440b8f7249b21aec53906b90a5658182950db2102c3a3870f1fd62c24582859314fa195433c8b0b1102218ca4a429596062c14205859f0b7e1c3c5d68b09052a19e453e4295961a164c2618295113622041e2883f111a415c585942910a1197e1a980b91156070422594008bfb2efc33145e58c0e26222dfc68b2285167e205855d8e8e3fac099933488cf0d442d790348817102c23386ed0db21d1c3458bc12696033c7a684b288cf119c58044b3857e085c195913088cf2c0c2058b0907aa166c376868b07ca2f049a581e3019e0afc1b784b308ce2c12259c3d50cee4f44585446789864d2c2d8885f10ce20fc41c856f12c6112c29682171fea0ccc82a8d7c819f479c0678c288817198c1f2c01b1caa26bc0f186910de61d1c3038bbf145a4ebc7f892df13120b8c35443a98a62307a1aec7b923050cae3628c250afa47b2183c6e321c50bfe3b29028847b1d1c62f42378036134c7908036828b16742e186c90d86161433280de8253038436741279db2038600d917081bf170c96340dd87aa2e22067c60b1ec101f61f286de80e70e3486b4025803602e420182db05c616bc0e08e0508ae4a4a00dc02503ee033c00d40719b2a18b46e7406f87460f6200dc01b11d5018e33b8ad480531d5481c401b9e5a01bc031802905fe233c00d858f1282107419e88e7182e01c446c88dd047a16bc46b807311d216cc37091352876119c8134073881a0092031c02905fe233c4a0802502be0cf460b8071129e24d403193410b6230b437188ca80c7038406e85db00c501c62d1801a80530bfc467801b0e3e163c38d894125ba16bc2d18073129e03840148461182e24d4490893100e224e2039c02501c2037403193a50bb501c62988fcd1116224c419885912c639142f5406f83de009200dc01b05fe1572036c2551875009e6cc8d8b04aa36ba00dc02503de0bfc4a0841d0036253c01388d911d201b42d885b300fa256c46e84cd081501b63708c2c804f24d417f8941129e006c039806f004e25543708c2d0b6216cc03e806d12c1018e012807300e201bc031407d804a01cc038806f0b62018e44386fd25220e2c39c402785fe25042cb894f0a7e1b4c00d86e51f9a30b444588911112224c41987c90fc621642f5848f004e0bac11b80df00c601f206fc145039e25fa031c8c3083a018c2618e8f12c61d8c0938129120a0ea42fe87590966425203ec8c3091e16c4039806f00c6271c2df84cd109a14ac8a686f900fa03dc3ea89d8804f0d7c013406d899a233c295402785fe25044a7853f0b663f3444487e30b62037c06e801b05ee0de4372806d05d60c1c0138d31034a4ff4930835c804f0bdc9a480248037253c01281ef06a20bfc00d838b065625042988597004a1d2c37a8026892b3f4c2f2432b804a1d2c038806f0656257437b948906590cae4a088d90a7e3f344498859004a1d2c37a8c230e82269c2d892a0803700943a581ef128201cc03793a5003623644ae853f1f9a224c42c86f51846269c2c885e50b6214ac3a086bf1d35006e4a085310b2e00943a5807100da233c00d8971071a009e383874112b2224a00dc01b004e0cac113435d80e601c49d8835f13861be47eb423785d608dc1ae8304881701cc037852b0df24ec4472432b804a0d3c00d8027246a1c9217fc1f70049033e19585b117ee3cb2012c025081643b406742d18b3a4a1a166c59f252d033e32f80ce821b3aec73b40cf819e238c205802501be0374036810d29a636344968d4b1b61043608688e30816)) (q (ReplayFast.packedGroup 6 0x1756364860b07fa13f20cec5d5033939be8f0873c8be700fc2f94e6d8bf2499a731c2530cdd30065dd8c0085ab038416a8036844b480411285869cbb1ab47004e5b888240a2259c7470d161bd411e84b29c0b1d1c34584b389661cf24bfc2eb06ae25fa38bc6770e2d2d3e7028359169d396633b8679157120d62d7845b106a1c4a600cc010cf62b4a728c6d528e90fa61f48f589c4716c433e8e229bef12446fb4dfda55637f4722c03517d11d8e5018763140d38f65a883d1123138ae1af8359169538561ef84590791383e073924c89d317ec31892b50c29136e44284e9266e219426d4de58c160b5616a8de49c0b2ee41ab8b7c97d3182c6f94ac3958619dc33c8ab495872b0c33d8be8923352741ac8f1892274d3c48c8912981b19e46064e018daa4aca6fec41b27224aac07382169be752c4336469f8dea1a7ca3241df8d8e1b340f181de9bcb116433945cd88ba17326eac525087614aa698cd311d790a6623d866b0531373e3038c1a9b6700cc1ff4daf9dae3b3c6b34d958d121792302c6050c4535266a48d949b1f363c6c84dad82c23b026d3c06107f9367e79e81651d55366697d8eeb01da391a6cacf9327c236fa6c7cf37084e3cea6c4c66f0ce2028c0704d7f9afe46246c682591e1935fe7988e151df535be02f83fe821b35bc12c810c9adf39c40b08eb09ad70a8c6b5422f8c4208ba6b6cef31c5a09dc7934d6b81e60964041c2d92112020a001c03d0076000a43fc87f1ad6403c6de4d499a9236f42128db89a9310a46a44d6ba47a107c6db47dd81ce1f724ecd4f1065105aea25816a8e1f1b5c442886507a2184c35993368b8f171c387490f921e27622cac9ef0b2a27ca6aecb9907aa2e926adc53b26a640947e7489f891e227a5fbc703111a2fda273c8611066184c35984e69ab314d420543f59d22258c09283f481bb0f3c06e4d4fa7d2219c88e80e89a9703d40424d439502165c5424d2f86b62892696c9f10a6227d2694c265261d343e1a985af23ee298a652c021012131ae09e8137121d317e6d18fdf0d510be616486a305f20df2616c23b15f52d8612c8b6098470d4c97e45d99466087453d45d78bb2175a2cfc3cd0b3d30661238bd2867714c419d402586a6009260bc0f71bf925de3718976913b03b444e49ff89da27fa2e5c7490b95305604b8e008187132406148518b22214216fc2df0cdd2fde36a888087331bac1cc4bed89162fb245fc033117d0ede37783b6913f03d444f4643854e190a425c1c910951c4e2668712875b109c1d64489859212221f1c16707c528761518a1c97e70a8484245c58a9a1712328c6511389050e37f8142958348846f9853b15812f7e5f98c18941b0f441e78a0c97b32d4433c8a8e942f14d42a08a16979b304c2cb8c26979714ec2a089f487eb0f141fa45598ab23a62536c59714d92ede59b859716492e3e58c859b16492e3638e82969717067c3584b8385224aea5bfca3d0a6228e25b0c2a31f412d4e2ec9192952f2a5c5a94b5f83e613625aecc150a72287a5adcc150a6230aa5acd363164927465c189d08c8f16b481d86f9082a151c262864728e52d26a178b210b362c5256ec35717412b26600859b18252afe4e184cd17a2456a558c033099e523a548cb7d0a622dc2537c5312875298ea068188944f150429a8a1294432bdc2cc8af08b6b16d419648d191a22afc2c98ac8943302c4241436b86d61a5ca314a118b521d5c81649ff822e52ba4f0ca6f0b2e298a115d32f0455276646c8e8a8b971bdc1b685cb0e81274650c8531142523761f088dc92df19dc4b749c78b3a1c923adc8b50eb5270e2668c6a842f085c338405180a213f24d3c5390a6a27b22a2c9030a8a0ff474c4773898e1dca4b0d3410952375a3b9c6dd0ee51fae20a8a528a47050c586451f8a8a3e0227fc5451d310d26821918e8287147c1a887550a46050c1a4852d160e1fac09c8df509fd1fae29f89ec86930d4432f927111123f443f5835f160e275c1a48b048fd749c4445875516c22d7c3f583191bea2a445ac859917011fae5af927111123f444458b5d12c235cc5c0867d1e9a2a420a1c523175a148c3f5865f24e222247e8835f160e275c58285a324e222247e8835f160e275c582888b0fda13340a147eb8a46147c1238b6503de49a4938889310b21b845af8b5b185a4a8c2d88b5d0b46105e93084cd082e52f2291c1f70a3f2b74291865f0fd6269c5c6903b13fe14fc28f8eb7111216cc1a48b8a934f40ec4f694b9160d1fae56e85230cbe2bbc3a985ad148e14b4687452395ba1b9412382950cbe148c3f58a1b171a3adc38085b10b66222c5c587ed0b4638f493047eb934e2f349f585b10b661fac5e581950b4649824d3ca470a622c1a291c65f15de2c0c0f88a470a7227b220bc5652a2214a429184172555197e1238b0e86930d7c7e890cb208a16c432f834892cf16cc4b3465f832a273a1fac5af0cbd0c7e34d869d01d10a5614a83f516910a561ab835916c9091e14a85ad0e8e0c7c12384670dda0eda320c6d51ef90eee1dd8640863f091c14a89a70dda1b7418f8549098a276c5e08309062248ec3b286410721269e14a8247063e13145ed833689671d1c34584b31781033e15f80ce92bb1d1c4ad4247848e1d1c14a895b8dba3292317c7472071091e4ae89ed12b6091c317829492c3) (q (ReplayFast.packedGroup 6 0x181c5df84ad08ae1fca146c92d0bfa16fc76a89490ea616bc32b828d0a5a0aa438181f51116225412987fd0d520b241c18ed714f50a362fe892d0c1e1bfc0f8865704520ce44a485af1d120a34347868d0fe50a3632b841d0bba118c146854d1f363c5c79e8fa31bee36fa2fec6ff125a2a7419f8ae31522222c2d7860f151e17f45bf89bf0c0e28b45b786dd27de13146e786f9042a490c16a80e3095a04dc08f871d281d2dbe3078143179624b41b886ff0aca2dbc5ec8f8096ff1bfc56cc60f0cc52a3e30782290dfe24b454e833f15c6195c56c8e5b151d2b663f48538951f24b41b88a9111162a3c7878f810fd211045b786111ef12a763078a9d028624b457183710dfe0ce411485fd15b214ec2b88b4f1e1d17f622d85fc95b324b4571860f153a050c548888b106640ec5be8e5d1db12a76a23892d15c61bfc30786571d3e2dfc33c8bd915b2539454e4e9f8dfe24b419c8ae306e22a4472d8a8f0aaa3e0272dd0290c1e08a41b88e5b088a3e0474f8ba5a98a2912571c747266a424496c8300951f24b43078bd9151e2e945718c1e9dfb16bc05a8fbc9def16bc05a8fb69ddb09a44e542ff88b60bfa738c459006d2e9660f8fdd27e12e8e5d1859117492f4636e84c708b648e4806927b033e03844d187351c192b8e44a87fd11161fb45e8859115c6205c57a4bd1912a1ff444587ed15ee205c5724b6f96de2df69bb944f164108de2d18bd1046d24b64968b7d1a5b0d443aa8df497df090c738492d97de1d2c5be85af06a2079c0f781f3121a41ec4b6892c9523437c38387030dca2a42606ce7911712fe63aa8fe496ff183ca0f92f916fd14e669685390a7e2c825f7cb7d0eaa3f949b681f317de2fe40f3837897df2df43aa8fe526da07cc37f8c0d03ce094c5f787a69dcf263414586730cde128c6124e79806a4202711d1bf2126001a5bec60f16fa2d9465cc2e11cdd2df63aa86ff0c1e114c5b289b705c230340f987dd00263d325b2c22908a51d663ac8c2895232df4548853b0fd22d92515c6791cf1286600986190cdd15e63aa834f14310a4e8378e2311510a36127932f145502c622d85a11a6613349b9916324f6077424180b1120a094c65c42858ea61a2451686a902660a1415d41a192921d4c2d3845b143240a4241805b01620a4c14686a90af214440d082529db32a040fd8a829daf21845198da915f5397633c8e5c9433168422d90370d7e1af42c292411346077450c82529b2f35cc6cb90669d3b131c726c9a324f619f472641fb87a23a720f5c1eb03f5214e33b943b10a6197a736c4ff1cda3a2a767d2372169248630389209d8b18943314ebd84ca52ca067c23d019d2fde3698bf70d5a3df2757c53b10a53976a1d8df11f052fe607182bf1cc5284e5fc867b1595283659d8b2906762c724d3c9a72921281e5078a13079a281a3b1ca0d0ec5314633c867714fd1bae2fd86ea8b3b1d4c2ce4bed8d9219ba03ec4c900f9048e061812293cb0e945f64073857201ca11bc9e5046d26c62988c5088a7114c20684530e961bfc72e82e1134a26c4606836912593a5e4778b5e9cbb114c46d8b5e9c6f312c672825b196937be98f8d7288a7114c4e6c75505c226c44d286a903ce094a229cea9139a114c6008a45163a37bc0fb8b3b0b322a1e72e90e288a7249422944e7a1be11b65c0888a88a72734754846d08a6437c4458b491701114e23684e721be222c4308679043a114c6d48b810cae2e3a236d0df111621843708a7f150219dc0fb846c939b3aa45a08ea9150e27340fb8b171d5e2cd24e6c67b162d0e561ca89cc94bb1bfc331446d88da0f542b8861a89cf28a43ab90df11160d442d48a5d147228dc3dc859b07aa139c098872494bb2974530859b1d2d114e430861b08a651145884453a8f6114a705c3d50c352dfe71b8e0b16fd38de95b8b589c1715c410e8e0a981b0d449a4839e9457084c3374a29945228aa4f2c09f014616224f1c9e5181a278a6f0c351276d16762ce8de08b3f166c29a859e9bff03c46ff4d978cfa38da635c6f717810cae367832b0cd926760739068921f26746cb8d868c771b2463588ba8b6b068c2da43f78d9218ea1f3c3f707ce243a75dc5ad003e04f44c64eb78a2e4f1a759cdf90ef511461b286f708a13ac681d941d13e93abe2cc8f4a869b0bac1a64ea98dfe180448d870b0e8e1a2c33683b31ecd3a8e29a84e29c93040414e4cef8d1639224e6c757139a0aa40fdc1fb04a532166778c849d433dec7bf84271b691c8e391829c942f285c5e9853914153a7e6df8f1704ae096c79e8f6d0d46421a74ec53512c53a6633b8679152528a633b867914513a5e37090df21c6222c5158b810cee28a2515ca2b0cf629724f3c9e71e1d13c60e684f09d2b392493e826f01ce4e1a747cff1177d0b7e13582de94cb14cc5324e89a2ee198c22284869d0741f486282049b574aac9c886709b2f26746cb82551b5539be3458c058e8e1aa25c1c27d28de3b42528c05917051f9643987e525e5033e34587470dea033c1804a4994a22924527833b1495033e73780cf0e791bae375823b180a36a2740c255060939e610e8e0084630f541184abf849e413c1098c28882f1a2c8f3866d0d861d6220ac6f90b462afc20a84168eb31d647374225858e089273bc6d5230d39be3a3868b1cde2f02738c4a30e79) (ReplayFast.packedGroup 6 0x3ac06a80d3019a03fc7f98d911e56019401d85971e720ee438a8df91dba174c63380868ba7364401d8f2b08063cec07580cd12e21ce45c987710ef21df441785d301511ce608c8cbf02be544437e850f0a2e3cf445c81671cd51c562018f3b01d6209425b85d3982e11bc7a081211e69165e6c8803b1e563cec247840301a611a46ff8ec704e209d44b893031e4d032e42d80cb104a159c25b846308d2165a201cf3b08063cf421887148b2f3fc479c44038b2e03542e9863d01fe100a2e9c59701aa174c39c8f35240e18942878eab0e7e1db60818f2a8e7f1cfc3adc0fb1c591cfe79d8f41054e3cfc24880eb012a4ea49be47399e7610b438ac0ff1b21174e283859781fe363a288c1211e6d134e28d8f3688ab19a479344158a0e3cfa201cd911e76363c21692071e690d963a286ed2696478439f4315899a4d542aa8414833b100c5be819d0e16163c6998b49062a09c46f2845b033e2efc3318ba31ac2144426980af04da088a0cec6550cb60d9422a859713c2299c3738b49033a292c1ac8715256e133442f876d24f511560ce8f1b15220c54a638bb708aa162e3fd8da888072d2418a827105a62df20cec19d16910d9618a82710eb6100c2b8419d91ae2df41a8858f0eaa41ec7f3858b131e174c54883650339174e5be85d3125a1ce45e6498f8eaa3f9c5be8bf91c9a174a46bc58f29f1174e4c784671691165e5368a60833b1d542e9873f033a235a18acb7d062a2d246a1858f0b2e34cc2bc48d188b64a4a2cbd019267607cc0f386bd0d2a268a22acb350807165c5914315969223444c78a151a863c8405c8d0f06a6163c1468f05062a397410d840308aa2df272ece5d289d0c565be83531a1e3c1405c858f062a086c2018455890611544e18866862b1c547ee83150a7139763838fdb1cb92856468898f1a863c8405c87151eaa285422d8e8d177e0f141818bb49eab350c2ae8f4e9cbb1c5472e861a9e9f53bc59d4315899a055c18a4f219e42343c59a4f218b2e3c82269c4d31f3e00da797c36b01d13cb6329818889ab1c447b9419f833e13548064f219a1e2c8a11bc353053a0a5c059823691a31b643a68f2111a2163c3e248d1a76e2342790c3531a853c6e579859715ed0da61b493ba9e3305846424f1791b243ca687c65b1a1d3c3605c88f295b30d4c88f4849898a2b644244f09945e0a345a8473781fe1cda765c65b048d3af620e8623041e180c4da4e659eaa3ddc12c8de29cb7196c1fc4dbb8b023d82275c4eb07fd2ea604c91e2909704242b6884a94e7290c9568a8a92bf1bfc4af499586a21b6c3a58fe292bf29cc5d648e38b5a0eda1afc35f103d000e2138002919f196c38548c786b22bba429ce2b16391be60838e648007000c04245e591c6057208fc6cf200e047c498445d80d6026c24990be84ab0a8c12a8e9288b3176457c41e583ca0242222c44513290efe2a980930122034400f815c8617396c51a42f585ea1bec3038689177e1b74307845908ba00d401183bf08be0ee41d9937b119e195c5d4864d207614b4462830b012221fc580895f10a5117632b84590df6181c9b68bbf145a16b436e86ff098a231c367892105e604f498984fd1c4624c422985e504d20d4c547829d17b2117417189408bcb1bec36e8689145a384c2f291312076143ca4644598c0e4db45df8459098a1b7491c892085eb28b436e84c505ea3b2c09e81370d1228b4827860726da2efc01b83b923610bd632b860f051a1b7430384c50b5a13f484991bf0df20bd43674d719b7637042b68d709cb308a432e8209841240ac8e1822906020622509ce59142529c635a8ebd0b050fae1f5818894cb29945384f01911622244208fd11b2d3bf60778be28973107c25c4ee78f3a426c24c94c908990a6e134829a9db310c421482591ee12e0e1678b829b67007c6d94ed7a6f61182724d1771c92024a24ec2c31fbe38ba24dc49d09363e5276ac71d0e3607040e8902297f72fec27c48b79e6e126479f4051811a0d8c02843c3899e0f0c29584a10bb503660ac88b701b209322b7c8410add3ac672984809d2316cc81e8e90916f1bf445b4e9f8db21d147f54e63a606398a428c3c510a13a2630089a2840f081c11548fb840e23ea4b7c6d512dd39761e28e8c851323c494983c508960a2272dc21d14f937de34c85e49b7f0d4ca194a4fa66e1acc3204451869e1142525ca4b0b2e293a3adc60f0ae2165c6a1821d147104d626288c702691bc651d821d15051a36989868c89b71b541e884da86471bc436c875b06453166a2689de916f0bcc45b4bf181d2094c965821687e3151c1f8868c97b316b409e8e1111750fc609e83f111752ea63038e0d1fe217925d1c3ed016a3a325b7c3d116212b8e36a859b04612b660ac8938931f263c59c4a9d8c163162539ceb10a7e506a45ac1571bae0d948328ba9116a2fc49b543158dfe2eb418a8b5894cf299c5394a15942a2e8a548cb3b0b2e2ca218fc31f0cdd1e8ea54806e846f09ac11b41398b5a04e41a994070f8613941f886c909961e8c77382de951f02cc75d48fb977a4cb435448dd84a63d323acc3d1079e2e52242c6c1293100be00e802f07fe1212346c8dd11f50a36146860f0d1a02e41a984031dfa4412346c1330d4e3faa2fec353220a100a1c1c6c50d921d62146c6ff0bfa25243a9828d15b2)))) (q (q (ReplayFast.packedGroup 6 0x3ac9128e0901563cd479c8463270d005e0658e6b01a2034c06a87f51c5a03fc6c880451e7e100c85e90cf172605840b38eab1e7a143c79b80171d4e0462065c0d101a603543fa8e2d01fe364401d80451e7e03f436386cd08063cec0668cbf022a069476e81c9019603ec10588b9074208b4113860f0c4209c479a846f244a41b41ed40fb81a2034c06a87f51c5a025407f8d910076040c7958f3b008a3cfc247840312e23bcc52b8d9904f21dc415382a10efa3d047938e090cd23ce2065c1031e56034406980d50fea38b407f8d9108063cec02e805f12e23bcc79a8a5704f243c491240c78ace3cec0228f3f091e100c07580fb1c5a03fc0818d911e56031c2f080171e7a3cdc065850f1d56048c92a811b1db9048e01d8065012a1ecc3da90cf0f02453452b82cb014d046e0818f2b01fe3644201811b034a225c0b08e6a8197011400b8f371e7e3cec2f08f3d039a143c75540c7820603fc07d8e2d008a3cfc09180c70196165c79b811982323ce2091c0eb1e76100c0228f3f091e16ec426882b0979047e237946b1d0d046e07e86c70d9a034c65f827104ea047a022cf3b008a3cd409180ff1b2251543b7909b0f3a2f2479b851b1d56046c8c78f331dba51dc190412381fe011479a8f3b1b22048c79b80d501a2034c3fa8e2d08de0eea091c5070a36367a022cf3b008a124424685111e81047e9218f26808b03f479d80d1008a047c79e85070a163cdc755812301fe36445f390110bde463c76e92d703da07cc2e78a5e8247057c8e3815f01fa36440b08e6b022a158208fc04501fa14b407f8d91023e367c0b3831b211639aa08fc0451b22046e07e840301aa034406987f51c5a2e4c3b7879d02363aac8c78edd25ae07cc2e79200823703f418d811b03da47ca022c0fd0d961b1c36684031e76035406980cd197e3ccc07d8e2d01fe230c6c88f2b054a048c79e8225038e072c76e8eab0a363cdc1c98b930ede426c4c98ea707423ce46dd811f08c601121c9c1670643069473542259b2200ec04a80fd080603ac775897104164b32091cf33019a035406988c31e560a9407d8e2d01fe364401d8065012a03f420180eb0a0e142c79b8eab039600443c88eeb02c2204c4b88e6b1d4e082c08a89311e7103f63ad80ff1b22048c79e80fd1e760c8479a82251b3e12c4269422586423cd411280cd01aa03f406988c31e5603fc6c881231e7a100c79d8b93123a1dbc3bc82750ffe20bc79391471e8219a45e78f388643089406680d501fa034c4618f2b01fe3644201832108aa2472190c225019a035407e80d3118603fc6c881231e7a3cec65f8d9f02ce39ac088851d0a3614541da88b9008a3cda112c0cd01aa03f406988c31e5603fc6c8809500ca16c42018f3b01d632f4231846908e211cc2378f391e6a0ecc8f88dbb1dba08947a08491054e0c845c9876f1032216c3428683038e514a190c0ff1b22048c79e80cd197e057c6cf81671cd6017c190811101c1089623180fd1e7611a479c846f1e6a0ecc6dd8edd23e215f42bb8cbf0cd2199479386cf0e6a0892190c0d1019a017c08885e4844b32fc1a28f331d360892091c0ff01f638b479d83211e6e03f420180d501a2034c0668cbf0bde230c1c9804507763cd422081230c423ce412385db0ace2b421ddcf3b01d612e441490bd179101167958ef30be643c40224123876611042f780610c424e6433a824709d60ff44b5850b0a02048a1c9c0cd01aa03f406983211e6e03ec4618e2d1e76118c234846f1e723cd41d98393219e1cfc2f9439388c603f407d8e2d1e7611a479c846f1e6a0ecc6dd8edd0afa033406a80d306423cdc4618f2b091a01ac65f85090a161b3c7558665038a3ab47a043218a0e03f679d80d5197e3cfc07e85e11e7a005c79b843b0a1a140c1dd401781a2034c06a8f3b1e7e1fd471680ff1b2200ec0818f2b0bc23cf420183211e720e4c231846f002e3cd47a083b3054e1c547d089710e7f188439cc4411b4d1c5679d846f1e6a3cac22ac27104f209d47798f2700c229da1c9c3211e72034406980d51e761fd4716809501fe364403281031e56123c201839304ea3c9c3348f41054e190c45385b7236620b21c9c0d101a6035479d87f51c5a03fc6c8848f080603aca6f887c86433cec06880d301aa1fd4716848f07563cec234840301d6325a07ecf3f01fa3cdc07d8e2d01fe040c08c85971e71046607f8d9102063cac1908f3b091e100c0758017096e209c3be887d04ea115200bc1031e5603fc6c8809500d63cec247840301d6035406880cd197e118c23786690cca3cd479383b3270e0a8400b87d121861f4c867878926fa2e4c2f981c91d56057c0308edd0232179200bc275054201ac13392c503fe005c779893107263bf40e481cd1dba046475543219e821db404a806b1e76123c20180eb01aa034465f82c9054e305c4148827104a433c3be885b00ee37e407f85f3039a3ccc76e8d910b2e3aac01d8b931e720464054815f08c611bc0ae8f3506424eb480389308be736444b885f31de503f679f871501fa3ce43b682a7054211547a040fd9e76123c07e882710361db41538f411e7604845e78f3481fb100c79d80eb096e11a471680fd21623caa38ac0cb0eb5174e2878f3c81973cec79f848f080603ac04a85d31d56019c0e680ca8ba73cec79f848f0806) (q (ReplayFast.packedGroup 6 0x36440378f3d0236014475581270016069476e918f20221dd4066416f8236005c7034127802e10ac2188f351b22017c0474051823601bc79e8f3b002e049c21584311e6a364427684f502de0142093c06f1e7a3cec0938f370236002c28d8f3f0bc205b45024127823601bc79e8f3b09ae002c21284c505f6044409385e11e7e40540da816d211614746c88e2d11aa089401d802b027a3cd41058f3911b207b217dcf3b02363aac17d8321a02a364217dc00b17ce0b2e8088275a31e07f60d28edc824f01bc79e8f3b084a046c26b800b140a150c0b7883d17ce364208dc41d00de3cf479d84d70016005c65f84c50fd207f479b84e5027a04dc3ed836307c236445f39011107a150c2f08f3f036a075c0d28e2d1dba00ac8c78f391d56028c08d81270bc908965e4804708de1e8a0fec4370fb5046e2308f6101ca24e48c8852880df151c79d806f0a96046a037c54b1e7613cc79a81fd09ae002c00b8a0514d6364402094550ede1dc43ce880300de0f641ee8f37002a183c12385071416143c79f85b702923aaa0fec017083e10b479b800d1b21046e2798f35001611bc71693931b2210b44f64119a8aa11941d293d30ee1035e13c8c8481a31de4066cb93008b06d4716402b88520eac24990f71725002e79d802b1e6e1234035800b02be005c65f81b5034e06f47358edd021201146c88d8f01ea05840b3803d1d563cf40e980cd03fa035c0688f350746142c79f91a71e66102404b880b217a1ec485f945103320a7c7a0856d0fea128c79c40d78392142c79f40d19b22025c65f8e9b24223ccc7958345054a3c9c97d89710c422eca066c00b036a39ac0228d9102ce3cf40dd81bd197e4682022d0a9001500ae005815f22ee002c01581b51cd500ae6c8816102ce174c755400b82be32fc0688f3500163aac01580e5023636446cf81611cd613cc02283b1086a35bc80b841b0bfe52b42b0404581a23cd4005811b1b22367c75581611cd613cc0b2802b03a23b7408581d51e66075c79f811901ae03340e18e2d01e2025479b8d8f008a3ce41d984411ade296430e931b068a3c9c3348f410e8646c4159872917c21d845eb8bd30c56189c17d85690ad61ae208dc0d11e6a057c00b8362808b11a44c4402b8016034479a815f002e00ac6cf83631b2100ae0688f350232002c755815f197e471c6c881611cd600ac911864a805704641ce800b1d5632fc0af80d11e6a471c6c88161178e39aa005c1d301a23cd40af8017001605748c8801f1cd600ac2878f3d02ce364421c808c805738b40e9815f0016464473580430232057401580cd003e03c400b8f3700d6011479c8de7083a02346c7404583a6057c8c88e6b0086544476e815d0062005c08d8f33038e0d1479382b50089046e0e9815d00560ae41c688871866383c37a874917dd002e71680d11e6a04640058e6b008603c404a815f002e32fc1b18d9100ca059c79e850f0a0a142c79b8d8f1e7e22dc6f38f3901460ecc08d80731e663c5c0e782ab00c2216c6b692e2823738b473580430dfa074c0af8017197e0ad446593290946046c1c68c332286529a08dcf33039e0112005c11901a23cd4716815f002e32fc1b182150236027c05080a31dba3c9c79c8d91007603c4974800b0efe3d0485e81211e6e363c75342159b2200ec1d983b11e723cdc6c78de68237017c0398f168233034479a8e2d02be005c1b18d910076046c79e843102ce39ac08c820b917e0ec479c8de71e6d046600b815f01a23cd41b18d9102363cf40b38e6b1b3e422c37e81b700be04442188e2d007603c408c84371e6e379c79c80a311b227fc0f6c0a300be32fc094411980be38b46c8803b197e04646b783fd09da118c054877f219e295c4b88123936e303208dc01702be034479a836302363aac091850f1b1d048e716801702be034479a83631b2200ec79581231de625c48af90f121e9048e0688f3502463ce41d980610882188411483fd1e0e272a091ce2d002e057c0688f3506c6364401d8469091603ea08dc01702be034479a83631b22058473581a5036e3b740e284f31c5a364401d844102363cdc6c7848d02320fe423180fa823736440328f2b012a04846448f411de625c484741199e5638b43108ef312e20a744aa40fd8222158207dc0f129be02a2068c15f002e034420e842d01263642068ce2d02be32fc06880fd00e603ea07ec0cd08de03c4a6f8e8681f73ccc04f80a11dba0d1479340d181a236447168f2b01fa20140688d911e5638b407e90bd08de011c1e280fb0142028c7938f39090209d41d28987179237fc1ec8f370a6610ec79e40fd88de1dfc40e882910fa303c13a8f411e4e19a464d8f3881f73cac6c8846f008e0f1404a815f217a433c52b897101f639ac02e80fd17923cdc08c85170a1e4e5a08cc065197e3aac6cf81190c863d0440883a1099e14341ed860f181904660e6841481fb39ac03280330222044c7558d9f1dba07143218f4110222f2479b40fb82ce058479e8eab1792143c79b40d19c5a057c00b8093088e10fc79e84b11e6d0336248848f1e8223a479f40cb88de16f2063d1771c5902ae00b8092808b0254137866904e23d0405382b32159005e07e80d501a2034c3fa81031c5a3cac00b827104ea3c9c10a826e802f005c3bf80d101a603543fa8e2d01fe364401d80c71e76) (ReplayFast.packedGroup 6 0x327c1b8405f8006004c716405180060412021c0171eb500ae79e80091cd6002c00b8173011a015479a928d297500560b980aa80233cf40048e6b1b2200f400588a31e75003e1d98d4d1fe1003628380451e7d000e79d80f1001239ac021800b00223cf40018f350856137c74380cb0efe00543cb400380223cf479d80f1001239ac021801700060ec40068f3908d2122c05480fb0f0a1074218882f1b2212ec02a888f0bc2537479f400d80060ec40088f3d1e7600247358043001600340078f3f0bc2123c07d91fb08c636447f8805508723532007c003001a0ec400b805101460024735804300162e4c00784631fe236ec2b3802b1db9000e0088f3d1e7603c40048e6b008602940058f37084a123407d846308d23ce405183b300be15dc6dd857d23e23b7427c856700e63644015800280e70ecc02a93071bd9017e79d8f37091a3cf4212800b002e3cfc2f091fb097a36444128ee7011e3aaa008cf3b001239ac021801100e63cdc02f8ffb1e69017e246805e80e703c40048e6b0086002c21e85070a1e3cfc7558045020e1e7c3be90831d0e02a40968f3508c6135c02a91c080bf11bc20f80fa80233cec0048e6b0086002c6c88e731e6a017c007846900223ce202fcf3b001636447398f3501e2363c00685071e723cfc974877f0f4201160048e6b0016143c02f4013802600246aa8009019a016c23d83b30cba1002009c01708f64cac1a98441254e388c2a484ef14c5004622080091cd6002c008800d0a0e143c79f8eab039a1e3c808877517263fec6c840119e76004c6c880110a96471a009c0f1008a3cdc24680091cd6010c1d9800b17ce02143cc87b50ede1dc43bc909b0efa20bc204801501a23aac2858f3f00263b740e48965270a02a444b84d70ace118c1388c0707f2376c74a401387663cdc02280f1001600247358043010a1de4417848d0ede426c204801501a23aac0ec850b1e7e141403580950146005c0bb951100e6128c0748013053e01dc79940739e6e123400580091cd6010c07880850ede01ac04a8f4100e63ccc159807680e7002c0048e6b008603c40428779105e433c65f807323a23cac30e8c171d5a091c2db8a0a81a3002c5f39011091a463c2268edd1e7e449c6dd40cd9aaa4a9a008d2a71c5a03c40228f37091a005c02a808d1ff605cc79b80a30016005c755852907221284121829f0022072c50c8f32808b3cdc2128d8f1ff63cf2006c41d002e0114068800c808b107400b8f3f008a520406640458766127c07e8ff10ace15ec79d80091cd6002c24780451d5613c425a80ed020b069c7164045883a00242878045251601541fd40fd883a127c00b847b1e7638b4078848f01da3aaca40804481db02540048e6b0016005c08381cd211a0a7c4a040cd9b22034420e80091cd600f40058edd01da118c23d8f3b008a38b40788eab019a02a2076d2ab1fe2273c32783f881a3141c79e84311e7500ae0048e6b02121dbc3b887af0efa066400b81c9038e3cfc79984a10c32221c015408f82e60d8a037cedb287246da02fcee11d55015e231846907f6016c716400da9023642004ccbf00120034716801700ae017c0068e2d001206fc65f82ba80bf231405d40519eb63642015cf27113a3caa006d1291b2200ec0068f3500be002400581f1034a3b740158eab0222422c3588f3b042a0114007846308d24af479c80a323e2212409f40459e76364421885d31b1d00ae08581c5001644fc79d8d91007603b4005877b0ede4ba40548b931e72118c21883b3257a3cf2006c00d01da0112006c0090bba005c0288f3d00de00340158f3b1e6e1074246811e80df002c0478d9080a3005c0288eab00de002c047ce731e7501be0458d9080a3011c005806f101e1e0402880a91e6e118c2358f391fe2159c0478edd038a051a047cff1001232fc0d782d080df002c16540519d6a3cea007cb9301da47f2004c00f1e6a3cec0048051011e3aac037848d086e3cda047c05f0222023a037c0d11e6e01bc0e281fc81a3003c79a8437001101be0378f3d1e76002420e800b000203443b791291a963642068d09b0f3a102400a8148811f05b409f400f83fa3cec0078eab0012002c8c7808f20223cdc3ba9455087e3642007c0170116003c6c840cda46e463a037c0090aaa01ba047cbff179101be79d8009083a01bc79a8443086a3cec6c880f51e6e002c0da81a51c5a3b7401d8b930ede1dc43d7877d01524ba42318f390ac203f40828eab038a3b9c0cc920f1e7d01be0078045a2523642007c00b036a0112004c00b002e002479a800f0056364479d94550ede426c3ce8bc91e6e143c13a8eaa808b39cc716402b830e29aa007c051267a2eb479e4009801201bc0288ff90aae52ba004c00f1e6e002c79e808f1b2210a40158f3b091a03d4004881301a10026231800f1e6e01440058ea708123ce400492a7010a47f4716402b801e3cdc028800b14b20ecc79c802b0089023e02f8017011d01be0078f37001604440898eab1dba463c808832100162f9c79d400f801e014402f917f0c3a045c08a805f22fe0ec41fd8cbf295a48ec37783ea801f014402f917f07620fec0d28edd002e04fc0c1808f0b5e343c64481211e823cf40378017197e003c15a82b91e4e0d14799406f9b223bcc231800b1e5653f43bc882f228e3cea028cf3b02de))) (q (ReplayFast.packedGroup 6 0xf947dc90e281c30384496840d13fa3d3486f88891fa2222c466867d03d627d44b78d7313de15e44f940fb9d1a131c16681ad201903e633b878d10c61b5456a823d13e503b64f785990b2a05144fa404f8f2a27e2009c9fb01da27ac86f888b10c2277c027801313f103c60d7900c809f277c307892d21be222c5c086070df6013c4f785950b3627c43b98452809f013c36e8e9d13e6164450889f4809f27c40ce85930eae013c4f940ed86f627ec070d0df112a1ff4a6c89ea81bf19544fc40d1881a24b2066c7a5256a4f42065c2c526cd032636788d91dd1031e7c08f7b085236d205fc3411a9102ee7c48f448157196c2df870a814b1bf4a91408f84ae23d2046d25d146101ce6f88b4080df31644fb405f8736441202ccdb302b9015e19e804280a30d64149404f9fce3932025c4c31e010126263819f1d3a48e407040179cde1a8c00b89e90092195471789f913ba127411d800107120cda024c01713d227ec14689f70c9e27746d1833d13f2010e11d8000802f1a8c16487470086005c6eb938313ea27ec4f58355070214ec29c87e913d9005e02189f505921bdc46686a30cb6375c717801713ee27ac1aa836d06fa1fe45c089df008b276c433404386d61bdc46685cb0b92040c074402ba7ee27c200cc5b923b1005e2ee819d0c5e16444f985dd033a005c4668bd0802f27bc2ca859901be27d200ac19f08b635849498835016a038416a826d0191004e6d489dc8023196c4fb400f89860fd2006cc091b85002e0298e4880130b3c1ad93c2800710c4785400180123cd40008437000500260088f3d000610740048e6b001e364401e800d1e72002c26f81191e750046001841d001e3644000800d1e72002c21a8f3b1e6a03d4a2a8779105e0d0a001c00f1b22000c79a8011085a3cea008c0111e7e000c79a800f1b2200040058013008a40443ba808c8027000c79a800d1e72004c2328f3a8027002c00480031cd63cd479e84df001e003479c80111e7e0e946c8803d07b2200440387ff0ef20ebc5c981051db900460018f35001e364400080091cd6002c28d85070a26064c79e84fb09be10bc5014003801239ac0078d9100ca00040068f390136002c00b81211e82125c79d80f50006141c2878f3f1d56011408381cd0f3e1e84970945117521df414f82a71e663c9c795838d05ce09c41438e091c59000e00880031e76003479c80010762003c6c8800b1e7a10c40098f3f0bc22f14502903b00ad004e79d800f1b223cf4218801100020ec40068f390012002c28d851303262804a3c80568023003c6c88f3b01ea003479c800102423d0424b83b1001239ac01e800b08c6004479e8431010a1de441784b70bc23cfc91994dc8023003c6c88f3b01ea003479c80091cd60194000809b0016005c283850f1e7e3aac0228107039a1e849709451053e0a9c7998f2b071a4a4c17340038022000c7164011801217740068f39000204847a084971cd632fc96e81a70be23b744258f3e801f00040218001087e00247358f35001a3ce479d846500223cf426f842b001e3ac45e1400f802200249464001801e000c71681bb037a069c0008f37083a363c015876720e1003e0018e2d1e76000400980f5001d004e0068f391e6e3a9c4098779000638b400080091cd6002ca66800fa2ea3642000cf37001a3ce47558001002600543cf8ea7083a003c00b91531de600247358107001239ac0249083001604aa00ac00d1e723cdc755800100263a9c20e83ab0926003c0048e6b020e01ac04d800b002e32fc25f918f28ee0bdc76e8f3322a63bcc024844f103a1d7c0ff82031e4e4b0c815838d070e0e3c96e829c8027003479c83ab092618a4405400f9d563cdc0068f39001239ac0058d91007a363c0078ea680033aac0008f3a801f203c40990110ef221d43c7400188c600247358107001a3ce479b83ab00d6026c005801708d211947168f352656069c76e81c5001e03d407b8d911e563fec14382911e7a3c9c779800104060062007c1c5001239ac0838f37001a3ce4007879f0f421ec422e8199053e15b479f81d70fea12a47a082a7055a3cac1438f26801f07140048e6b00161e3a006cf3b00be3cd4007800b001a1dbca2a8d9100230634008400d80be3cd4007909b0f3a2f240068f368023000c063400f8012000c7168011009e004c00a8f3508f610e400740158022014476e80151e7e00247358109000638b479e800b236e1e4c3ce8a0922ea3aaa009c0151e7e3cf479b80091cd6014476e8109000638b4005806f00263cd2008c01500223cfa00ac0031c5a016405c80091cd63cf40018e2d00b211ec79a84df00963cec215846300a23b74084800b236e1e6c40383dd0c1e08a400480031c5a016423d92ef1e6a39ac0288edd0212118c79d8cbf25ba17c40ce800b1e7a46dc3cc877528aa3644025842b09be1e6c40383d9074e392c79b83dd0f261ebc2d8844b197a3bcc3088fe1087e066400a81c51d55016625080091cd6014476e8109000638b479e800b002e017c79a8059017603e40118d91236e0f8c2308793017e159c8e5405980be3cd40018e2d0016005c1388073009e01646c88ef304860a7c1348f270406099c3e890cf011b515479d407380a2000c71681bd06a63b740518009002e32fc392824304d23c9c1a28f330faa1ccc1c7866f1b12) (q (ReplayFast.packedGroup 6 0x44c826811b0016046208dcd531f8e2a9208cc04f008619543308b07147a0204089904d166e2b9411d815f0eaa366c81c8d7c822f087c16180008227010c027865b166a26043888661160e28f404086d90eaa0d3c3928113162a0f3c6db811589de0fe2089c6d900861d547f5804e820b0cc422840cd90662104007404380862cdc0278945019a1a2451682691caa301417185d6819b010c59b865516723d3c57b40438c4a03340218b39284622543fe8b3b29b22bda066c1050cc22c1c32d8b35033a1d3402786d91fd60332082c74d2072013a066c7951629010e02186ed0e8e013c4a2868b17824d2c0f1869f10ce4cd2021cb390dc604145908703111621843f680cd162a092c59a80430dee1b6c3a386010d1633bc5e0927d0e7a09941aa857d068e0ba436740438c4a2afc02141098db61d1c300868b0655033659c86e30e06222c4308747009e251468783531fd616bc05c8b3502660a742fd828d04360332082c62f009d03c61b6886681c32f048288e6e819b1bdc30b83c5178239bc23f836d08ae219a027c0f1166e013c59c8a850e9a196c3308b35160e28f42b882290cf2038408286730cda0b04997867d0d161a8c59d80cd0dce1464274840502120cc44b88ca51be504160278b390cb62cd40788b37150a28f46d488690f9608a42b88661160e1b2c306860b020a045471d82c9002e020412f823304762b94198936f12e240ac7298116820b03840278b390cb62cd40788b37150a28f46d488690fb21f2c33c82290ae219845838af7059e09f412e826304ca36ac082867081c3013c59c865b166a03c459b8a85147a36a443487cb045215c43308b072556044c57b810901c20b3c3328ae504ba098c47a8081066627d2089c0f1009e2ce4330865b147a2c1c59a8b37150a04640898d788233045416480f1009e2ce433092ab150a196c1148571147a2cdc119823b15ca0cc471d88f512e245dc3348117891238a208ac04f1672196c59a80f1166e2a1451e8da910d21f2c2b88661160e098c089c08101f104260278b390cb62cd40788b37150a28f46d488690fb21f2c33c82290ae219845838af7059e09f412e826304ca19bc082c6a31db2355a07cce3b13e903c60278655167103865428a3d059e183c5428a3d0ae2252c6d440cd95ca183c3128a85147a15c411482510dd6033411d841f1df1010e5728a3d0672010a027c10501e22cdc3718a85009e19e433d8b35162a1a2c6778e890c02396459592890c46038459083c524e9013e0788b3701f204240ce81050c02013c32e820919dd04260788307166d041654286ff020a03c459b870b01f303e459a41058cf21c2c59a40f18c9e2cd40828ae50dca2a1433c80f121c504163278b35150a28f42b881050cf24ef44d78af706aa32345c141058c9e15c451e8a85166a19e437f8b3b21be222c3eb8a2d01da0994a2c8af681c314b437f8ea90cba0fcc5d64019881a1bfc59b80e10bf6041437186d3128a24fc4a18b3b2846222c448883310de042433c8a850eaa0d3c2bc8df516562c8426181fb07960f5c44182ed05de1d747a6880b0cfa3dbc00c863082133f7410d86ff020a3c343078570820b2c543aa860f01da2cdc07083d512b62c8207ec19d1e9503e62b88fdc81db2ce49de8b3b166a03b47a580f185ea0672076c9450cf219dc5428b150eaa103432b834f0af22cec5838df51656437c590876903f5038659c86d3128a189437185fb01c219e433b8703150a2c544458755069e15e443088331bea2cac30b8b21107614e410d84c3065e2a9444186fd02ae4cbc174832881c30c0c59c40d5898a0fc2068c60129c60f0423080e701aa0394731407da39e1d9202bc34113b1013e9448ea8805725bc44540178022005c4f7802b13ee004400989fb0caa19844fc80f913d900ae4f780110156193c4fa89f90b32196c32e89fb13da3aa43718109095e409c2d8804f2682354c015404f815627d42cc865b13f6193c4fc86e30cba27b42578109204e16c430f80110c9e27e43a38cef0d16081c8b08e5904d225ec1b6802b93ba015c4f44011809e034408280ed002227c408289ed00fa00ac1e8801313f61b642d3854f18ea27cc4ee8963106e4a1c4328353133e277a068c04f13de03c432d80e101a227e206fd1ad0f19013e06f89ef020a013a06fc0f102a227dc06f802a81e327ec07e80ed93f6062400989f681bf16ac36e88cd015627dc00989fb0ab619544fc811513b9013e231804f13ea02ac3a985a513ee004c1db89fa809f118c4f6804f119e27da015c01313f6037c03e810513da16bc2fd801313f61d3436c872506a6277c33c80ed0c821c3c1e2802a81db27d42c8819d13e6152426280f111f101f608289ed119a14b408489fb0cb61bbc4fb81131afa03b4262807d11f216ac9898467026e24e44804113820a27b408489fb0a5a277432a89f90cb627dc36c88cd0226169c08ad287072a0d4c4f587c113bd044e08289ed021227ec32a89f90cb61d344f780d10b4a0eda084c0130a7627dc05589f4820b19844fd80fd802619744fb40ed93ea013e4f785990c1e013c070c9f7002619544fd40d193ee004c4fd866113da27c42cd879480271bfc070801313fa034437f80e1002627f44ef86790c1e005c076806f150d038607e80e1047a27f207ec0e113fa005c4f785950cee) (ReplayFast.packedGroup 6 0x195c5ac4147925a03b40a3870711162e044ae819c828f14b429f8017065e22d2068cc1f0a5a2302063c1e7124d01ee36e85650e6233ca03cc07b00f228d200ec01d0b5a0d4c06381c1017203542628bd911761b74392814703a22264350866c818f13140cb927906a603542d6903b003a2f6480a8137025218bc02b86dd14c600a4158833f06a6148c1b8820927b2034406381c92956405c0d74209876235220cbc62f00ae065c0148370832f00a4279852d06a603542d6903b202a04a43178057067e298c2918197145e2d4478482f5152e522c2fd888b10c24d5c42941979ef236d42168f7e803b00743539038803b00740d68353053a04f409b809f033600dc0cb874d01aa16b45318e78832f16b482d401d832e007401983190e59007606a84c5117616b4a2d83530412007453183fc8413065c17084c5247202e468785fc83a316b4a2d80d506a6298a0cbc5ad28b6131445d862f01aa0d4c36e87250e160744104802307661a840cb4209898a22ec06a801d07f9074631785ad28b63bc436e83530e4a1c2c81d8057067e03540e480b91daa0dcc0e8837725ae4d4478485231b9e4aac75041afa00e183416f40b386a6276c059419ba2060a7206ac7db07de0d4c78287e90dba16b406a826b1bf61a3c06286a527421c4a062c0350c1a09ac062412986a616b49544109811e233a05fc2f50cc5015e37e8353098a1b7402b86cb05e20bcc05f8125021204a405188e5006e13fc22f83b914a64e5c06a85ad280a14b480a819b0a56075c3db83c283370504186887f002e05a43d688950e0e2c32094c0570d9619b42d683530dba45aa086c0a31ce1042609e80bf803a02fa062c66f1a0e19ca059c8670539007600e835301663aec9e48ad905361c4a05fcef100ae0bcc17886cb06a6131436e80bf268e00dc4e988e5076219cc52982690b5a2b6411180c524d63e94a1b940e818b0bcc11f94371fa902fe02b82f305e21b2c05f8353098a16b445d81c111ca0a2c33940bf80ae0bc4179809f006e16b45ba822c80af16b402b810d0a8e40ec08480bf1d16183426284fd00c2051c26284fd1de20d4c05c9413018a066c32582990905015e0868549207604246e786fd06a6131436e9347035e015c09441c98bda02c20d7c0bf1d16131445d8353268e016c14d91d50cd60d4c56c82231d75043605f8d54821302fc6aa85470c723a2c6e786010cc50346a098036817f1bf474581370c020d4c26286dd02464d1c09e812880af056417980310dfa015ca6a408fa31a06bc0f986db01a21874988810d06d619748c6862107ce196c75481c9035e276c07f8b0d11ce159405f400d811e0032068d18d04121bdc08681c9021230443008c291cde0a0c0684109821a1bdc180823d06360422104d18d0392276c3a3865d0dee188c32d86c9041218ec5c8873b03da1aa2104c6f713b6188c365865b06d6193c10484ab124e548a104c24d264a1812103ceff2a1907263a3918d0c9e19744ed841b006a008c3dd86030c46089c0aec4ab024f219c737410d8aba03e618092051cdd029e2fd8a2a80d324b44e8402d8ea200b42338a3703ee03e432d866111c628d451c83f92925011e03490fa805b19540168dcd066a1d4432d866108ce238c1fc8127008e083c58540478cc241346e681f7066a1d44093865b11c61954023805f083608a40738251014e35f46bf40ef899a380ca8340c9a2ee467414e40a7872e373202fc9b51e99011e3778dcd066a413436c8649156100b62338dcd066a07dc330865b0c4a00b43a888e31afa032402383511b9a0e5c0dc81a5036a017c6bf40479b9a0cd400b8625005a196c3a8866111c607dc6be80c907f2413436c839703ce35fc6ba822902ba09c491581c9021a359c96e81ab1b36374c69e8d770476011c0778ecf014d03263308dcd066a049a016c6ef1b9a413436c849d049e0944010802d006200d410980e301ce07dc8b980c9099a176c2948661083507fe6ba92e483fb3efc9d38fc283db221c49a40c78a463c2406341eb8daa28fa0ecc0d30b921fca0e4c1c927ca36c20e4c9b90219035e12d80d6838f23f46de41bb8e2206ea0e2c6a31c5e0ae41b241bf8e8a0b6c34b86a8837716a41de41af93b612ac797419f93b61d143458b5310ce1aa20ccc58b1da1064e2c885b32859061e29a884e80131ba4004417b82f60efa0c1c353151d05de3038a9c828b1b0c0a241738b2648320b7c1c524a9001634d800482a31b4c8bd41498daa08c20a3c6010ba9051635e83f6825b0d4c6a7412b80c208ba093c1f30125046e1ac8a7082330a143314117807e265c12a411396f230ac1ad8bb4821f526c5bd40ed809e010c07c8b390226057c51e801915ca24b419e8b350c9e2cdc11d8116803303e459c804301da043c00c8b34821f19740278043069e044c0af800b01f2043c6eb8188821f013c02180f90226057c59c8b070eaa0d3c6ce810f1d5223cc6fa847d0aca3af2087c04f00861d541a78d9d0b1e03e4089815f147a2ce40768b070a82020459b86e30e0222443e4888b10661b6c170837b04e224fc4a1821b0c424564131825f047208d408c8b210aca399410790971ba603dc9c8831707a60f1c16b8daf0fbe043c3af4119809e00a402140ed8c9e03e40768042822727d40f7804281f3010c07c86550cc2013c021834f02be))))) (q (q (q (ReplayFast.packedGroup 6 0x31aa089c6ff1e590396055808e8137044c03e89290252026c494807d21be255c9de80e48227026c089807c825324b404d89690dca1c0c03e41138c9e0396998894c813724a4445811301ca026c18c89470fae025404c890b0cf2377c13f409b928e24dc03e892d081a1d544108de10d7e1af404d807d12ae3934499409b8136025433b847681cb222c492884101c9044e44581130db602ac206888b00321d5442080970136255c73a8de11275044e3f6809701320d3449140e5812e026c49b92491275037636a871680fb254406e8113125201f404b809912ae4a543f694da80fb01f4345934a80fb039403e8129027627143a286d925b904eea0b86ed0db2025c04a8e130cd619a471781e3226222ac2be80af1c2e389c28991b11cc23882094c0e50dda01f436c81290cd24d2c717857f226104a6072813b282e1d1437686d9025216040ee92d71dae16bc0d4872482531bb436c80950132485c9a58a7503b60dbc4d68e330612199436740e58e8a01f436c80e50252050c03e80970136026476f82bf0d16085a0a1c6ed178104ee3a286d9025306c40d9872481cb1bb436c809b012a026471a8c1501ca485c717857f0cce3832072c0950136026471a8c15205600c4103407d828601f460a835303564aa203ec07d1b7e04a407380e5282e128c1ba818308ae04ea094c129028601f44e28dbf06a650c409d41298dde01f46df866926961b64094926f03064b5c4d682ae830701f49a58143012e02547128e271c3a1ca44ab41298cd204a40a8c353286104a603e8dbf0db230947f893871dae04ec03e934b0286025c04a86511c3e025c04a812903be50dc8b78e1d1c7a0a5203ec1d71b7e1bbc0a186d9012e025404c818702a212847b085db00664dec03e823f1c32386c33483091c5d054637786d9182a3f5496b857f00621b3c0a885db0c5e060c300894682a3025404d80e70952129430381511299061e74f85db09424d420a8ce4f049a38c20a1cdbf02861d1405c81512072060e0ce89371276025c04d92490daa2114450893282a3196c4a3414392ae0d4ca19874d2072067405c81510286060c4cd89a90dae226c33b865b1381060e4948097013639d442387f101324a520a8c097013602644be89bd16421fbc94a414783c624120a1c0970132432c0a18979252a27220a1d0cb107e025c04d809924e615d209dc1a31fe21b6437793fb0a563b5c07289ac8227415406e89291216025405589470caa25342fd828111d903ee2a7802c81bb03ec4a8893b01ba044c2338932822700b4296809b012e20c41e68553125d03ee36f895081bb00b42a48936819f033c00e80dd0cee012406780fd01f62abc1e7830305ea2b3207dc0dd01fa183c0a185991d5d0376024892d01fa0a3406e8aa915262ae43728703111622243f687e30a761b9454d903317ea31ec1ab897f040a3ae41a440dd803a033a068c4cb098e13240628183006d033e146892d01a2037408980cf01f5044e14680dd164203f4a2e819d0c1e19dc0c3814281bb037419d80fd0c1e050c06e83d113621acc29887071116218430b821b01a222543fe87ed09860a34496804902260d4c97e80cf148e2db2089cab7047a074206ec28d1622037407e860f028503760ce8eae81a3067407e828d125a012437f8a1b022603445ca8b4d171219dc06e86e5095e0c0c3808ba711162084629847481a30a34496833b153625cc5a58b8706a61b944d887590e021acc261888b172e034443087ed0b46270c2e68ba10c2e219c10d8d29052d044e07e892d0dfe286c0ce828d173235745908677109d03f6068813b028e06bc07e8657022503f633b804926624a947ee888b112a0f5410d87ed0ffa03f45638c2316e1044e0d78147027603440ce8677125a0824089815084130cec59241af827619dc024801d0fb6191c1e283031511051e09d8677125a01240a3801d0fb6191c1e283031545051e09d80d1125a051c5dc833b1755051e0a3892d15e5051e0ce813b0cee24b41ea830314de195c5da413b8dfe24b4068828d0092183c0a38ba117322a6c5a580d5172a14c493888891fa238ac09d89d70b622e5c18a8b9d276229220a3c28d0092051c00e8a7e828f051c068828d0cae2c74146820917d62d9c998835b11164fac3f685b10b6606bc5f242098a62291a0e8cabd15262ad486f835b0a62222c45487ed0b6216cc55b81af8b4634ac930414781a20a3407dcbfd051a34bc5b440d1925a0a34067404983a2051c02481af0cf203b417a8b4527f20f14068859101f62cca0e8c049035e051c0e882090416300c2cc846d207651b450f420b85ea06ba104c1d1035e01240a382f51855074602481af028e183c58e93f9079e0f143ed865e809301240e8845304e2183c11441d1809234b40d74049835e074410484e7008624ac2c8804915e908260e886e10cf2288487141d18dc21c0c4448fd10cf2438c07681c1948e177c6b441af833a051c33c80ed1e960ea4594414781da19e40d787071116225443087ed0ffa07040ce8599028e0bd40e88b19256e205c81d8adf002e1bdc75c83551781074614681c98dee03820a3c0ed0b2206740a38271125628845e88af4816b16bc1e48487016a04320e0c1af08da1c1a0d7c1af111603b429f8017207606745c041af81da14fc00b860f0a76091c998903b032f) (ReplayFast.packedGroup 6 0x16cc7f08193089619f4919400f8caa003a025c00f0cb62c243a6804b02a22c0481c8ae3160505460a8800e8097003c32d804b161228d40538a7c823341fc0d5404b8096003c7658b0e8097003c3a6804b0b1e1b647f48a7c809728d4007865b1612012c1bd88c70331012e007874d0b1e1b648168aee801f06242918b0d0312071c123811903b616bc0ef802f00960814104800f11a22c12104ca1b29de2f72007c19d161a01f444588411066003c60c819d161a01f4449885911162104419800f25462c82102cb0d00fa222c4208833048e2acc5558ac1155e2a641028aad040f130c2d9885112c508160288b0c80972c3403e87551fca3f9c02581ed05c23d14063404b95662aac5578e4d00962ab20efc92500ae077a0f6c2db1dd9077e1238b0d156653bc54c41db961a062408c81c700fa222c58481db00ae2aa44b78aae83b72c340c4811900fa223458486d3033a220433b8b008233046458441c79612012408cc11903e2005a0c4c08f0311060e31780ee8163489c05840ef81de05ce03486f50e8e1a2c5e0873d03c64b6473740ef81de1a2c4c189db01e103be03486f50e8e1a2c39e836b00fa22543fe888b1082218407780e115e503be34582170896023c2d88173047a01a439381291cde0be45268a9f28fa2eba06dc53501dd02664d5809904e638e2034c0db03b601a206dc069132a01a4754934516bd01a63a5836900d207cc206818280d307dc206874b01b607bc03486f50e8216c400e81bd833a125407640db881a4bfc0f981ef06ce0d4406d861911d61fd49b0801d1219036e0f980db037901a600e8068837b1a547a64135a9564552059c0b3119e33bc1418e6e821f04d4519410995d608ec52140b39a1e02ca078c747270603c435440b3816602ac08440b38cb6076c19c864f0cba043c48d80b32906394c5c2410fa65e13446d18b8d0d5102ce754865d0cb6193c05581bd0002043c0e3890706a6062414e87470d462d4c05941c780022d0c11d8b6316d612bc0e341bd8cba196c1a981bd14c5076e65c88ce83b308dc2d189c30b9a219a0cbc353001504d66168ada811f04d43458cef0e8e02ac180808f16a64b0209ad18d16bd044e03e888b0da621ca04dc09b165103be29d8b208137164c599407d813601f4381870721be03bc0898ef1036e0ac2089c6e303e22d72077c09b00fa1d4c383852d21be195c5df86070d1226fc0898a1702ae04d40ec80ef10ee00140cb41d9937e1a24303875326d64d7c20c81978d5212b44614135899e0ee49b541138dba13142d28ef11206248409a88be813716fc03ec6ff00fa065c04d807d032e1c0c37190df03b201f4089819683b319745f04197832e015c38387030dc6437c0ec853b03b6195c56b8049185d076e5848049156507666138049159d065e38387030dc6437c37f8bdd0cae2d6a03ec07d01da023c38387030dc6437c298853b032e306203ec70701da14fc81d8016808f01f4023415380fa054a03bc07d00ed075e03e8eea83a301f447b41bf80fa4f8a0ddc07d1d4906ce03e8786836301f43ae41af80fa42fa0d5c07d21b5068603e90c68233068430786ff146a0c2c10e81b116060d7408c8b00834306840d882f5035d06860d5815f0c1e091c5878b03134e0d7458081b30e0a2c140d0845b1c8a0bfa0d9c60f048e2c3c86f888b10c2269c5818125004a29f433c861b09c2307a0d8c05714f906ae0d58b7e835f19e44ac41ab8ea6183c516868904520a0c3544127879e2dba022c2630102146400b40038006049c02287450dda54947c481ec8007049c02287270252183c32a8af5150608a4378828f147621a416787cb04c6000c6ab419f857a3952093c6ed0caa01143078229005a0c9c24e81ab130223bc4b689711475011609381bb0089049e30789db06a63c140df88e70e4e0d4c31789db024e12ac0cf41278c1e3c1409340459fea1c9c02284ab276a155c2a7819e808b260c0228e6e83571c44016419f963e04a40ce8b330dda061c296893d0e1e19e40cf8a82830f00b448041438e223772094cb330252050c12386611661050e32e8ecb17a904a60a181288307236c26c4143927a2d7a094c129160a050c32e8b2c82872c4c33b860f0286091438190e311161aac430862f05ea0a3a0a1cb130cee1eac87186571a7d04a6094824715ea195c0a18b2f0dee4cc444a87fd01c1050e1468b730cae30844bb8a6882770dac37b85af1342172c2e481d901d104a632e8b04813710740c440999356122413b8f02812f0c4c5aa409598fe30d40b28c6880fb01f404b888b0e061b8c4a6864f013201f404b888b01361c0c35690df012a04ec4ea82811211026603e80971116026438186e3129a1c1c86f81290286247ca4289170a6214fc29d891511921fac4884143828604ee03e809711161c0c371894d290a04ec32b8246828701f404b888b01321c0c371894d0e0e437c02b89bb0a6a195c4cc412980fa025c44590df0252255c03e809711161c0c371894d0ca601f404b888b01321c0c371894d02861c1c02b9485131614c44c8414380fa025c44587030dc6253434c9143027701f404b888b0e0e14ec29a8bcb20762c82094c07d012e222c38186e3129a437c48f94850ca6245c7e789108133025c445807d1dea248a04bc7ed0136025c04c929518f60d2c4ab892306aa)) (q (ReplayFast.packedGroup 6 0x1ae36e86db07f2118c01784dd1862022c61e8c3909ee0a9c3448c4e805f011c04586db0dba00bc2528097015e339468583f928160ec48cf851b08c631946b79399192631fc041806b196902be2838046812f00bc007842d008e141c68f402f801e00bc057800f0db61b741fc8212805f003c0178097015f10b4a7040978426003a017c02f1a26025c36e8d11200a071a04bc5ef008d00be0078047084e347c2f786dd0db6003c2138d1f08c6011c04586d90aca142c0af8ce3192200bc68c83b308264e6463180d7196500be00784270116338c38c86a902be1b6c36e871f005e112c2498483032618fc04b8cc9038606fa04bc04709521a4c05780e881071914036407781e6020a035c2791e31011e03b8c3f00ee05e461b811f1896143c622806b18923134247816d0db205f40238c43179242f419e83110626055c6204047823e01dc6258179186e05f46248c4d091e05b436d86d90dba11042b283f91b66177423190d3097621e462088251876073c023407782f2047c04587190d521b6c35d86d90dba1afc03291c5042a05540a58097083a109c216821f07f236cc09084630a42076c68a8cdf0aca434c24785dd19f601dc25d409781161b640078153087610dc6728d2519e6342c247833d012e01041888ccb03ae34020a9c00f01161aec35f85210882054c6768ceb19b20e8c02083ad04b6096465491590001054e04586d9067a0c4418981bb1a0a33746868cf91986123415281cf04b2054a0ddc08b008206ec68a8cdf19f6331424781d7839e0a9412c81d683770104032808b091a2f241d190bd075a06bc0ab8ce704b233320d7c08b1982096466d41578116073c0dd81af054a32ea0a5c08b238a1b6468f8d2119e2143c68884990296003c220833d1a120c4418991d919fe332485e81ba8297348424c8cf10116338c8e286db0db21b7420e84231a1236cc43c90d3199233fc12c82a3039e3b140a5415581161c643548179042a047c0aa8d1f0aaa143c0be81de82ab022c38c86a902f208540ab820d02aa047c35d86bf0446003c2aa85211da607e41c2422381161c643548179042a047c35d86bf085a087c090852102fa076a10fcd0b0a1e084a10ac6bb0d7e32446ea88bd001e04842168c8a80ef209415280768427341468484271885082e0458ce3187a030467041798282022c38c86a90db61aec36c86bf1baa22f431e866282e3022c71b411f8d761afc296811f028214920b6c08b02e1047e045816d023e05c68e280f7187905b6648816d026231f20b6c1110dba05c4a57816c82e305c4678416d81161c7c36d87210db21b74972944119e232cc243829d0682114c539411f8e321c7c29685f70db21b740bc8c4d186e123c2f08131186a04440b694af0e625104621841d023e30c20bcc213086208541058829219e1efc0bc815f28aa496c5c994cd043e06040ba8c68843f1b6c36e8ceb195231741148e79041302e468b41798862003c296808b0d761b7435f85250a4204c40bc8cd90442518408892e5008206ac6544179811610c438c86a90db20cf404b82f7041205e46398a1d18dd08260368209113d085604584310e3214b435486bb0db21b7435f8ce7192a085467a8521067a04c404b82f702b2320466692e5022e32da10ac431001e195c10a8cf502be022c673871902e20cbc6408c5f007a35ac66642158d821b6467a833906220c4c88742138db20dec1098c9519ea05d41a0421386f61c6438f852d0bee1784021420b8bc2123c36d86dd097a12ec20e84310856118c9ea4209807a00ec01f8c6d036a315a036c20900da30e412c8ca080db096c0364209811630f465382571975077e0ed800e8357096c4ba417f8116329c07986d910120214650815f02ca32a419e8313190504fe09f8c43009a30e20bcc6db0dba05c40ff413f808200fc6564133888e05fc110408b835604cc360808b0d76077a045c13303561b0409f8133062605e40af81ab0db2022c0fb807a8117195c0454179826605e40ab801682f31b040d58133027f0e5c1c6928e826706ac1cb808b0cae003c35181ab05fa1b6c09982290d7a1aec36c86dd195233dc6788a73125a2c8c29a8cf3027e19346768bb1084e30fa09fc1ab0db604cc1148ca905ca1364039850719ea1ca41c68ce8820315549b5408b827e040436d86bb0db21afc3318447087e149c045822102f243f2102ca7318d904fe09f81aa837b300443941ab8266040c35e8f4305cd04fe099813f035606f409f86bb0d82077e0ef838d0649077e09982dd264106f636c86db04520cf461f8ca9000229cc12b892d147d06ae0f781ab027e04cc16481bc838f071c00741db99e2071e2138cec837b1b6c36c86dd04520ce4a738663000233c4654855514e6023401f825708b23b4c077889f278a01ca0d5c13f02661c7c36d86c10e321b6436e86bf20b2443c114832f0572491487c8f8901d6198c351841d0aaa4dac9038411090e545c0778f6714e632c465989e5195904fe09f932d056e09440c9854d0aaa14b409986dd035603bc35181c7087606f20e3c6db06260c742858ca919ee33a467a872900e506f645e85b10dba06f20d5c1330db61b645398cd7072e32a20c9c6db0db2198a09fc2b702660944126802100624c8436086dd044204fc902928280970d648bd400f8096003c585415186b2) (q (ReplayFast.packedGroup 6 0x44a414e8204807b006c017818b01fe022c38f86db0e421b64064917706c60d042438b648077006c39b802e806f061463f401b803600bc35d86dd0d7e10fc22380370a4e08840889048806f04cc017401b803600bc36c807b19e200dc676803b031a33ca01bccf1001e00dc20f8cea806f00bc38f86db0dba01541fc83ff0766394c241401b805e006c223803719da20440119070806f00bc00d8447001e33c420f8ffb19d5006e678802f0e3e1c641548cf30bee03fc254801b19a200ec6768425006e003c0008657019500ee0178121087e33ac01cc42b001d00de01780ff0116336467880f70bba123421284bd001e20b409987e1233a2fcc654402f81161c640178039006e00ec2a686a908920b1c04e85c48077022c38c86a9008e00dc0f1803b00d6022c38f84a900b61cec16391650cd20de4a6082f706f600f461f8cd900022294668403d871600de01b806b0d821b6401e80a5008100f6045803719b601ac66082a3188203cc0d7802f083a1b6c36e837b05b21f7c8678809243a022401e8cab02be07fc63b4037807e00bc390803901161b6c36e80370a9a1124043803700d601b40fb86c100d61b640528ba4806f00bc01d80390d7a1aec035804701161c7c36d86c10e421c6436c86bf00ba0cb4a91810103c2142c0ac8077089226841f683df0d5200dc2549165082619a4882821880ef022c38c80470a160784017803b00721c7c36d86bd0dba3d148b285db08be01dc0428d17089102160458721053a0a5c13487f480ef01ac36d86d90dba08a45b28a7300da005c5328cb480bb00bc390803901161aec38c86d90d7e01dc1cf833d031e05d4293403f811639ba01dc03b007e104c0238039005e022c224854d1cde25aa01fc04700761604250808b0e3e1b6c390803f053a066c73c8d7508c224c4243403f808e00ec2c086bb00721afc01f81a30a4d00fe023803b005e1b6436e854d12d603bc54586dd005e15340ce803b0896011c2d881950b0210744b58727025215cc42188630db203bc32b8b430db64d9459f403b810a00ec02381dd00d600e4017804701161b0438c86d90d52112400d85ef1cde15540f98d03014a0d0403b8ce88077021438f86db0dba02540458719005e1aa433e809700d601b401c841d008e16c401d8cdf198a32bc151803f1f4209c402e403b8116025c8e281a700d601b4017841d013e203401d803f18ad027e035806d005e10740458ce1198e32c463082a3007e09e47d04097808e077404f8039005e107435e8c45188e124c1d5866d04a603ac6248c9708d211946188c43088206b4a7a40959cf244042418d16810f018473c822904124412042c6bd0ce5020e04587190d5101de36d86d9145e03f45a8406b807200bc20e80470b62022c36d87210e321b74354865722b219f45de8c5f265e0a5c010803500ba30e46598ca7195e4c546518ca900ca12341508313061e320c65581cb17c606cc85e846308022f24656405d8db61b6436e806a807300bc02385b101161b6c39087190db21b7401c86570d5219f402e9159265e30e414b806b94e603bc043405d81161c643548047094a1af402e82c726da239c01c94d3071630fa02ec0470d761b048a78039005e10ec625808b0e421c6436c94e7073e53a419e405b8e760b1c0a34041867233a201cc02f087610dc01c8d0b1a3e010402d8cb502e2030404b8d1a80b7022c672802f0cae107436d8719045223ec1388b61199500e6017808b086e10ec38c86a9008e1b6c390806b00b600e409f9105015a08a202dc06b026200bc04584370876195c8e287190d52016c02386db0e4201dc3b7879d010a08a447d827101060254056805d220902b605180b9015a101c2e88252812b022c04a8c7318fa3354637408580d6021404bc08b0e321aa433e80470b621b6c39086d90d1619a414b8a73010f3dbc039408580d604c4017843700b6011c38f8c6d190605948c78c9926f206b42434077805e107404586db0dba02140af8165012a321c0ff81ab02fd01ae04587190d5219f401784370876016c38f847f015e01dc098808b005e471420e86db0dba01ac41490cf012e0214043815f012a07fc0364097812e04fa057c02f008e16c438f86d90dba06742ce8c55181501de01786570d7a4cbc339406b811600bc8e2841d0db601ac1148271012e020c03b802f083a022c671834319c1020e017841d0116020a04bc13101161b6c3908039008244140da8c78810733745b08cc280ef2d846638343199101ae04591c5027e01b403b820b00d600bc20e806d010e1ddc3f0876f213e1e746478cb1198e05948c7811717e634ec6b58c9d05ee334c67e837b258501de017841d0116471409f806d010e1dbc84f86d119ba330c6568c8b05462d8469d816504f601da035c02f083a022c8e2806d010e1de4417876f213e1b6c36c820b068633246598c9105462d8469d811702ca01dc1388a2514e5016e28d8046805f01ac017800f00b610a42188d1080d700bc007805b01161c643548121296d016e017800f01161c643548c49084a10ac6228121188500be0178c4b015e3114007805b1886107c624405b83261b6c36e802f00b601ac26e808b0e3201b431f86a880b7189436d86dd011630f4023871900b6104c3548c4907fe311c25486930c7e05b42458e79187630e40e881c30fe9) (ReplayFast.packedGroup 6 0x2c4400c8af10a62349a021c02908a61d54009834f0052010c024867700a2036c089405180fa222c021804f809225bc590404980522c42021c21b002600a403e888b0086003c02483d501de2c743aa82e1069e01f44448fd101ae07dc0018def0031012643086170c3617ec33b94868087004c1a7807d111620cc430802908a6086c07b858f024e185c02186b31d45010e430861b0cee2c42014c0130196004c027828d00fa222c02180510e4e00a409c80490162000a014c0130c1e1bfc0144051809e010c009828d00fa222c30786ff11a2000c0248051165200a617a802880a31574009404f80260d3c2d780f68093164429880cc8027183c0098b650eaa0d442d780868057112c00ac5850005004e028809b002a00ac009807d11123f440a380490da62a34628804f038221ca028c0dd002b005404d80490c1e1bfc0288aa701de1fa405f40518026026c00a807d112a1ff40e480491519005604d8147108220cc02887e901da012400a8531025100562d789a1002a000c693820715e5014604d8049008629ec4af8d2700a2000a04dc09b017a53bc53d40bd819e004c4a485c7151a026e0678013129237940a388610cf204cc0a380cf002625242e38b811bca02f400788330c1e0bfc001809b03f604e6a778af282674fbc46c8e6c819f004c09985c3019d02f600980bd0b8604ec067c6f701d102f600986ff026615344a48e151dee236432b81f10ea616a415481f5028a340c1298341095a397c84380bc8027183c00980cf051a04e409941478c1e222c456807d0026033c0f886570b521d4c1468139283e04fc0a3852d0bee4cc42d88b5d152e1cba0a3c07d291505163a981e903ea1fcc7c48bf0827f16a43a98087036e51ca09cc0ef0b86105c1c18deb09424e1c6b1402b819e0124550807d00562a6a099c13f0da604cc17a814529de29ec578813915f505163698b1d151a2d1409cd33127f2223409c4133827e05145788b1d06b204cc51b4145828a53bc579878b07aa003c952865715f5051659483d50b362fda09fc67914f653bc5464139878a0f3c56a800f1bb2000a099d0df112a1ff47688a7e82630bdc7158adc81a319dc70540c58cba1fa43698003018a03440f88a0f13c62b52068c0c50cba151c3f486d317be2204509813113c503162d685470fd20344062868c8263000c32e87e9115e210c6b2813909821b143648d9701d23002089c6ab022504b6007850710fd04a657980ef29de2b1a091d4091645048606b835305a62aea08fcb8d04d204b208bc35101ed04465468a4515da2bfc4a78b448203083c224800e8037006ca3840ff8036192207ec01b1fd103ee00d812281ef006c93540f380360b42075c01b0f6d03a600d8e0481bb006c25940db8036271a06bc01b276d032e00d88c48193006c15d40c1803644c2057c01b248502b600d8fea814b006c96e409f8036474a04ec01b2621025e00d935c812b006ca56408b8036237a044c01b2421021e00d87248107006c367403f9b1219bc0888341028900f62d08002802700f4041800f0076004c01f808580362314067403f807e2b841468e990b3e2b7a01fc0ef0dca1c0c146888b1112225443087ed0fc61ff401f8085079e4a949ab861b0d6a356448c837d060a21ec7e440858dca1c0c44a87fd11161fb44308b1107a2186c40b8a7e807f03bc5dd803f1585020e01d80cf010a021c146801d12062e2c0414087801e00ec0098af307a214d406780850b86021c37f828d07f2102c5d080890b8615441b88e2b1f5502262e1833f06e238ac7bc40878dc21b945ab4085801e00ec0098003007a03bc579853503f620e444992711f9a2d5a01ec03b019e00f409e8137051a0074041c4ff0a8a46fc4728be8807b00ec77880ce8077004c57c8ae7007600f41ab903b24ee3dd203dc68b0f7900f601e8a95007500f65a08ae7007a01ec93b920a80f740ec01d403d95ce0d6c00986ff0076003c0f8833f06e2005c2a0851e8077004c007803d00762be201fc35b0a6a3dd201dc03b03e2036a01dc0ef16a2496401d403d81de2d04573801315f2003c513920a807749c46384013925a2b9c0348b41147e4ec401e8b3c8007000c009865b165a00fc007803b079e004c016854908c6196c1fc807b095e527a03dc0ed01f6004a03bc87f001d00ee58984670025000e57a8013000600ea036c019033a14bc27140038036004c3a68655165e000c5418fe91fd640e42c78b1302922c7a001c0131476000c5998359033101ae29e800e807f1984009c01316622ccc077862f011e2a5401f401380262bd4a778b30805302e41f486628027006c3aa8b3100d6004c496806d00fa222c4308feb00522c7c1258b1280db006c036401380362cc40358351165e0bd43aa8b1f03de004c1ae8fe3162501b6307835116ca16bc935406b966201a43858b2c807b437c44587ed1b0600f4987405d878a0f3c2ac800e808f006c023405b89b6003a023cd1d057501061e8800e807f2a0c0248b2c807b19f4667403b8cb62cb201bc21d2a3500be36a867701ba3fbc320900b0ed61ad4740401b810600bc00d914b007600bc2238037026200f400d802f01161b6c39086d9196a29cc8a8829c806f00f400d8041007e00bc0c88036808300ec01e801b005e1aec35f852d087e429401fc02f01161b6c39086d922ee)))) (q (q (ReplayFast.packedGroup 6 0x366216800e80ff01fc00740d7885e003a040c081001d034629b800e819f108400740cd8862003a063c52f001d02fe2b38fd48007161c00140bb8b12000a05cc58d000502ce22d800281631704001409d8b46000a03ec4cd000501ee1b9813480db164c74840638062340a00cc60f0ec5004e0148069119e487c02180cb01da01b400180130b3201ea009c043119e487c0148069019603b4036800300c60d640028045011221cc44d906b115a432c00c811b003a02d40098e7680db0d64022859112ce1abc036407b91a20212031c043008a1abc37486e700c602ec32b8bbf06a602c402b800f089603cc042805111fe03b2036c1510dce02ea022c0310086013c00286790cee00fc04280cb03da02b405c88d101da476c001804501120a244738ecc809f00c446740198b620062022c01d00a100ee3168efa806303e401d865b06a6276c782815d006100ee03e85bf017600c403680e5000a17ec01d84d7033a03342df803b09ae0674022803100da03941b586f70e8e02fc34580e100f6000c10b87f90b62130c225856e80770274018806d01ca001403e80b30cf200ec02740b380da00c407280b700fa02ec01880e50b7e001404e85fb1c0200ec0ce409d806201b4072809d010a00c403680e500fa02ec2df80050bf602dc067406d8c5e01443a380ad0166001403e80bb15c60212022c04500d200c41b589610112031a022c65b008a0d4c782806d020a00c2036c0450c5e1d1c0568661001e03443ac835301ae000c57984c300fa16fc0188afb15e2037c03640d18cb62be2022c65b00620c9c57c87470cb61984018832701a211640078a3314f636a44348e6f0f960b2402240d180fa2bea05ec0330cb628fa04bc3cf001d023e07f841a806339bc74b81c500fa1d1c0188fdf058648ba018c08f00fa02ec05e800100620ce2047c085011e01f405d8005243e19dc06880b70052025c01980630fca01a2068c0050cee01f405d85fb0b7e033e07685991c01025e2df87472072067203ec74700fa1a44354407d8cae1a443a3910b13b6260c3278655243e001406785bf012e26bc00782c906aa067c43387a7013a02dc80583cf00f9033e3a380ad135e033c15c86f31caa28b405785131bed033e3488c04819b02dc70040c5895e003a03ecfef00f9030632b80ba800b001459f40bf800a048205ec005021102ee0028b42816f001453940b5800a234a04ec0051575026e0028a2e812f001460e4089800a254a042c005163501f60028b9e80d3001457e4063800a2baa028c005164d013e0028ac4808700145a3403f800a2a2a019c005148500c61a885af01d500160278005007e00a64d281f303ce2372009c21b06a6035c2d185cd1386219c08f4005809e00cc0098b41009e00140098b3d00624ec40144031809e00c40098ae6806300cc37f870b006216bc08b803f806602f2018c03300fa222c0188b650136004c3698ac9037900ee3f48662806316b408b86ff00661c2c01d87e9006100ee37f80330e1601f44498859111a1b4c01d8003007e04fc07691e51226300402189e30a7e4a8a021c01302be031201fc6ff00661c2c018403b8dfe00cc38580310dfe00cc385807d112a1ff44448fd1111600a436987c3027e03b4028887313c6018c05f4033800a1bfc03480ef030605cc01986f70b5a023c345836b00f6198c10b87e901d215f43e18bfb015e00fa019c173030603bc2d680050dfe008409e808f0d160dac3318bfb04de2fb2018c00514b900662d98042800b001432780130cae00ea002c00500621bec00c80331b2a3a3c39584848067032c0024019800a00c41788285145a1a243a98c5b0d51001600c80050c0e4db4344803301e2193c03e80190d123744001803301da22247e88013010a0b845a08af90b6635a2042c01900620bcc1788bbf021a00cc05b86891ba21b3437d864f0d521c6c38e829d01f62632019c0190d123744001803105e60bc45df810d145a1b3403e88891fa21bec32780ed0182384c62d826f28c6038c2da80851bde1c6c38e82f305e2384405a40198c9e004c32b800f0032356c58b4031806600c41a98607012e000c60d80ef013a1bec04184c100fa222c419864f002602242d780b9131a04940768d391e02304a044c033050a00c601986071836025c37d8083098202ec07680890c0e4db437d808301a6038c304824900620c7c8158eb68113169c34487530d52022481840bb8c0e000c077807d0c9e004c05d40338066181c04b8c1b0df6020c303864f01de004c00184c100fa006405dcf01168100ce0658607012e1bec041864f0c0e2d945df875301763092018c6070d3a09248d8401f8062007c01980d8817f004c57c40bd810a026e00994ef15f101460098050810b004c5a040638026018c61394c71595018e00994b921de2b4a028c599279a07045cd404f8dfe0122014c6ff00520126047870a808717a40014029947e004e014801d002500a600980850052032c009402980fa222c43080490436010c014804f01a22bc40148049043601f44458861009e03440778b1d29da01f2027c07d009e222a024c0130196067401480491e9603bc50640498092004c01493e9008603bc33b8051162200645788531284a16c40ec40518cee2c72024c0ef005201f444686d30006018c58e86d300fa223403180430052) (q (ReplayFast.packedGroup 6 0x3ac02080f2805b00b40884117805a04c2087c02d021d00160a18004822700b44ce410d89aa0012085c02d06e504260bd8004820b00b45d241038646001207fc02d0bb103f60168b4e81f700b471540f9805a529a07bc7c5000903ce0168b5081e300b454b40ef805a1162075c02d123103a6016903081cb00b47c440d5805a545a064c02d2955022e016808a818f0ccc00240c38ac60012060c553000902ee3848004816f1bbc00240b58e9a0012058c02d15e502be0168370815700b457d40a7805a28ca04bc02d15f102560168afe811300b456d407d805a0cda03dc711000901b60168a7a80bb1c34002403d8abe0012007c09d01f9000e0028019001e000c1998017015600b4007803d00ba01b457983591f6101b60168af30bba067429680a70bd50176002801900060ccc00b803d001e14cc0368005001e000c02e8661000a006419980170a660d640168017146602046f1917700a650540cb8e571e4a3ddc13c8a7a800701cc00785dd033a00f40018e8500f63b2403e80170112041c01f80c715c204bc3c9879d1412179c4599044811300142ab8fb080fb00b404a407b805a00f4001800f0bba00640ba8a55002e01cc7428dc902ce01b602e8fb0807b00b400785dd0e4e297c002802d0e4e435400c4003800a00b439380190112000c86a80168007003c2ee819d0156049401f80031472020403d4003801e02241aa85dd033a02ac092806d013a069403e80030b62178c01e8b768113003c0448097015700fc0354097805a049400785dd033a025c2d9806d0bc62bcc053d4eb10b9025e02e8089012e069417b8125001e17740ce8fb11dde17ac42b87a902d2042c0b787b30f424dd204bc02d011202560af83370031022600b8181003101ee0b585ea80c700b4081807a801f03b40028661000a00640448333002e003c51c80810cb62c8ca2180cb281208a46c5400f800a00640448333012a001400c80890666003c002802d0b1e005c068874f00320d6438882a900c63ec204ac005002e0344a2180950102196c0658a3f1446010433c8a4e812b001404a8018801f00140168a3315e600640448333002e0014016874f0cb6198457c80d101020104007881510c21ee44cf8af1015a29ea04ac7111bc50226016801903e20cda042c005014e196c5734073805a0d64a3f405d800a1c4400cc0050cc2006202ac55700090066002933f0031006e8e480551b66504447293508033001499e80050cb601cc7c3801d00360064a21805b011216bc955850700ba1202039c005003a1c3403980ad1cb501760d3805c80e7001400d812b1e2a196c0374069883600748ff405f8ac21a1c00287090c3a025202ec0b50175006e002805d003609040db803f01aa06e438680868037001401f801d11c2006c6a28f9a8037001401681d302be23841b994ab0fea391c3258f6b003a1bbc02e8dbd007e01e403f85050a1e0224386804f07f2118c05680a9003602bc3bd8f151ebe1f34962405d82be0174028802d000a510c1b9902314aa075432c832280bb057c8949145288639fc7618163088e3e6a024c0e1121d00b6002802d0e22012202dc6550009014647080048097106c03b4049800a119c002803f0cb600741fc804902be0144a21804b045239e402f807680970fe4788804b1b010146002865b0062012410d89cd00e6057c00e803f07f200b43a881f7288604b42b880510b6602aa028c3f91f163704025c081081d012600b8e3b000901162d9807c8087001437785b10b6614ac04e92ab002900fe3308004807b21543578d40806700cc01e8dc701ae3eba01ec0cf01be372a019cfab1b8a036c7d34029a67a0012009c6770025001600e80048027025c7284005802600a40198043033a00fc0228049000a029c060803c808b004c01480b6808707dc009403d80a201145d6805a802701a401e8031002600fc0218f53008a067443987f9018500f602880691ea6011402e80850096164c05980b10079030ea638032807b06a401e404b8062012c021405d8062017205bc04f016d02ce064819c81570d4404e80868137031c4b1408381ba36b473e4057816a35c406e8f951dc615b47c7402b805636dc06e8f848057038c06c8db8803b007406182292076015c015833d00ae026c01480c3002e02ac05b94430105026e0158057067e030c018809b06e202cc78740d59d863e6c0b290151b79030e0558057031102ae32e80570062035405b8229124a015c015833906e2026c78740578a9200ac3778187098a2f6a015c02b0cb600ac02b818881133e1c6de80df1f21015e32e802b8b5a015c01581b72551015e015813d026e015c3ed83e1011224e202bc117207600ac02b8341002e02dc114935b01070394019402b9de203b4a2d8031000a02ac33c84c509fa0f14a398ef1029a348c0159239018624941e280050dfa022402188d900d253643fc808310c217e4309402b8062001433c921f008602142cc80c5110a449441185b10b6600ac23a40aba8b6015c01f405d8086166c231805d015616a40028045110a219444d90cb1fa2045c034811b0c2502d605a8f988033006450340e58102360205acf9d0ada3b92059c01d016d017604280ab000a017405a403d807a02cc05d400f8866003a071c41f001d0386212800e81bf108c00740dd884e003a06dc429001d) (ReplayFast.packedGroup 6 0x2ba2000c03f000a00040038075002a1c9c057807301c5001e312803f0cfa00140034001807e19f431280050002001e00692ab002a19b400f8176800300fc00280b5002a19f400086a9245a1c9c0578073007100060278001000a0114393808d0c4a19f46fd824f015e03ec0264001800200fc0028d370e4e013c11486251aa6005433e8dfb259a02bc0198071003a03aa000c005007e02dc00a8001009e18946c6804b1b0e093c01280cf0042361400e809e800b006c00b8625000e00fc0028dfd009e08a400d80d1002200640b380d701b6399c78e801d094d00660038005007e013c06880110cfa18946fe822900a202d402590870d510046015801d0245001601f8007003600543128005009e01bc11480111bfa3c8a008c0150c4a19f43168efb265e008c0bb866e800b001c02782290cfa014400a8727000a0d640778d8d0102029a002c6251bfa19f40288015000a02040084005800a372c31680191b3500463128dfd009e08a433e8051002a01fc008801901aa00a401d8f228053010c029862d00521f3c7b140539e621f3c7944011802a038a003c01b016a0054312867d007e001c95586a90cda0b6c0bb815b0115001e33e8051002200fc6fd80150c4a001c04080551bba18b40298d9a80ab01ac06580ec800f004401f800701a200ae00e8a38800f19f4312803f00aa001c316802a80ab37ec00a8053804605dc115402b80a200fc00a8d9b01ba07f2003c67d0d0219fc0228051002200fc13880150c4a1c9c002806500fe00ac7a8800702263ebc1ac80a68057005400c90871f5e00a41b081a0800f014413880b5002a3a0c7b180a1009e001c354802b10ce3c8c0e181191d25014601f801b016a5054354401180361c9c008404d9b8e18b46c9404b9af618b46c34045807e011433e8049809e025c17b86e70c4a1c9c053810f009201b46fd824f015e01cc40f80150fce3d24437863501c23d1a024c04f05ee18941388d790dd6087411480df01b6005400e8efb1e3e50441274045808a1b9c05e823b06b60bac31b404586b61b9c36a85fb008a0dfc2fa87f8808b1adc1ad86e72082130405b8015028243744c24043857e03e2015c0611e0d000639b8000800b00140004029821a0002012c2110001008e1898000803f05d4000401b818e000200cc30f0001005603d8000801b01f40004007800201ec08040018062014402d800700520154060804f002a006428785070036007c015800d05ee01a420d8023074202446db8d5f1b82351c0268067039a041c0a7879f036208041018001265e368200fcd810056079200dce790056106a00cc01500520154060801900a601da00cc0150052030400d80770052015406081970052015400c80c101da031404980d301220084a0a939314fe09bc04c401b802a013c01480550182007400f93930035007e01480c100ed0056006801f009e02d4003802900aa030400e91c70ac20fe426e941108c6360400a810b014a03e4074824d04de34d46d289711b6a0aac27b40158052007402780c107f2137401240078052030400380810052015400b4007800e00a4060801901b200542838f8b0a1e291402180ec802b00a4060800700aa03248cf400780520154060800700f2005a003c0290182001c06e8018800f00a4003850b001a3b0403a802900aa030417b801900ee03d402f8e7d0106296a003c04f00923e5c006849b22263e54032807500520154060801d003201dc00a80f500ba1a1ca0883f90146012c003804508c6021c721806303523da40548ee3054e3aca024c00d22263e5403a802900aa030400e801900ee005434394110146001c49880451c863c4c3348f5d00c6080c3c18f68802b00348898f9500ea00a402a80c1003a006403b868707f20114282815b002901160068e7d01ea0bdc760808322fa1be200ac045017e16bc00a402b801a039c0898102801b00a4060802900aa00a4006850f001a00a40848019009e0124015404b88f20452024c1d3003a0162022c057017100f604e80f6801b016c0064035804a4a4c47883b31add003601480c1022e01440068031009e00d40f58a450092012c514803d003a067420788731e2222b42b8808d01de39a4021c045008500f6027803100520fe401e84f3002e02bc0828d308097013c05a8271207203dc1fc840f03723afc6db8e7b02c226cc0528e40809300d408b800d009e02d401482291cf235d413890390e72103c6db8ebf0092294472089b302be05849728e7a809302d4025403580a2045c006804f006a39e4024404b80ee4e4435440498052013c39c802900ee106c02a80c8806b00340278035003a0fe201ac051022e00340278035003200a405d803100ee023c3ee804913cd00d6128824f01ce00d48df804a8093012407e400d8b5e118c08b8031016a013c07b8229015e006462f811b01ca0444006810501e1003601886a30019046e00080af12e204147b28f0f054613dc0528e3e822f2604014400d815e0032078cf7b01ba36d2006c00113ce00340784111a556467c23f4049818a0122071c11101c603340708dc6822337247d680db1f6103ee03995210129038e6e580dd1f5d00e601c8faf1f62038c7d5403980723eb40678fa8807300e40708fa68093045c07d8b6c804f009c0248d7e804f399448780db004d03ce0188a4481d7))) (q (ReplayFast.packedGroup 4 0x2c9402080d1016a293c33b802080171b9c0008009a192000a002c00900320074004860f000a0034001803f00b602d4005835b23ba1ba445688af106621b43d28b250082003c07680c3008e00bc58c400f803a2c9404d800e801702d45748013015a2b7a004c01d0c1e001402d800b033a0054001800923ba0044544401594f20214574400b83e20032001c03f0006013c04b400380b602ac00180310129000e00e85fb014e02c4020800300da19e407f861b10d21f2c42f886b0c1e08a437380010c624efc3198405011208cc00d80170102034413182c9002a3c7c2228026800700c4027801d004a0254053809700b602ac000803f002a002c044810f0f4a012443886a309a21f2c0018f31019a0982005c01d002a029c058801b0016005c3519415004500a64b1803c804b0254027802500b602aa012c0970592029c000800b01121e94438876b06bd002e00d801d002e02d404b80a70162005401f8041010203441a9800b1ba6021c26e83f908fa1c8a011c08101a237a2008c8b10f49001e2fd8398800b016c0008b3d000a000400380110cee02d4010c0ad1631007e05a86a880231b54008835b22f600662c780f68023000405540078002001452080ab00020d6c5448679023a08745c187f90fee09944308fd10b061852002c00100b6) (q (ReplayFast.packedGroup 3 0x16c52086e700024322003c0f3000b001c002804f00b62cf2003c04f000a00c45a086e70002001401880091681001600e860f0062016c01f800516522d1402085fb0016001c00d801701a2003441b88650496185c58e821b0069003600e803100522ca2003c00500622bb402d8b45000603ec6a88007059219f400f400b803a00fc01880051652010402d8003151a00b4008801b0102005a002c01d007e016c00180050036005c040800d00162a04592800f1b51002e02d800d000600fc002801b002e0204020801100162a22008c99f001f1f1c01b400d803a00fc002805b001600345c783530165003600e801b002e) (ReplayFast.packedGroup 0 0x18007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37522 : (runProg 6 (evenMask 217) (s37522,get4 s37522 0) p37522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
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
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h64 h78 h80 h84 h90 h93 h104 h107 h116 h117 h118 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z814 1),Z4838,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,Z5742,Z1763,Z1763⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6895,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z161,Z3833,Z161,Z161⟩,⟨(R Z1102 u30 30),(R (R Z5198 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6158,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2843,(R Z7133 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z366 71),(R Z4170 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1359,(R (R Z5352 u26 26) u90 90),Z1359,Z1359⟩,⟨(R u107 Z2216 107),Z6586,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7508,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u80 Z584 80),Z4462,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5501,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2336,(R Z6796 u28 28),Z2336,Z2336⟩,⟨Z3376,(R Z7737 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3672,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,Z4903,Z887,Z887⟩,⟨Z1820,Z5823,Z1820,Z1820⟩,⟨(R u116 Z2602 116),Z6925,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3876,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),Z5240,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z6350,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7203,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4254 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,(R (R Z5375 u26 26) u90 90),Z1386,Z1386⟩,⟨(R u107 Z2236 107),(R Z6678 u104 104),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3206 126),(R Z7547 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z638,Z4532,Z638,Z638⟩,⟨Z1659,Z5607,Z1659,Z1659⟩,⟨(R u126 Z2382 126),(R Z6819 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3425,(R Z7763 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z938,(R (R (R Z5083 u26 26) u84 84) u90 90),Z938,Z938⟩,⟨(R u116 Z1858 116),Z5994,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2647 116),(R Z6993 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3947,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),Z5270,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6414,Z2083,Z2083⟩,⟨(R u121 Z2953 121),(R Z7250 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z493,(R (R Z4286 u26 26) u90 90),Z493,Z493⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5407 u26 26) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2262,Z6734,Z2262,Z2262⟩,⟨(R Z3260 u125 125),(R Z7596 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u78 Z703 78),Z4627,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u65 Z1704 65),Z5652,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2428 107),(R Z6845 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3503,Z7827,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5151 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1919,Z6078,Z1919,Z1919⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7046,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4024,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1223 120),(R (R Z5317 u26 26) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2154,Z6510,Z2154,Z2154⟩,⟨(R u57 Z3019 57),(R Z7353 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z548,Z4338,Z548,Z548⟩,⟨(R u29 Z1569 29),Z5448,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2285,Z6756,Z2285,Z2285⟩,⟨Z3322,(R Z7648 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z749 71),Z4771,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,Z5701,Z1740,Z1740⟩,⟨Z2459,Z6870,Z2459,Z2459⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z4847,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u43 43),Z5766,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2548 121),Z6900,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z166,Z3858,Z166,Z166⟩,⟨Z1107,(R (R Z5203 u26 26) u90 90),Z1107,Z1107⟩,⟨Z1977,(R Z6194 u28 28),Z1977,Z1977⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7147 u104 104),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4187 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1368,(R (R Z5357 u26 26) u90 90),Z1368,Z1368⟩,⟨(R u107 Z2221 107),(R Z6610 u104 104),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u116 Z3105 116),Z7516,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z588,Z4474,Z588,Z588⟩,⟨Z1637,Z5588,Z1637,Z1637⟩,⟨(R Z2345 u125 125),Z6800,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3384,(R Z7744 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5062 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1827,Z5845,Z1827,Z1827⟩,⟨Z2629,(R Z6949 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R Z269 u14 14),Z3880,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1141 7),Z5247,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),(R Z6362 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z7216,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨Z455,(R (R Z4263 u26 26) u90 90),Z455,Z455⟩,⟨Z1391,(R (R Z5381 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u107 Z2240 107),Z6713,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3231,Z7574,Z3231,Z3231⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z4559,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R u1 Z1669 1),Z5615,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6831,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3434,(R Z7771 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3750,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,(R Z5116 u84 84),Z961,Z961⟩,⟨(R Z1866 u104 104),(R Z6010 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2658,(R Z6997 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),Z3983,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,Z5285,Z1182,Z1182⟩,⟨(R u121 Z2117 121),(R Z6430 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),(R Z7260 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4292 u26 26) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5431,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u107 Z2271 107),Z6739,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3293 126),Z7601,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4647,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1718,Z5662,Z1718,Z1718⟩,⟨Z2435,(R Z6851 u104 104),Z2435,Z2435⟩,Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3783,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1053 117),(R Z5166 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1928,Z6102,Z1928,Z1928⟩,⟨(R u117 Z2761 117),(R Z7090 u104 104),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z333 71),Z4046,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,(R (R Z5322 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2162,(R Z6534 u28 28),Z2162,Z2162⟩,⟨(R u57 Z3031 57),Z7370,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4347,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1589,Z5457,Z1589,Z1589⟩,⟨Z2299,Z6761,Z2299,Z2299⟩,⟨Z3337,(R Z7690 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R (R Z4784 u26 26) u90 90),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1749,Z5711,Z1749,Z1749⟩,⟨(R (R Z2479 u16 16) u64 64),Z6880,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z4861,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1793 107),Z5773,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2579,Z6910,Z2579,Z2579⟩⟩,⟨⟨(R Z191 u84 84),Z3862,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1114,Z5210,Z1114,Z1114⟩,⟨(R u7 Z1987 7),(R Z6214 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2856 120),Z7155,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4207,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,(R (R Z5363 u26 26) u90 90),Z1373,Z1373⟩,⟨(R u107 Z2225 107),(R Z6634 u104 104),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u116 Z3117 116),(R Z7523 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z592,Z4487,Z592,Z592⟩,⟨Z1643,Z5596,Z1643,Z1643⟩,⟨(R u62 Z2351 62),(R Z6808 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3390,(R (R Z7749 u28 28) u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5073 u26 26) u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1836,Z5954,Z1836,Z1836⟩,⟨(R Z2634 u52 52),Z6965,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z289,Z3884,Z289,Z289⟩,⟨(R u7 Z1148 7),Z5256,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2043,Z6378,Z2043,Z2043⟩,⟨(R u57 Z2941 57),Z7223,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R (R Z4270 u26 26) u90 90),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨Z1427,(R (R Z5395 u26 26) u90 90),Z1427,Z1427⟩,⟨Z2254,Z6719,Z2254,Z2254⟩,⟨(R (R Z3235 u61 61) u64 64),Z7584,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4568,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1689 65),Z5630,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2401,Z6835,Z2401,Z2401⟩,⟨Z3443,(R Z7787 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3757,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),(R Z5121 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1895 u53 53),Z6029,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u116 Z2694 116),(R Z7017 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3998,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1199,Z5301,Z1199,Z1199⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6454 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2965,Z7272,Z2965,Z2965⟩⟩,⟨⟨Z522,(R (R Z4307 u26 26) u90 90),Z522,Z522⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5437,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u107 Z2275 107),(R Z6743 u104 104),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 Z3303 126),Z7614,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4670,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1726,Z5670,Z1726,Z1726⟩,⟨(R u107 Z2440 107),(R Z6858 u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3792,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R Z5176 u84 84),Z1076,Z1076⟩,⟨Z1939,Z6122,Z1939,Z1939⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7103,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4130 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R (R Z5341 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2175,(R (R Z6550 u28 28) u104 104),Z2175,Z2175⟩,⟨(R u121 Z3048 121),Z7489,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z575,Z4422,Z575,Z575⟩,⟨(R Z1601 u93 93),Z5472,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2318 u61 61),(R Z6769 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3352,(R Z7713 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R (R Z4789 u26 26) u90 90),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1753,Z5725,Z1753,Z1753⟩,⟨(R u80 Z2490 80),Z6887,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,Z4883,Z859,Z859⟩,⟨(R u107 Z1808 107),Z5817,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2585,Z6920,Z2585,Z2585⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u118 118),Z5235,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1995 7),Z6238,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2862 117),(R Z7164 u104 104),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4232,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,(R (R Z5368 u26 26) u90 90),Z1378,Z1378⟩,⟨(R u107 Z2232 107),(R Z6654 u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3200 126),(R Z7528 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4511,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1650,Z5601,Z1650,Z1650⟩,⟨(R u62 Z2362 62),(R Z6813 u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3417,(R (R Z7754 u28 28) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3713,Z35,Z35⟩,⟨Z924,(R (R (R Z5078 u26 26) u84 84) u90 90),Z924,Z924⟩,⟨Z1848,Z5974,Z1848,Z1848⟩,⟨(R u116 Z2642 116),(R Z6982 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u78 Z293 78),(R Z3903 u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u71 Z1163 71),Z5261,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2053 u56 56),Z6398,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7243 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4282 u26 26) u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5401 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2258,Z6724,Z2258,Z2258⟩,⟨Z3256,(R Z7591 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z4586,(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R u65 Z1698 65),Z5637,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2415,(R Z6841 u28 28),Z2415,Z2415⟩,⟨Z3489,Z7804,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z976,(R Z5136 u84 84),Z976,Z976⟩,⟨(R u117 Z1903 117),Z6050,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 Z2700 116),Z7039,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4010,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1207 u56 56),Z5312,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2140,(R Z6494 u28 28),Z2140,Z2140⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7308,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4318,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u29 Z1557 29),Z5443,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2279,Z6750,Z2279,Z2279⟩,⟨Z3317,Z7639,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z742 71),Z4706,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,Z5687,Z1734,Z1734⟩,⟨(R u107 Z2446 107),Z6863,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3534⟩⟩,⟨⟨⟨Z155,Z3823,Z155,Z155⟩,⟨Z1088,(R (R Z5193 u26 26) u90 90),Z1088,Z1088⟩,⟨Z1955,Z6138,Z1955,Z1955⟩,⟨(R u62 Z2790 62),(R Z7128 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4150 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1352,(R (R Z5346 u26 26) u90 90),Z1352,Z1352⟩,⟨Z2185,Z6570,Z2185,Z2185⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7496 u104 104),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z580,Z4439,Z580,Z580⟩,⟨(R Z1605 u93 93),Z5489,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2326,Z6776,Z2326,Z2326⟩,⟨Z3359,(R Z7733 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z801 80),(R (R Z4794 u26 26) u90 90),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1759,Z5732,Z1759,Z1759⟩,⟨Z2507,(R Z6891 u28 28),Z2507,Z2507⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),Z4839,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,Z5746,Z1764,Z1764⟩,⟨(R u121 Z2541 121),(R Z6896 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z162,Z3835,Z162,Z162⟩,⟨Z1103,(R (R Z5200 u26 26) u90 90),Z1103,Z1103⟩,⟨(R (R Z1974 u104 104) u118 118),Z6178,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7138,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4172 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1361,(R (R Z5353 u26 26) u90 90),Z1361,Z1361⟩,⟨(R u107 Z2217 107),Z6598,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7512 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u80 Z585 80),Z4464,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5502,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2339,Z6797,Z2339,Z2339⟩,⟨Z3378,(R Z7738 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R (R (R Z5057 u26 26) u84 84) u90 90),Z897,Z897⟩,⟨Z1822,Z5830,Z1822,Z1822⟩,⟨(R Z2611 u118 118),Z6926,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3877,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),Z5242,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z6354,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7204,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z436,(R (R Z4255 u26 26) u90 90),Z436,Z436⟩,⟨Z1388,(R (R Z5376 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u107 Z2237 107),(R Z6686 u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3209 126),Z7548,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4546,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1663 1),Z5609,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6825,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3427,(R Z7765 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,(R (R (R Z5086 u26 26) u84 84) u90 90),Z940,Z940⟩,⟨Z1859,Z5998,Z1859,Z1859⟩,⟨(R u116 Z2648 116),(R Z6994 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3971,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),Z5271,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z6418,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),(R (R Z7252 u28 28) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z496,(R (R Z4287 u26 26) u90 90),Z496,Z496⟩,⟨(R u29 Z1459 29),(R (R Z5410 u26 26) u90 90),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R Z2264 u43 43),Z6735,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R Z3261 u125 125),Z7597,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z705,Z4630,Z705,Z705⟩,⟨Z1706,Z5653,Z1706,Z1706⟩,⟨Z2430,(R Z6847 u28 28),Z2430,Z2430⟩,⟨Z3505,(R Z7845 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3778,Z88,Z88⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5152 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1924,(R Z6082 u104 104),Z1924,Z1924⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7048 u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4026,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1224 120),(R (R Z5319 u26 26) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2157,(R Z6514 u104 104),Z2157,Z2157⟩,⟨(R u57 Z3020 57),(R Z7355 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z550,Z4342,Z550,Z550⟩,⟨Z1578,Z5452,Z1578,Z1578⟩,⟨Z2287,Z6757,Z2287,Z2287⟩,⟨Z3323,Z7669,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z751 71),Z4773,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1741,Z5707,Z1741,Z1741⟩,⟨(R Z2475 u64 64),(R Z6874 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3644,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z845 65),Z4848,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z5767,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6903,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z188 u84 84),Z3859,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1108,(R (R Z5206 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z6202,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7152,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4191 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,(R (R Z5358 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u107 Z2222 107),Z6614,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u116 Z3106 116),(R Z7517 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u80 Z589 80),Z4475,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u80 Z1638 80),Z5590,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2346 u125 125),(R Z6801 u104 104),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3385,(R Z7745 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z913 u84 84),(R Z5067 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1829,Z5846,Z1829,Z1829⟩,⟨Z2630,Z6955,Z2630,Z2630⟩⟩,⟨⟨Z270,Z3881,Z270,Z270⟩,⟨(R u7 Z1143 7),Z5248,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2031,Z6366,Z2031,Z2031⟩,⟨(R u57 Z2937 57),(R Z7217 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z4264 u26 26) u90 90),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1392,(R (R Z5390 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u107 Z2241 107),Z6715,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7578 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z4560,(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨(R u1 Z1672 1),Z5616,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2391 126),Z6832,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3437,Z7772,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3752,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R Z5117 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,Z6014,Z1871,Z1871⟩,⟨Z2659,(R Z7000 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3986 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1183,Z5292,Z1183,Z1183⟩,⟨(R u121 Z2119 121),Z6434,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),Z7265,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4294 u26 26) u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5432,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u107 Z2272 107),Z6740,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3294 126),Z7605,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4652,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1720,Z5664,Z1720,Z1720⟩,⟨Z2437,Z6852,Z2437,Z2437⟩,Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3784,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1056 117),(R Z5170 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1931,Z6106,Z1931,Z1931⟩,⟨(R u117 Z2764 117),(R Z7097 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z334,(R (R (R Z4126 u26 26) u84 84) u90 90),Z334,Z334⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5325 u26 26) u90 90),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2164,(R Z6538 u28 28),Z2164,Z2164⟩,⟨(R u57 Z3033 57),(R Z7378 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4350,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1597,Z5462,Z1597,Z1597⟩,⟨Z2308,Z6765,Z2308,Z2308⟩,⟨Z3339,(R (R Z7692 u28 28) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z4786 u26 26) u90 90),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1750,Z5712,Z1750,Z1750⟩,⟨(R (R Z2480 u16 16) u64 64),Z6882,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),Z4862,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1796 107),Z5778,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2581 u52 52),(R Z6912 u104 104),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R Z192 u84 84),Z3863,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1116,Z5211,Z1116,Z1116⟩,⟨(R u7 Z1990 7),Z6218,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2858 120),Z7157,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4212,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R (R Z5365 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u107 Z2226 107),Z6638,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3120,(R Z7524 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z596,Z4494,Z596,Z596⟩,⟨(R u80 Z1644 80),Z5597,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u62 Z2354 62),Z6809,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3412,(R Z7750 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R (R (R Z5075 u26 26) u84 84) u90 90),Z917,Z917⟩,⟨(R Z1844 u52 52),Z5957,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2635 u52 52),(R Z6972 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u78 Z290 78),Z3885,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1149 7),Z5257,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2045,(R Z6382 u104 104),Z2045,Z2045⟩,⟨(R u57 Z2945 57),Z7227,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4271 u26 26) u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1430,(R (R Z5396 u26 26) u90 90),Z1430,Z1430⟩,⟨Z2255,Z6720,Z2255,Z2255⟩,⟨Z3247,(R Z7588 u28 28),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z687 78),Z4570,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1692 65),Z5631,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2404,Z6838,Z2404,Z2404⟩,⟨Z3445,(R Z7798 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,(R Z5127 u84 84),Z969,Z969⟩,⟨(R Z1897 u53 53),Z6030,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u116 Z2695 116),Z7018,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4002,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1203,Z5302,Z1203,Z1203⟩,⟨(R u121 Z2126 121),Z6470,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7273 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4308 u26 26) u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5438,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u107 Z2276 107),Z6744,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7615,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4674,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1727,Z5671,Z1727,Z1727⟩,⟨Z2441,Z6859,Z2441,Z2441⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3818,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z5177 u84 84),Z1077,Z1077⟩,⟨Z1940,Z6126,Z1940,Z1940⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7121,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4131 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R (R Z5342 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,(R Z6554 u28 28),Z2177,Z2177⟩,⟨(R u121 Z3055 121),(R Z7491 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u80 Z577 80),Z4428,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R Z1602 u93 93),Z5482,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2319 u61 61),Z6771,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3353,Z7714,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R (R Z4791 u26 26) u90 90),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1755,Z5726,Z1755,Z1755⟩,⟨(R u80 Z2493 80),Z6888,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,Z4887,Z864,Z864⟩,⟨Z1814,Z5818,Z1814,Z1814⟩,⟨(R Z2586 u52 52),(R Z6922 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3873,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u118 118),Z5236,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1996 7),(R Z6254 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2863 117),(R Z7166 u104 104),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4246,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,(R (R Z5371 u26 26) u90 90),Z1379,Z1379⟩,⟨(R u107 Z2233 107),Z6658,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3202 126),(R Z7530 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z626 78),Z4523,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u80 Z1651 80),Z5602,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u62 Z2365 62),Z6814,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3420,(R (R Z7759 u28 28) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R (R (R Z5080 u26 26) u84 84) u90 90),Z926,Z926⟩,⟨(R u116 Z1852 116),Z5978,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2643 116),(R Z6987 u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z296,Z3907,Z296,Z296⟩,⟨(R u71 Z1165 71),Z5266,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2054 u56 56),Z6406,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2949 121),Z7244,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z481,(R (R Z4283 u26 26) u90 90),Z481,Z481⟩,⟨(R Z1443 u90 90),(R (R Z5402 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2259,(R Z6726 u104 104),Z2259,Z2259⟩,⟨Z3257,(R (R Z7592 u28 28) u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z4587,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R u65 Z1700 65),Z5642,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2423 u43 43),(R Z6842 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3498,(R Z7808 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,(R Z5138 u84 84),Z982,Z982⟩,⟨(R u117 Z1905 117),Z6057,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7040,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4012,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1212 120),(R (R Z5314 u26 26) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2145,Z6498,Z2145,Z2145⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7309,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4322,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1560,Z5444,Z1560,Z1560⟩,⟨Z2280,Z6751,Z2280,Z2280⟩,⟨Z3318,(R Z7643 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z745 71),Z4730,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1735,Z5691,Z1735,Z1735⟩,⟨Z2451,(R Z6864 u104 104),Z2451,Z2451⟩,Z3545⟩⟩,⟨⟨⟨Z156,Z3824,Z156,Z156⟩,⟨Z1089,(R (R Z5195 u26 26) u90 90),Z1089,Z1089⟩,⟨Z1957,(R Z6149 u104 104),Z1957,Z1957⟩,⟨(R u62 Z2792 62),(R Z7129 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4151 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1353,(R (R Z5347 u26 26) u90 90),Z1353,Z1353⟩,⟨Z2186,Z6574,Z2186,Z2186⟩,⟨(R u121 Z3059 121),Z7497,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z581,Z4442,Z581,Z581⟩,⟨Z1606,Z5492,Z1606,Z1606⟩,⟨Z2330,Z6793,Z2330,Z2330⟩,⟨Z3372,(R Z7734 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4797 u26 26) u90 90),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1760,Z5736,Z1760,Z1760⟩,⟨(R u57 Z2509 57),Z6892,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z4842,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z5752,Z1765,Z1765⟩,⟨(R u121 Z2542 121),Z6897,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z163,Z3840,Z163,Z163⟩,⟨Z1104,(R (R Z5201 u26 26) u90 90),Z1104,Z1104⟩,⟨(R Z1975 u118 118),Z6182,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7140 u104 104),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨Z387,(R Z4182 u84 84),Z387,Z387⟩,⟨(R Z1363 u28 28),(R (R Z5355 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2219 107),Z6602,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7513,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z586,Z4466,Z586,Z586⟩,⟨Z1633,Z5508,Z1633,Z1633⟩,⟨(R Z2342 u125 125),Z6798,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3380,(R Z7741 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,(R Z5060 u84 84),Z909,Z909⟩,⟨Z1823,Z5837,Z1823,Z1823⟩,⟨Z2613,Z6929,Z2613,Z2613⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨(R u7 Z1137 7),Z5245,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z6357,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 Z2913 120),Z7208,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z440,(R (R Z4256 u26 26) u90 90),Z440,Z440⟩,⟨Z1389,(R (R Z5377 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u107 Z2238 107),Z6690,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7557 u104 104),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4548,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u1 Z1666 1),Z5610,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2386 126),(R Z6829 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,(R Z7767 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z941,(R (R (R Z5087 u26 26) u84 84) u90 90),Z941,Z941⟩,⟨(R u116 Z1860 116),Z6002,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2649 116),(R Z6995 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z308 7),(R Z3978 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),Z5275,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6422,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2956 121),(R Z7253 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z499,(R (R Z4288 u26 26) u90 90),Z499,Z499⟩,⟨(R u29 Z1461 29),(R (R Z5411 u26 26) u90 90),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u107 Z2269 107),Z6737,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3291 126),Z7598,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4632,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z5656,Z1712,Z1712⟩,⟨(R u107 Z2432 107),Z6848,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z5155 u84 84),Z1023,Z1023⟩,⟨Z1925,Z6086,Z1925,Z1925⟩,⟨(R u117 Z2757 117),Z7061,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4030,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1228 120),(R (R Z5320 u26 26) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2159,Z6518,Z2159,Z2159⟩,⟨(R u57 Z3022 57),(R (R Z7357 u28 28) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z555,Z4344,Z555,Z555⟩,⟨Z1586,Z5453,Z1586,Z1586⟩,⟨Z2294,(R Z6759 u104 104),Z2294,Z2294⟩,⟨Z3326,(R Z7688 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z4778,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1743,Z5709,Z1743,Z1743⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6875 u104 104),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),Z4849,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1790 u43 43),Z5768,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6905,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z189,Z3860,Z189,Z189⟩,⟨Z1110,(R (R Z5207 u26 26) u90 90),Z1110,Z1110⟩,⟨(R u7 Z1984 7),Z6206,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7153 u104 104),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4192 u26 26) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1370,(R (R Z5361 u26 26) u90 90),Z1370,Z1370⟩,⟨(R u107 Z2223 107),Z6618,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u116 Z3114 116),Z7518,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u80 Z590 80),Z4482,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u80 Z1640 80),Z5591,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2347 u125 125),Z6802,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3386,(R Z7747 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3694,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5071 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1831,Z5852,Z1831,Z1831⟩,⟨Z2632,(R Z6961 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u78 Z287 78),Z3882,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1145 7),Z5250,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2035,Z6370,Z2035,Z2035⟩,⟨(R u57 Z2939 57),Z7220,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4266 u26 26) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1393,(R (R Z5391 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2242,Z6717,Z2242,Z2242⟩,⟨(R (R Z3233 u61 61) u64 64),Z7581,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4562,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1674 1),Z5625,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6833,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3439,(R Z7777 u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3754,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R Z5119 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,Z6018,Z1893,Z1893⟩,⟨Z2665,Z7012,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3988 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1187,Z5293,Z1187,Z1187⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6438,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2963 121),(R Z7267 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4295 u26 26) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5433,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R u107 Z2273 107),Z6741,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7612,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4654,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1723,Z5665,Z1723,Z1723⟩,⟨(R u107 Z2438 107),Z6853,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3787,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1062 117),(R Z5172 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1934,Z6114,Z1934,Z1934⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7100,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R (R Z5326 u26 26) u90 90),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2171,(R Z6542 u28 28),Z2171,Z2171⟩,⟨(R u121 Z3045 121),Z7379,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u80 Z573 80),Z4364,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1598,Z5463,Z1598,Z1598⟩,⟨Z2310,Z6766,Z2310,Z2310⟩,⟨Z3341,(R Z7693 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R (R Z4787 u26 26) u90 90),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1751,Z5715,Z1751,Z1751⟩,⟨Z2481,Z6884,Z2481,Z2481⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3653,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),Z4866,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1799 107),Z5782,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2582 u52 52),Z6918,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,Z5220,Z1119,Z1119⟩,⟨(R u7 Z1992 7),Z6222,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2859 120),(R Z7158 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4215,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,(R (R Z5366 u26 26) u90 90),Z1376,Z1376⟩,⟨(R u107 Z2228 107),Z6642,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z3191 62),(R (R Z7526 u28 28) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z599,Z4506,Z599,Z599⟩,⟨(R u80 Z1646 80),Z5598,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u62 Z2356 62),Z6810,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3413,(R Z7751 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,(R (R (R Z5076 u26 26) u84 84) u90 90),Z921,Z921⟩,⟨Z1846,Z5958,Z1846,Z1846⟩,⟨(R Z2637 u52 52),Z6976,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u78 Z291 78),Z3886,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1158 71),Z5258,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2048,Z6386,Z2048,Z2048⟩,⟨(R u57 Z2946 57),Z7231,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z470,(R (R Z4274 u26 26) u90 90),Z470,Z470⟩,⟨Z1439,(R (R Z5397 u26 26) u90 90),Z1439,Z1439⟩,⟨Z2256,(R Z6721 u28 28),Z2256,Z2256⟩,⟨Z3254,(R Z7589 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4582,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u65 Z1694 65),Z5633,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2409,(R Z6839 u28 28),Z2409,Z2409⟩,⟨Z3446,Z7799,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,(R Z5128 u84 84),Z971,Z971⟩,⟨Z1899,Z6034,Z1899,Z1899⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7026,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4004,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1205 u56 56),Z5305,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2128 121),Z6478,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7274,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4310 u26 26) u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1553,Z5441,Z1553,Z1553⟩,⟨(R u107 Z2277 107),Z6745,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7623 u104 104),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4691,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1729,Z5685,Z1729,Z1729⟩,⟨Z2443,Z6860,Z2443,Z2443⟩,Z3525⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,⟨Z1079,(R Z5185 u84 84),Z1079,Z1079⟩,⟨Z1945,(R Z6130 u28 28),Z1945,Z1945⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7123 u104 104),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4142 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5344 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2180,(R Z6558 u28 28),Z2180,Z2180⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7492,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u80 Z578 80),Z4430,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R Z1603 u93 93),Z5486,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2320 u61 61),Z6772,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3355,Z7715,Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R (R Z4792 u26 26) u90 90),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1756,Z5730,Z1756,Z1756⟩,⟨(R u80 Z2499 80),Z6889,(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z877,Z4896,Z877,Z877⟩,⟨Z1818,Z5821,Z1818,Z1818⟩,⟨(R u116 Z2589 116),Z6923,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3874,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u118 118),Z5237,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1997 7),Z6270,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2864 117),Z7181,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4248,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R (R Z5372 u26 26) u90 90),Z1384,Z1384⟩,⟨(R u107 Z2234 107),Z6670,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3203 126),Z7539,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z629 78),Z4526,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u80 Z1652 80),Z5603,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u126 Z2377 126),Z6815,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3422,(R (R Z7760 u28 28) u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z932,(R (R (R Z5081 u26 26) u84 84) u90 90),Z932,Z932⟩,⟨Z1853,Z5986,Z1853,Z1853⟩,⟨(R u116 Z2645 116),Z6988,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3915,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),Z5267,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u56 56),(R Z6409 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2951 121),(R Z7248 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4284 u26 26) u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5403 u26 26) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2260,Z6727,Z2260,Z2260⟩,⟨(R Z3258 u125 125),(R Z7593 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z4623,(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R u65 Z1701 65),Z5645,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2426 u43 43),(R (R Z6843 u28 28) u104 104),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3500,(R Z7809 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5142 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u117 Z1911 117),(R Z6062 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7042,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4018,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1217 120),(R (R Z5315 u26 26) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2149,Z6502,Z2149,Z2149⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z540,Z4330,Z540,Z540⟩,⟨(R u29 Z1564 29),Z5446,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2283,Z6753,Z2283,Z2283⟩,⟨Z3319,(R Z7645 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1738,Z5692,Z1738,Z1738⟩,⟨Z2454,Z6865,Z2454,Z2454⟩,Z3546⟩⟩,⟨⟨⟨Z158,Z3825,Z158,Z158⟩,⟨(R Z1098 u30 30),(R (R Z5196 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1968,(R Z6150 u104 104),Z1968,Z1968⟩,⟨Z2825,(R Z7130 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),(R Z4162 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1355,(R (R Z5350 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2187,Z6578,Z2187,Z2187⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7502 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z582,Z4443,Z582,Z582⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5493,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2332,Z6794,Z2332,Z2332⟩,⟨Z3373,(R Z7735 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z809 80),(R (R Z4798 u26 26) u90 90),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1761,Z5737,Z1761,Z1761⟩,⟨(R u57 Z2522 57),Z6893,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z4843,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,Z5761,Z1771,Z1771⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6898,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z164,Z3854,Z164,Z164⟩,⟨Z1105,(R (R Z5202 u26 26) u90 90),Z1105,Z1105⟩,⟨(R (R Z1976 u104 104) u118 118),Z6190,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z2850 u56 56),Z7145,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4184 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R (R Z5356 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2220 107),Z6606,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7515,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z587,Z4472,Z587,Z587⟩,⟨(R u80 Z1635 80),Z5587,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2344 u125 125),Z6799,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3382,(R (R Z7743 u28 28) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5061 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1825,Z5842,Z1825,Z1825⟩,⟨Z2625,Z6931,Z2625,Z2625⟩⟩,⟨⟨(R Z268 u14 14),Z3879,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1139 7),Z5246,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z6358,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7210 u104 104),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨Z444,(R (R Z4262 u26 26) u90 90),Z444,Z444⟩,⟨Z1390,(R (R Z5380 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u107 Z2239 107),Z6706,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3211,(R Z7568 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4558,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u1 Z1668 1),Z5612,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2388 126),Z6830,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3430,Z7769,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R Z5089 u84 84),Z943,Z943⟩,⟨(R u116 Z1864 116),Z6006,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2655,(R (R Z6996 u28 28) u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z314 7),Z3982,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),Z5276,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),Z6426,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2957 121),Z7258,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z514,(R (R Z4291 u26 26) u90 90),Z514,Z514⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R Z5417 u26 26) u90 90),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R u107 Z2270 107),(R Z6738 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7600 u104 104),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4646,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1714,Z5661,Z1714,Z1714⟩,⟨(R u107 Z2433 107),Z6849,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3782,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5156 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1927,Z6098,Z1927,Z1927⟩,⟨(R u117 Z2758 117),Z7088,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4042,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R (R Z5321 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2161,Z6522,Z2161,Z2161⟩,⟨(R u57 Z3029 57),(R Z7358 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z561,Z4346,Z561,Z561⟩,⟨Z1588,Z5454,Z1588,Z1588⟩,⟨Z2295,Z6760,Z2295,Z2295⟩,⟨Z3328,(R Z7689 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z4783,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨Z1746,Z5710,Z1746,Z1746⟩,⟨(R (R Z2478 u16 16) u64 64),Z6878,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z4853,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1791 u43 43),Z5772,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2560,Z6906,Z2560,Z2560⟩⟩,⟨⟨(R Z190 u84 84),Z3861,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1113,Z5209,Z1113,Z1113⟩,⟨(R u7 Z1986 7),Z6210,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7154,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4206,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1372,(R (R Z5362 u26 26) u90 90),Z1372,Z1372⟩,⟨(R u107 Z2224 107),Z6626,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u116 Z3115 116),(R Z7522 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u80 Z591 80),Z4486,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u80 Z1642 80),Z5592,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2348,Z6807,Z2348,Z2348⟩,⟨Z3388,(R Z7748 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z915 u90 90),(R Z5072 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1833,Z5856,Z1833,Z1833⟩,⟨Z2633,Z6964,Z2633,Z2633⟩⟩,⟨⟨(R u78 Z288 78),Z3883,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u7 Z1146 7),Z5251,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,Z6374,Z2041,Z2041⟩,⟨(R u57 Z2940 57),(R Z7222 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z463 u14 14) u26 26),(R (R Z4267 u26 26) u90 90),(R (R Z463 u14 14) u26 26),(R (R Z463 u14 14) u26 26)⟩,⟨Z1426,(R (R Z5392 u26 26) u90 90),Z1426,Z1426⟩,⟨Z2253,Z6718,Z2253,Z2253⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7583 u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z684 78),Z4564,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u1 Z1675 1),Z5626,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6834 u104 104),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3441,Z7778,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R Z5120 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1894 u53 53),Z6026,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7016,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u71 Z319 71),Z3990,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1193,Z5297,Z1193,Z1193⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6446,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7268,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4306 u26 26) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 Z1541 126),Z5436,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2274 107),Z6742,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3302 126),(R Z7613 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4666,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,Z5666,Z1724,Z1724⟩,⟨(R u107 Z2439 107),Z6856,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3789,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1070 u93 93),(R Z5173 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1937,Z6118,Z1937,Z1937⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7102 u104 104),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R (R Z5340 u26 26) u90 90),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2173,(R Z6546 u28 28),Z2173,Z2173⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7388 u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z574,Z4366,Z574,Z574⟩,⟨(R Z1600 u93 93),Z5471,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2316 u61 61),Z6768,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3351,Z7698,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R (R Z4788 u26 26) u90 90),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1752,Z5716,Z1752,Z1752⟩,⟨(R u80 Z2487 80),Z6885,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3656,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),Z4867,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1805 107),Z5788,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2584 u52 52),Z6919,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u118 118),Z5221,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1993 7),Z6230,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2860 120),(R Z7163 u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4227,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1377,(R (R Z5367 u26 26) u90 90),Z1377,Z1377⟩,⟨(R u107 Z2230 107),Z6650,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z7527 u28 28),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u29 Z615 29),Z4510,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u80 Z1649 80),Z5600,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u62 Z2360 62),Z6811,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3415,(R Z7753 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z922,(R (R (R Z5077 u26 26) u84 84) u90 90),Z922,Z922⟩,⟨(R u116 Z1847 116),Z5962,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2640 116),Z6978,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z292,Z3895,Z292,Z292⟩,⟨(R u71 Z1161 71),Z5260,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,Z6390,Z2052,Z2052⟩,⟨(R u57 Z2947 57),Z7241,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4275 u26 26) u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5398 u26 26) u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2257,Z6723,Z2257,Z2257⟩,⟨Z3255,(R Z7590 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z4584,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R u65 Z1695 65),Z5636,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2411,(R Z6840 u28 28),Z2411,Z2411⟩,⟨Z3447,Z7800,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,(R Z5132 u84 84),Z973,Z973⟩,⟨(R u117 Z1900 117),Z6046,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7027 u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4006,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1206 u56 56),Z5306,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2136,Z6490,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7283 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4311 u26 26) u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u29 Z1554 29),Z5442,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u107 Z2278 107),Z6747,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 Z3306 126),(R Z7633 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4702,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1732,Z5686,Z1732,Z1732⟩,⟨(R u107 Z2444 107),Z6862,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3528⟩⟩,⟨⟨⟨Z153,Z3822,Z153,Z153⟩,⟨Z1082,(R Z5192 u84 84),Z1082,Z1082⟩,⟨Z1949,Z6134,Z1949,Z1949⟩,⟨(R u62 Z2789 62),Z7124,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4146 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,(R (R Z5345 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2183,(R Z6566 u28 28),Z2183,Z2183⟩,⟨(R u121 Z3057 121),Z7494,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u80 Z579 80),Z4432,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1604,Z5487,Z1604,Z1604⟩,⟨Z2323,Z6775,Z2323,Z2323⟩,⟨Z3357,(R Z7723 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R (R Z4793 u26 26) u90 90),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1758,Z5731,Z1758,Z1758⟩,⟨(R Z2501 u104 104),Z6890,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u26 26),Z4897,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1819,Z5822,Z1819,Z1819⟩,⟨(R u116 Z2590 116),Z6924,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3875,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,Z5239,Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z6278,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2865 117),Z7202,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4251,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,(R (R Z5374 u26 26) u90 90),Z1385,Z1385⟩,⟨(R u107 Z2235 107),(R Z6674 u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3205 126),Z7542,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4528,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1654,Z5606,Z1654,Z1654⟩,⟨(R u126 Z2380 126),Z6818,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3424,(R (R Z7762 u28 28) u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,(R (R (R Z5082 u26 26) u84 84) u90 90),Z935,Z935⟩,⟨(R u116 Z1854 116),(R Z5990 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2646 116),(R Z6992 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3931,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z5269,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2056 u56 56),(R Z6410 u28 28),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2952 121),(R Z7249 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4285 u26 26) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1445 u84 84),(R (R Z5406 u26 26) u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2261,Z6731,Z2261,Z2261⟩,⟨(R Z3259 u125 125),(R Z7594 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u78 Z695 78),Z4624,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1703 65),Z5646,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2427 u43 43),(R Z6844 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3501,(R Z7823 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3775,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5146 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u117 Z1914 117),Z6074,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u116 Z2706 116),(R Z7043 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4022,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,(R (R Z5316 u26 26) u90 90),Z1222,Z1222⟩,⟨Z2151,Z6506,Z2151,Z2151⟩,⟨Z3018,Z7337,Z3018,Z3018⟩⟩,⟨⟨Z546,Z4332,Z546,Z546⟩,⟨(R u29 Z1566 29),Z5447,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2284,(R Z6754 u28 28),Z2284,Z2284⟩,⟨Z3321,(R (R Z7647 u28 28) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4768 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1739,Z5696,Z1739,Z1739⟩,⟨Z2455,Z6866,Z2455,Z2455⟩,Z3547⟩⟩,⟨⟨⟨Z159,Z3830,Z159,Z159⟩,⟨(R Z1101 u30 30),(R (R Z5197 u26 26) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6154,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2842,(R (R Z7132 u28 28) u104 104),Z2842,Z2842⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4166 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1358,(R (R Z5351 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2188,(R Z6582 u104 104),Z2188,Z2188⟩,⟨Z3071,Z7503,Z3071,Z3071⟩⟩,⟨⟨(R u80 Z583 80),Z4444,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5498,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2334,Z6795,Z2334,Z2334⟩,⟨Z3375,(R (R Z7736 u28 28) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z811,Z4826,Z811,Z811⟩,⟨Z1762,Z5741,Z1762,Z1762⟩,⟨(R u121 Z2535 121),Z6894,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37522 ok37522)
