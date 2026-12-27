import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s29444 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1785946) (lf 155653) (lf 155653)) (node (lf 3288719399) (lf 7822320309438543102010) (lf 3288719399) (lf 3288719399)) (node (lf 121509793849485) (lf 1044939579503476798) (lf 121509793849485) (lf 121509793849485)) (lf 16040681643)) (node (node (lf 1433759) (lf 126454307012636) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925142) (lf 8486484176279750525014) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14430134419) (lf 1693419988264583272)) (node (node (lf 837756402579759250) (lf 123156845821996) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4765294659) (lf 8191029985643268849676) (lf 4765294659) (lf 4765294659)) (lf 6510321693) (lf 3162395)) (node (node (lf 15235063971) (lf 8265006130714777223212) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 7453277321781414592534) (lf 1646665) (lf 1646665)) (lf 107598678076773038304280644) (lf 3277145))) (node (node (node (lf 1409359877) (lf 117659958689846) (lf 1409359877) (lf 1409359877)) (node (lf 12819226791) (lf 7527172407557188288576) (lf 12819226791) (lf 12819226791)) (node (lf 5436465223) (lf 7674737355146901635140) (lf 5436465223) (lf 5436465223)) (lf 1941677)) (node (node (lf 10805715085) (lf 8264961085922410414108) (lf 10805715085) (lf 10805715085)) (node (lf 104466155454618) (lf 7231754255613330292744) (lf 104466155454618) (lf 104466155454618)) (lf 122609976631495) (lf 17181802716)) (node (node (lf 120956816408716) (lf 125356808634426) (lf 120956816408716) (lf 120956816408716)) (node (lf 55530505183301) (lf 936849886958714892) (lf 55530505183301) (lf 55530505183301)) (lf 6510338139) (lf 3309863)) (node (node (lf 1368103) (lf 8043744281021662281772) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 7674755344256643710998) (lf 57729259970569) (lf 57729259970569)) (lf 61029942616103) (lf 3457383))) (node (node (node (lf 145140366835721) (lf 123158724870216) (lf 145140366835721) (lf 145140366835721)) (node (lf 1532083) (lf 8265060189303468556360) (lf 1532083) (lf 1532083)) (lf 14966972615) (lf 1657385143260282928)) (node (node (lf 14161207443) (lf 8412580074508629049372) (lf 14161207443) (lf 14161207443)) (node (lf 4228309039) (lf 891813890416492552) (lf 4228309039) (lf 4228309039)) (lf 6510272585) (lf 3350935)) (node (node (lf 14966595743) (lf 126457528238156) (lf 14966595743) (lf 14966595743)) (node (lf 125907571875973) (lf 891797393312530452) (lf 125907571875973) (lf 125907571875973)) (lf 1843297) (lf 3359035)) (node (node (lf 1342104577880981547) (lf 8043645207327418089526) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 936859236700815496) (lf 7674701306558673305632) (lf 936859236700815496) (lf 936859236700815496)) (lf 131407143297191) (lf 3187075))) (node (node (node (lf 112711552966797) (lf 126458199326806) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512784544503578646) (lf 9150611991234194735176) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1008921229322191048) (lf 991351)) (node (node (lf 117659959222418) (lf 8265096193911231774748) (lf 117659959222418) (lf 117659959222418)) (node (lf 11806208975238779502624) (lf 765688905285664780) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 122610379350171) (lf 3162383)) (node (node (lf 106113677893777) (lf 136354877866086) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736550504451858498) (lf 936859778536783892) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 9445746397716005126304) (lf 3211591)) (node (node (lf 90673421238059478307651620) (lf 8486457137089800208438) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504387) (lf 8191210146121038413866) (lf 14698504387) (lf 14698504387)) (lf 8121032777) (lf 102265050841116)))) (node (node (node (node (lf 548883) (lf 2031736) (lf 548883) (lf 548883)) (node (lf 4228243499) (lf 9150485882748046737466) (lf 4228243499) (lf 4228243499)) (node (lf 121510062301325) (lf 1044942878038360132) (lf 121510062301325) (lf 121510062301325)) (lf 130857723052202)) (node (node (lf 1187857) (lf 7379472334386467536924) (lf 1187857) (lf 1187857)) (node (lf 136902151184567) (lf 9150593986731289870426) (lf 136902151184567) (lf 136902151184567)) (lf 1744981) (lf 140754200477928)) (node (node (lf 981886983952621714) (lf 105565330604086) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 13624713411) (lf 7674539165976971395084) (lf 13624713411) (lf 13624713411)) (lf 15101305051) (lf 3293467)) (node (node (lf 12013887651) (lf 7822320301741961707564) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 8781442895090918227990) (lf 40136939708425) (lf 40136939708425)) (lf 125909316706469) (lf 3440987))) (node (node (node (lf 9463472261) (lf 112162668904506) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 8412616123096857378880) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 8781560015069509140550) (lf 6375989323) (lf 6375989323)) (lf 1957999)) (node (node (lf 11879456905) (lf 7822257242551085383708) (lf 11879456905) (lf 11879456905)) (node (lf 4362575931) (lf 720650709317615624) (lf 4362575931) (lf 4362575931)) (lf 122609976533143) (lf 210014640521278)) (node (node (lf 2214846487) (lf 119859653066816) (lf 2214846487) (lf 2214846487)) (node (lf 97926681115941660810297348) (lf 8560181039900245147660) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 105784551419033653416149022) (lf 3244331)) (node (node (lf 1324114369164197927) (lf 7084387493895012302902) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 7047028745) (lf 8560289131788860375062) (lf 7047028745) (lf 7047028745)) (lf 128108608643271) (lf 3408241))) (node (node (node (lf 13422895236) (lf 116561923440716) (lf 13422895236) (lf 13422895236)) (node (lf 12282388643) (lf 8412670170690432434248) (lf 12282388643) (lf 12282388643)) (lf 1712209) (lf 811059)) (node (node (lf 1243008891726479364) (lf 7896107269240841109532) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015911309471) (lf 7305766411889671651336) (lf 105015911309471) (lf 105015911309471)) (lf 8120967253) (lf 3383707)) (node (node (lf 12819095703) (lf 126458065109076) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182341) (lf 936836688792256532) (lf 125908377182341) (lf 125908377182341)) (lf 53332689952801) (lf 3277119)) (node (node (lf 11611234467) (lf 7896107283534492270646) (lf 11611234467) (lf 11611234467)) (node (lf 1044949476249731208) (lf 7453376406470775062560) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 8781695141208057757862) (lf 3416479))) (node (node (node (lf 918828892453732493) (lf 136354475212896) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105015777091751) (lf 8412670172889455689804) (lf 105015777091751) (lf 105015777091751)) (lf 1008921229322158224) (lf 974951)) (node (node (lf 50031738724379) (lf 8265123215508996046876) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691323553) (lf 882782497342128140) (lf 106115691323553) (lf 106115691323553)) (lf 999920078253867210) (lf 3293455)) (node (node (lf 864779649745649808) (lf 7822239236948668891180) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 118210990497987) (lf 6493947550754970746902) (lf 118210990497987) (lf 118210990497987)) (lf 6913040483) (lf 3342663)) (node (node (lf 95119232770189) (lf 8412724203990356328502) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 855785096081817648) (lf 44535388921869) (lf 44535388921869)) (lf 136904835915977) (lf 117658213859356)))) (node (node (node (node (lf 1335429) (lf 117659287601196) (lf 1335429) (lf 1335429)) (node (lf 7449600047) (lf 8486421110491804434490) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898132676) (lf 1044949475108126800) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 893029)) (node (node (lf 5435957261) (lf 8412490002516081475612) (lf 5435957261) (lf 5435957261)) (node (lf 34638710399003) (lf 114361558278224) (lf 34638710399003) (lf 34638710399003)) (lf 14295908548) (lf 140754200363192)) (node (node (lf 33537319477275) (lf 123157516910646) (lf 33537319477275) (lf 33537319477275)) (node (lf 14161600707) (lf 7010501415318493364236) (lf 14161600707) (lf 14161600707)) (lf 15101305045) (lf 3244321)) (node (node (lf 10773348923200854310916) (lf 8486403088396713525292) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047028807) (lf 7453340372176197894166) (lf 7047028807) (lf 7047028807)) (lf 130307497435301) (lf 3342687))) (node (node (node (lf 13221601413) (lf 123157785346106) (lf 13221601413) (lf 13221601413)) (node (lf 106114751766673) (lf 8043699256020504772672) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449862223) (lf 8560289160376162697290) (lf 7449862223) (lf 7449862223)) (lf 16040911023)) (node (node (lf 14027202705) (lf 8412553052910864777244) (lf 14027202705) (lf 14027202705)) (node (lf 4362575901) (lf 5903651732698609958920) (lf 4362575901) (lf 4362575901)) (lf 999917328870719638) (lf 141303889002688)) (node (node (lf 4228112411) (lf 123158724870216) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 8560289126291302236172) (lf 117111747289283) (lf 117111747289283)) (lf 123710025162911) (lf 3457325)) (node (node (lf 100067236438178) (lf 7896044233139708969014) (lf 100067236438178) (lf 100067236438178)) (node (lf 128107132035271) (lf 8191075029336124031002) (lf 128107132035271) (lf 128107132035271)) (lf 135805324288199) (lf 3359091))) (node (node (node (lf 9887652997286160605188) (lf 117661971955796) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12416606373) (lf 8265105225299742343240) (lf 12416606373) (lf 12416606373)) (lf 101553310987325458780586000) (lf 2023603)) (node (node (lf 1252047977422446610) (lf 8486403079600620503068) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 864796144299262110) (lf 7674737322161552801800) (lf 864796144299262110) (lf 864796144299262110)) (lf 1549304248956272712) (lf 3260681)) (node (node (lf 1318945) (lf 123159932829786) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 114361557975060) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 123710025212113) (lf 3408193)) (node (node (lf 837765199746654370) (lf 8486403093894271664182) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1486237360290627659) (lf 8560226086891635212320) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1908841) (lf 3539325))) (node (node (node (lf 647185) (lf 105563585773596) (lf 647185) (lf 647185)) (node (lf 135802102669463) (lf 8412724216084984234060) (lf 135802102669463) (lf 135802102669463)) (lf 6107603027) (lf 16712130791)) (node (node (lf 10404369013426501148690) (lf 100067101294636) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 141300197695649) (lf 999876089398591500) (lf 141300197695649) (lf 141300197695649)) (lf 999919527894007962) (lf 3227925)) (node (node (lf 1008911880453062800) (lf 7084387488397454164012) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 127008023060679) (lf 8559982887014198624278) (lf 127008023060679) (lf 127008023060679)) (lf 15369789603) (lf 3293515)) (node (node (lf 130303739076749) (lf 7527136375461634375738) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 8560145030894435418160) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1117020816129425608) (lf 1409068)))) (node (node (node (node (lf 1597603) (lf 126455380754476) (lf 1597603) (lf 1597603)) (node (lf 16040468655) (lf 8486457139288823463994) (lf 16040468655) (lf 16040468655)) (node (lf 8707854107422429315212) (lf 8560172060188781084734) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7315693613)) (node (node (lf 3288604689) (lf 7379517370382741323804) (lf 3288604689) (lf 3288604689)) (node (lf 105015911276699) (lf 5903588682303826657288) (lf 105015911276699) (lf 105015911276699)) (lf 6376054855) (lf 1711431637323710524)) (node (node (lf 88521223397517) (lf 112162668904506) (lf 88521223397517) (lf 88521223397517)) (node (lf 8338874188302428700867) (lf 8781442889593360089100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 14832803997) (lf 3162407)) (node (node (lf 11611185285) (lf 8412634126500250615852) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874309) (lf 8781505945485701529622) (lf 57729796874309) (lf 57729796874309)) (lf 1062975421309026468) (lf 3391845))) (node (node (node (lf 145136608681988) (lf 112163608428616) (lf 145136608681988) (lf 145136608681988)) (node (lf 105564995960976) (lf 8412670166292385923136) (lf 105564995960976) (lf 105564995960976)) (lf 16040730831) (lf 7449747505)) (node (node (lf 1812111379) (lf 7822284264148849655836) (lf 1812111379) (lf 1812111379)) (node (lf 4362592315) (lf 7453277314084833198088) (lf 4362592315) (lf 4362592315)) (lf 9076798001593970114710) (lf 3227907)) (node (node (lf 6375858207) (lf 116561923440716) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 936831191234035732) (lf 125907840344261) (lf 125907840344261)) (lf 1008928926708973726) (lf 3359031)) (node (node (lf 1035927981531652258) (lf 7379562420672666271798) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912455598217) (lf 7453376403172240179226) (lf 114912455598217) (lf 114912455598217)) (lf 131407143526567) (lf 3424633))) (node (node (node (lf 112711552868493) (lf 136353669906516) (lf 112711552868493) (lf 112711552868493)) (node (lf 1507492) (lf 9150566955237920948296) (lf 1507492) (lf 1507492)) (lf 123709085556937) (lf 135255098540210)) (node (node (lf 118209782145171) (lf 8043699236229295472668) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356260913) (lf 693631310173995020) (lf 35738356260913) (lf 35738356260913)) (lf 12765570287955625000986) (lf 3195149)) (node (node (lf 10625756967207516225552) (lf 126458870415456) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630151028807) (lf 909835981346619412) (lf 56630151028807) (lf 56630151028807)) (lf 141302345375905) (lf 3547567)) (node (node (lf 26941055131661) (lf 8265060179407863906358) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410282221763) (lf 936849888703545382) (lf 120410282221763) (lf 120410282221763)) (lf 7047274569) (lf 3441023))) (node (node (node (lf 1216014783430770704) (lf 117658213859356) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 105015642742935) (lf 8412697198885266473044) (lf 105015642742935) (lf 105015642742935)) (lf 14295916739) (lf 16577781943)) (node (node (lf 120407060603027) (lf 112161729380396) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027620231119008) (lf 7010438364923710062604) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 6241869901) (lf 3227927)) (node (node (lf 2886000675) (lf 8412553061706957799468) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177416278210) (lf 8191075027137100775446) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1859779) (lf 3178833)) (node (node (lf 1062944631225090188) (lf 8265006138411358617658) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082829) (lf 8560181059691454447664) (lf 114912724082829) (lf 114912724082829)) (lf 16040960203) (lf 1638472))))) (node (node (node (node (node (lf 286725) (lf 1835104) (lf 286725) (lf 286725)) (node (lf 4228259887) (lf 7896107285733515526202) (lf 4228259887) (lf 4228259887)) (node (lf 121510062301381) (lf 1071961177267748926) (lf 121510062301381) (lf 121510062301381)) (lf 15235375275)) (node (node (lf 1695903) (lf 6715389547731715719196) (lf 1695903) (lf 1695903)) (node (lf 9076626847213796245654) (lf 8486511197877514797142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14698569923) (lf 141303956299961)) (node (node (lf 981871590655615122) (lf 125355869110316) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 5033730115) (lf 8559964867118130970636) (lf 5033730115) (lf 5033730115)) (lf 6241820749) (lf 3195163)) (node (node (lf 11476983971) (lf 8412580083304722071596) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 7674638250666331865110) (lf 44535120453701) (lf 44535120453701)) (lf 107598678076773038304280612) (lf 3342681))) (node (node (node (lf 2483101701) (lf 123157516910646) (lf 2483101701) (lf 2483101701)) (node (lf 16040452263) (lf 7822320312737077985344) (lf 16040452263) (lf 16040452263)) (node (lf 6376005711) (lf 8560181070686570725444) (lf 6376005711) (lf 6376005711)) (lf 15906676941)) (node (node (lf 11879456909) (lf 8486322014807327686684) (lf 11879456909) (lf 11879456909)) (node (lf 104466155389082) (lf 7453115184498247565320) (lf 104466155389082) (lf 104466155389082)) (lf 122609976631447) (lf 7449862207)) (node (node (lf 120957017759884) (lf 126456320278586) (lf 120957017759884) (lf 120957017759884)) (node (lf 55531042054213) (lf 999900281742016524) (lf 55531042054213) (lf 55531042054213)) (lf 6510338135) (lf 3326247)) (node (node (lf 56628540203047) (lf 8265123224305089069100) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047094345) (lf 8560199059796312801302) (lf 7047094345) (lf 7047094345)) (lf 57731273252903) (lf 3342697))) (node (node (node (lf 9664798852) (lf 125357748158536) (lf 9664798852) (lf 9664798852)) (node (lf 1466531) (lf 9150503904843137646664) (lf 1466531) (lf 1466531)) (lf 16040714439) (lf 1657384043480219696)) (node (node (lf 12013756563) (lf 8486367050803601473564) (lf 12013756563) (lf 12013756563)) (node (lf 96111964126363120197550110) (lf 936849886690279432) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 8120967255) (lf 3449251)) (node (node (lf 10671579287) (lf 119860995244116) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 936833390257324052) (lf 125908377247941) (lf 125908377247941)) (lf 6510338141) (lf 3391803)) (node (node (lf 1342104577880973346) (lf 9150449851752004452406) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 8560226109437932765320) (lf 8191210140623480274976) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 135805189808295) (lf 3219847))) (node (node (node (lf 774704907479523460) (lf 136353804124246) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 105015777091763) (lf 9150620998433449492552) (lf 105015777091763) (lf 105015777091763)) (lf 8265082710607389065360) (lf 8121147495)) (node (node (lf 117659959279767) (lf 8412670146501176623132) (lf 117659959279767) (lf 117659959279767)) (node (lf 106115691389105) (lf 792710503452540940) (lf 106115691389105) (lf 106115691389105)) (lf 122610245066955) (lf 3211535)) (node (node (lf 123705863938193) (lf 6863008545114027376684) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736550504854519879) (lf 1044949469739221012) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 1153045214564843680) (lf 3227975)) (node (node (lf 90673421238057828838834188) (lf 9150539923744552026166) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 981897982156300482) (lf 7453376411968333201450) (lf 981897982156300482) (lf 981897982156300482)) (lf 13282196222757368004680) (lf 105563585773596)))) (node (node (node (node (lf 548899) (lf 109962706092076) (lf 548899) (lf 548899)) (node (lf 7449468971) (lf 7822338323837052616762) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323533) (lf 936857586492899398) (lf 130306155323533) (lf 130306155323533)) (lf 129757540335786)) (node (node (lf 1140957193) (lf 7822194192156302082076) (lf 1140957193) (lf 1140957193)) (node (lf 16711688377) (lf 9150621013826612281444) (lf 16711688377) (lf 16711688377)) (lf 5704818709) (lf 1153058410315186360)) (node (node (lf 1286173) (lf 112162400469046) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 7010483400919983849484) (lf 14161584323) (lf 14161584323)) (lf 14832853205) (lf 3326235)) (node (node (lf 15235113123) (lf 8043681230626878980140) (lf 15235113123) (lf 15235113123)) (node (lf 5436416071) (lf 936849887629803542) (lf 5436416071) (lf 5436416071)) (lf 130307766132933) (lf 3162463))) (node (node (node (lf 11074084997) (lf 116560715481146) (lf 11074084997) (lf 11074084997)) (node (lf 4362477613) (lf 8486403099391829803072) (lf 4362477613) (lf 4362477613)) (node (lf 7449731147) (lf 8560226107782356140102) (lf 7449731147) (lf 7449731147)) (lf 909415)) (node (node (lf 14026940553) (lf 7896044218846057807900) (lf 14026940553) (lf 14026940553)) (node (lf 4094124077) (lf 747672307484491784) (lf 4094124077) (lf 4094124077)) (lf 135804653068439) (lf 17249018081)) (node (node (lf 4228128799) (lf 125357211287616) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342723) (lf 8781559983183671934988) (lf 112713432342723) (lf 112713432342723)) (lf 123710025195735) (lf 3260715)) (node (node (lf 10847144912193109418018) (lf 7379535399074901999670) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 114912455614661) (lf 7010483408616565243930) (lf 114912455614661) (lf 114912455614661)) (lf 128108608643239) (lf 3441009))) (node (node (node (lf 13422952585) (lf 123158993305676) (lf 13422952585) (lf 13422952585)) (node (lf 12282388627) (lf 8486457146985404858440) (lf 12282388627) (lf 12282388627)) (lf 5436448841) (lf 13651122103079349665842)) (node (node (lf 1237015) (lf 8043681221830785957916) (lf 1237015) (lf 1237015)) (node (lf 7084410014100092207262) (lf 7305793433487435923464) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 8120868937) (lf 3178761)) (node (node (lf 14966579351) (lf 136353669906516) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172896167502018) (lf 1044923081459761172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 6510321697) (lf 3309887)) (node (node (lf 12550774955) (lf 8043681236124437119030) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 7674737335355692335136) (lf 1663051) (lf 1663051)) (lf 9076843046387410583718) (lf 3441021))) (node (node (node (lf 918828892453707908) (lf 94568469331996) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015777091735) (lf 9150539935839179931724) (lf 105015777091735) (lf 105015777091735)) (lf 1008921229187940496) (lf 974935)) (node (node (lf 50031738740763) (lf 8486484144393913319452) (lf 50031738740763) (lf 50031738740763)) (node (lf 141300197744801) (lf 891789696731086860) (lf 141300197744801) (lf 141300197744801)) (lf 999920078253867162) (lf 3326223)) (node (node (lf 1008894837821505680) (lf 8043600165833586163756) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127007083520195) (lf 7010456384819777716246) (lf 127007083520195) (lf 127007083520195)) (lf 15504023779) (lf 3162443)) (node (node (lf 130303739125925) (lf 8486511180285328752694) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 936849889374634032) (lf 42336231399437) (lf 42336231399437)) (lf 136904835899593) (lf 123155772080156)))) (node (node (node (node (lf 1597573) (lf 119858310889516) (lf 1597573) (lf 1597573)) (node (lf 11879702699) (lf 8043735281518988918842) (lf 11879702699) (lf 11879702699)) (node (lf 8117504253868195217548) (lf 1071971072872398928) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 893005)) (node (node (lf 2214731785) (lf 8486276978811053899804) (lf 2214731785) (lf 2214731785)) (node (lf 34638576050203) (lf 630578715964833800) (lf 34638576050203) (lf 34638576050203)) (lf 120960574963908) (lf 893021)) (node (node (lf 51129505521691) (lf 125356540198966) (lf 51129505521691) (lf 51129505521691)) (node (lf 15235342531) (lf 6494019602851450667020) (lf 15235342531) (lf 15235342531)) (lf 15101305037) (lf 3277089)) (node (node (lf 11611185315) (lf 9150485875051465343020) (lf 11611185315) (lf 11611185315)) (node (lf 4899528713) (lf 7674701301061115166742) (lf 4899528713) (lf 4899528713)) (lf 1062977070778040516) (lf 3408225))) (node (node (node (lf 13221798021) (lf 125356808634426) (lf 13221798021) (lf 13221798021)) (node (lf 864788446912544912) (lf 8265060184905422045248) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027448523) (lf 8781695128555888640080) (lf 14027448523) (lf 14027448523)) (lf 131407076245678)) (node (node (lf 7674638256168252833928) (lf 8486340029205837201436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094009373) (lf 7231889363602151653384) (lf 4094009373) (lf 4094009373)) (lf 1108007568553951382) (lf 3162371)) (node (node (lf 6375596059) (lf 125357748158536) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 8781695091172493295628) (lf 125907840311491) (lf 125907840311491)) (lf 122610245099679) (lf 3178801)) (node (node (lf 126455515504802) (lf 8043618185729653817398) (lf 126455515504802) (lf 126455515504802)) (node (lf 114912455614601) (lf 6494019610548032061466) (lf 114912455614601) (lf 114912455614601)) (lf 135805324288167) (lf 3252619))) (node (node (node (lf 9887797112474236461060) (lf 123159530176596) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12349489316) (lf 8412679177889687191624) (lf 12349489316) (lf 12349489316)) (lf 114912858317001) (lf 1859795)) (node (node (lf 1252047979033059346) (lf 9150485866255372320796) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 864796144030826654) (lf 8560181037701221892104) (lf 864796144030826654) (lf 864796144030826654)) (lf 1794139) (lf 3293449)) (node (node (lf 53330676293661) (lf 125358956118106) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172895966150788) (lf 1044939574134423572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 141302345490641) (lf 3440961)) (node (node (lf 1417261) (lf 9150485880549023481910) (lf 1417261) (lf 1417261)) (node (lf 1486237360290619458) (lf 8781587015776552484896) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 7047274597) (lf 3359103))) (node (node (node (lf 385055) (lf 109961632350236) (lf 385055) (lf 385055)) (node (lf 105015642841255) (lf 8486511192379956658252) (lf 105015642841255) (lf 105015642841255)) (lf 6107619411) (lf 16712130775)) (node (node (lf 102815008792731) (lf 102266124582956) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197630113) (lf 1044912086343385100) (lf 141300197630113) (lf 141300197630113)) (lf 1810525) (lf 3277077)) (node (node (lf 1335331) (lf 7822257251347178405932) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 6493974572352735019030) (lf 127008023044291) (lf 127008023044291)) (lf 1892579) (lf 3342667)) (node (node (lf 792728653582860428) (lf 7822284280641524072506) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082885) (lf 7453376415266868084784) (lf 114912724082885) (lf 114912724082885)) (lf 136355080093896) (lf 1490998)))) (node (node (node (node (lf 106663500726404) (lf 136350985551916) (lf 106663500726404) (lf 106663500726404)) (node (lf 11745452199) (lf 8265123232001670463546) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898083468) (lf 7674737351848366751806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7315497005)) (node (node (lf 5436088337) (lf 7527091322972686172188) (lf 5436088337) (lf 5436088337)) (node (lf 105015911211163) (lf 6124949611188743929864) (lf 105015911211163) (lf 105015911211163)) (lf 6376054807) (lf 2105581)) (node (node (lf 87971467575436) (lf 116560715481146) (lf 87971467575436) (lf 87971467575436)) (node (lf 1613893) (lf 855785093665898508) (lf 1613893) (lf 1613893)) (lf 14832738461) (lf 3211559)) (node (node (lf 15369347237) (lf 8043735273822407524396) (lf 15369347237) (lf 15369347237)) (node (lf 44535120437257) (lf 7453367393773962166294) (lf 44535120437257) (lf 44535120437257)) (lf 1062977070777794724) (lf 3424613))) (node (node (node (lf 1188989885118226436) (lf 116561655005256) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 105564995944592) (lf 8486484164185122619456) (lf 105564995944592) (lf 105564995944592)) (lf 13893198023) (lf 7047094321)) (node (node (lf 1812127763) (lf 7896071240443822080028) (lf 1812127763) (lf 1812127763)) (node (lf 4362592311) (lf 7674638242969750470664) (lf 4362592311) (lf 4362592311)) (lf 6510272597) (lf 3252619)) (node (node (lf 10805829787) (lf 117661435084876) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342661) (lf 999881586956746772) (lf 112713432342661) (lf 112713432342661)) (lf 1008928926708908190) (lf 3408183)) (node (node (lf 1400875) (lf 7527136373262611120182) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 7674611234566125731872) (lf 128106595131529) (lf 128106595131529)) (lf 127008828350631) (lf 3449251))) (node (node (node (lf 95118293049477) (lf 119861129461846) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 8412724213885960978504) (lf 1499191) (lf 1499191)) (lf 114912724066449) (lf 991349)) (node (node (lf 118209782210711) (lf 8265060165114212745244) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356162593) (lf 720652908340871180) (lf 35738356162593) (lf 35738356162593)) (lf 12765570287955624935450) (lf 3244301)) (node (node (lf 106113677910173) (lf 136354475212896) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630687899719) (lf 936857579513495572) (lf 56630687899719) (lf 56630687899719)) (lf 1153045214564942032) (lf 3195205)) (node (node (lf 59926672416811) (lf 8043735279319965663286) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980291) (lf 1044936279760633894) (lf 13758980291) (lf 13758980291)) (lf 8121032805) (lf 3539327))) (node (node (node (lf 1302673) (lf 119857237147676) (lf 1302673) (lf 1302673)) (node (lf 135802505322663) (lf 9150566961834990714964) (lf 135802505322663) (lf 135802505322663)) (lf 14295916691) (lf 16577650871)) (node (node (lf 120409073885339) (lf 116559775957036) (lf 120409073885339) (lf 120409073885339)) (node (lf 1153027620231053472) (lf 7231799293808627335180) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 6241869853) (lf 3277079)) (node (node (lf 11208532131) (lf 8486340038001930223660) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575462789314) (lf 8560009908611962896406) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1859747) (lf 3211601)) (node (node (lf 1062946280693858444) (lf 8412580091001303466042) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121509793849541) (lf 8560226095687728234544) (lf 121509793849541) (lf 121509793849541)) (lf 15906660555) (lf 1671244))))) (node (node (node (node (node (lf 548869) (lf 1867876) (lf 548869) (lf 548869)) (node (lf 7449485359) (lf 8265042167208377647162) (lf 7449485359) (lf 7449485359)) (node (lf 130306155323589) (lf 909834889216999492) (lf 130306155323589) (lf 130306155323589)) (lf 130857723248842)) (node (node (lf 1695919) (lf 6862963500321660567580) (lf 1695919) (lf 1695919)) (node (lf 12953526455) (lf 8412724223781565628506) (lf 12953526455) (lf 12953526455)) (lf 14698569875) (lf 136905775456441)) (node (node (lf 981886983952629915) (lf 126455380754476) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 5033746499) (lf 7010456379322219577356) (lf 5033746499) (lf 5033746499)) (lf 6241820701) (lf 3244315)) (node (node (lf 12013854883) (lf 8486367059599694495788) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 8191147084731138834454) (lf 4899528773) (lf 4899528773)) (lf 107598678076773038304034852) (lf 3359067))) (node (node (node (lf 4630585349) (lf 105565599039546) (lf 4630585349) (lf 4630585349)) (node (lf 16040583343) (lf 8043681241621995257920) (lf 16040583343) (lf 16040583343)) (node (lf 7449747535) (lf 8560226106682844512324) (lf 7449747535) (lf 7449747535)) (lf 15906676909)) (node (node (lf 14026940557) (lf 7084387479601361141788) (lf 14026940557) (lf 14026940557)) (node (lf 102816283967642) (lf 7674476113383164837896) (lf 102816283967642) (lf 102816283967642)) (lf 118211661586583) (lf 210014640652382)) (node (node (lf 1302559) (lf 112163071557696) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 8191210129628363997196) (lf 55531042086981) (lf 55531042086981)) (lf 6376087639) (lf 3162411)) (node (node (lf 1324087980348203042) (lf 8412724198492798189612) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 5436416009) (lf 8560226081394077073430) (lf 5436416009) (lf 5436416009)) (lf 61029808136231) (lf 3285391))) (node (node (node (lf 109960827576452) (lf 126457259802696) (lf 109960827576452) (lf 109960827576452)) (node (lf 1466515) (lf 8043735289215570313288) (lf 1466515) (lf 1466515)) (lf 16040845519) (lf 974947)) (node (node (lf 14161240211) (lf 7527172387765978988572) (lf 14161240211) (lf 14161240211)) (node (lf 106115691405487) (lf 1044936277747367944) (lf 106115691405487) (lf 106115691405487)) (lf 8120885321) (lf 3482023)) (node (node (lf 12819095707) (lf 123159530176596) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 855771894291628052) (lf 117111747289221) (lf 117111747289221)) (lf 6510338129) (lf 3522875)) (node (node (lf 11745468587) (lf 7527172402059630149686) (lf 11745468587) (lf 11745468587)) (node (lf 1044945627757707400) (lf 7674728328156437577760) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9076870068535266394310) (lf 3375485))) (node (node (node (lf 918820095555379332) (lf 123159932829786) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101717107957927) (lf 8043735291414593568844) (lf 101717107957927) (lf 101717107957927)) (lf 941365585509941392) (lf 8121147479)) (node (node (lf 963870386419851410) (lf 8486457122796149047324) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106115691389089) (lf 101164465160204) (lf 106115691389089) (lf 106115691389089)) (lf 122610245066907) (lf 3244303)) (node (node (lf 123708011454621) (lf 7084369473998944649260) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736550504854511682) (lf 1071971067906097172) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1153045214430625952) (lf 3260743)) (node (node (lf 97318390292645) (lf 8412679167994082541622) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 8560181056392919564330) (lf 1679437) (lf 1679437)) (lf 136904835916005) (lf 109961632350236)))) (node (node (node (node (lf 1161964990027153412) (lf 112161729380396) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 4228243495) (lf 8043699252721969889338) (lf 4228243495) (lf 4228243495)) (node (lf 121509793800333) (lf 1044943977549987910) (lf 121509793800333) (lf 121509793800333)) (lf 130857051963562)) (node (node (lf 2214731789) (lf 8043555121041219354652) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261814) (lf 76973665845260) (lf 136352328261814) (lf 136352328261814)) (lf 120960574963908) (lf 140754200477880)) (node (node (lf 18143888236565) (lf 116560447045686) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 7305631306099873546252) (lf 15235326147) (lf 15235326147)) (lf 14832853197) (lf 3178785)) (node (node (lf 1351717) (lf 8265042159511796252716) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 1044936278686892054) (lf 57729796874311) (lf 57729796874311)) (lf 130307766132901) (lf 3277151))) (node (node (node (lf 13221568645) (lf 117660227125306) (lf 13221568645) (lf 13221568645)) (node (lf 11215908654132681342992) (lf 9150485886046581620800) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989319) (lf 8781695123058330501190) (lf 6375989319) (lf 6375989319)) (lf 909359)) (node (node (lf 11879587985) (lf 8043618171436002656284) (lf 11879587985) (lf 11879587985)) (node (lf 4094124061) (lf 765686706262409224) (lf 4094124061) (lf 4094124061)) (lf 135804116066455) (lf 17249018049)) (node (node (lf 6375612447) (lf 112163608428616) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 8560226075896518934540) (lf 117111478853827) (lf 117111478853827)) (lf 123710025195727) (lf 3309867)) (node (node (lf 127005875298467) (lf 7527109351664846848054) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595147973) (lf 7305631313796454940698) (lf 128106595147973) (lf 128106595147973)) (lf 131407277777095) (lf 3457393))) (node (node (node (lf 109960827576452) (lf 125358016593996) (lf 109960827576452) (lf 109960827576452)) (node (lf 12550824099) (lf 9150539933640156676168) (lf 12550824099) (lf 12550824099)) (lf 6510223437) (lf 2023651)) (node (node (lf 47832447049751) (lf 8265042150715703230492) (lf 47832447049751) (lf 47832447049751)) (node (lf 864796144299327662) (lf 7674728314962298044424) (lf 864796144299327662) (lf 864796144299327662)) (lf 8120967241) (lf 3211529)) (node (node (lf 14966841503) (lf 125358687682646) (lf 14966841503) (lf 14966841503)) (node (lf 7822338331541218279556) (lf 792726996127137812) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 6510223393) (lf 3350935)) (node (node (lf 12550791339) (lf 8265042165009354391606) (lf 12550791339) (lf 12550791339)) (node (lf 12175256455500821782594) (lf 8560181050895361425440) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 9076870068535266164902) (lf 3473789))) (node (node (node (lf 253969) (lf 100066027552796) (lf 253969) (lf 253969)) (node (lf 101717107859607) (lf 8265123241897275113548) (lf 101717107859607) (lf 101717107859607)) (lf 1728595) (lf 974903)) (node (node (lf 10404224882845128286226) (lf 8412724189696705167388) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115288670369) (lf 909804095509004300) (lf 106115288670369) (lf 106115288670369)) (lf 999920078253801626) (lf 3178773)) (node (node (lf 1008911880453079196) (lf 8264961094718503436332) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 118211393167559) (lf 7674539171474529533974) (lf 118211393167559) (lf 118211393167559)) (lf 1876195) (lf 3195211)) (node (node (lf 97318390243469) (lf 9150593966940080570422) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 1044936280431722544) (lf 44535388872717) (lf 44535388872717)) (lf 136355080093924) (lf 125354795368476)))) (node (node (node (node (lf 1335443) (lf 123156845821996) (lf 1335443) (lf 1335443)) (node (lf 11879702695) (lf 8265096210403906191418) (lf 11879702695) (lf 11879702695)) (node (lf 8707800064226900869260) (lf 7305793463174249873470) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 892973)) (node (node (lf 3288473609) (lf 6863008536317934354460) (lf 3288473609) (lf 3288473609)) (node (lf 11584834534455804051498) (lf 5534653800828964536328) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14765695172) (lf 892989)) (node (node (lf 15944730714125) (lf 105565599039546) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 7010555458514021908492) (lf 14161633475) (lf 14161633475)) (lf 15101304989) (lf 3195173)) (node (node (lf 125905692565667) (lf 7822338316140471222316) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259986953) (lf 8191210135125922136086) (lf 57729259986953) (lf 57729259986953)) (lf 1062977070778040484) (lf 3514795))) (node (node (node (lf 882795696314450053) (lf 126456320278586) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 105564995961004) (lf 8043735284817523802176) (lf 105564995961004) (lf 105564995961004)) (lf 14027448519) (lf 7449944145)) (node (node (lf 1204243) (lf 7379562406379015110684) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 7674611221371986198536) (lf 1564735) (lf 1564735)) (lf 1108003719927611542) (lf 3187075)) (node (node (lf 4228112407) (lf 126457259802696) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 792716001010696212) (lf 125908377182403) (lf 125908377182403)) (lf 1008928926708973774) (lf 3244337)) (node (node (lf 126456052375714) (lf 8486340043499488362550) (lf 126456052375714) (lf 126456052375714)) (node (lf 128106595147913) (lf 936849887898239002) (lf 128106595147913) (lf 128106595147913)) (lf 128108608413863) (lf 3375481))) (node (node (node (lf 95117487743109) (lf 125358553464916) (lf 95117487743109) (lf 95117487743109)) (node (lf 1507506) (lf 8265123239698251857992) (lf 1507506) (lf 1507506)) (lf 123709085573325) (lf 1859763)) (node (node (lf 1252047979033116695) (lf 7822338307344378200092) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 860289795624386718) (lf 8560226073697495678984) (lf 860289795624386718) (lf 860289795624386718)) (lf 52232909840411) (lf 3326217)) (node (node (lf 10625612834976808796176) (lf 126458467762266) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8412670172896167501956) (lf 936856480001851412) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 123710025113761) (lf 3473729)) (node (node (lf 26941055131685) (lf 7822338321638029361206) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416455883) (lf 7010555471708161441828) (lf 120410416455883) (lf 120410416455883)) (lf 66527500755045) (lf 3383707))) (node (node (node (lf 647199) (lf 112160655638556) (lf 647199) (lf 647199)) (node (lf 105015642841239) (lf 9150593979034708475980) (lf 105015642841239) (lf 105015642841239)) (lf 14430150867) (lf 16712130743)) (node (node (lf 120407194837147) (lf 105564659515436) (lf 120407194837147) (lf 120407194837147)) (node (lf 869299194036617376) (lf 1071933684510261260) (lf 869299194036617376) (lf 869299194036617376)) (lf 6510321755) (lf 3162391)) (node (node (lf 2617548835) (lf 8043618180232095678508) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 7010483406417541988374) (lf 127008023109831) (lf 127008023109831)) (lf 15504007363) (lf 3457357)) (node (node (lf 1062946280693907620) (lf 7896071256936496496698) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510062301387) (lf 7674737344151785357360) (lf 121510062301387) (lf 121510062301387)) (lf 136355080077512) (lf 1523770)))) (node (node (node (node (lf 1089541) (lf 109963377180726) (lf 1089541) (lf 1089541)) (node (lf 12819226795) (lf 8412724206189379584058) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 8560181067388035842110) (lf 1695823) (lf 1695823)) (lf 1941733)) (node (node (lf 5436219409) (lf 7822239228152575868956) (lf 5436219409) (lf 5436219409)) (node (lf 102816351084699) (lf 6272523563778688778248) (lf 102816351084699) (lf 102816351084699)) (lf 5839052823) (lf 2105565)) (node (node (lf 120957017759898) (lf 119859250413626) (lf 120957017759898) (lf 120957017759898)) (node (lf 42336097181763) (lf 882806691430170636) (lf 42336097181763) (lf 42336097181763)) (lf 1826911) (lf 3227943)) (node (node (lf 15369281669) (lf 8265096202707324796972) (lf 15369281669) (lf 15369281669)) (node (lf 7047028805) (lf 7674728322658879438870) (lf 7047028805) (lf 7047028805)) (lf 1892455) (lf 3457381))) (node (node (node (lf 1188989885118226436) (lf 117661166649416) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 3959873587) (lf 8412724209487914467392) (lf 3959873587) (lf 3959873587)) (lf 14966972619) (lf 1657385143260479568)) (node (node (lf 10403111059) (lf 8043645193033766928412) (lf 10403111059) (lf 10403111059)) (node (lf 4228341815) (lf 855785093397463048) (lf 4228341815) (lf 4228341815)) (lf 5839167561) (lf 3318163)) (node (node (lf 10805829783) (lf 123158993305676) (lf 10805829783) (lf 10805829783)) (node (lf 125908377215173) (lf 1044917583901540372) (lf 125908377215173) (lf 125908377215173)) (lf 1008928926440472734) (lf 3424567)) (node (node (lf 10994520702001000833058) (lf 7822284278442500816950) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 128107132035209) (lf 7674638256163890004000) (lf 128107132035209) (lf 128107132035209)) (lf 135805726941383) (lf 3473785))) (node (node (node (lf 112710479093893) (lf 123159664394326) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638307581975) (lf 9150593976835685220424) (lf 34638307581975) (lf 34638307581975)) (lf 123709085556881) (lf 958565)) (node (node (lf 100066162565266) (lf 8412634117704157593628) (lf 100066162565266) (lf 100066162565266)) (node (lf 1441187619047702576) (lf 738667307118788620) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 12765561280206010400794) (lf 3260685)) (node (node (lf 123705863954589) (lf 126459138850916) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027664488512367419458) (lf 999907975236206612) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 1013431976714698912) (lf 3227973)) (node (node (lf 24741897609229) (lf 8265096208204882935862) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698520779) (lf 7453277332776530870314) (lf 14698520779) (lf 14698520779)) (lf 7047258185) (lf 1277980))) (node (node (node (lf 1433745) (lf 123155772080156) (lf 1433745) (lf 1433745)) (node (lf 135802505322647) (lf 8412724220483030745172) (lf 135802505322647) (lf 135802505322647)) (lf 14698602707) (lf 1117028512710705334)) (node (node (lf 120409073901723) (lf 117659287601196) (lf 120409073901723) (lf 120409073901723)) (node (lf 1153027619828400288) (lf 7453160222693544607756) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 6510321749) (lf 3293463)) (node (node (lf 11476967587) (lf 7379562415175108132908) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575865450695) (lf 8560054944608236683286) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1876069) (lf 3244369)) (node (node (lf 1433647) (lf 8486367067296275890234) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 891817192172601406) (lf 130305886871749) (lf 130305886871749)) (lf 16040878283) (lf 1736788))))) (node (node (node (node (node (lf 286739) (lf 1884262) (lf 286739) (lf 286739)) (node (lf 3154468903) (lf 8412616119798322495546) (lf 3154468903) (lf 3154468903)) (node (lf 114912724033677) (lf 936856486981271620) (lf 114912724033677) (lf 114912724033677)) (lf 130857723248810)) (node (node (lf 113261375897744) (lf 7084324429206577840156) (lf 113261375897744) (lf 113261375897744)) (node (lf 16711622839) (lf 8486511200076538052698) (lf 16711622839) (lf 16711622839)) (lf 8043744303020015894674) (lf 141303956185273)) (node (node (lf 981886983818403986) (lf 102266795671606) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 13356277955) (lf 7305604284502109274124) (lf 13356277955) (lf 13356277955)) (lf 6241755165) (lf 3277083)) (node (node (lf 15235080355) (lf 7527172396562072010796) (lf 15235080355) (lf 15235080355)) (node (lf 57729259987013) (lf 8560081966206000955414) (lf 57729259987013) (lf 57729259987013)) (lf 128108474425509) (lf 3391835))) (node (node (node (lf 1409392645) (lf 109963645616186) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959783715651750) (lf 8265042170506912530496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5302214727) (lf 8560199086184591867974) (lf 5302214727) (lf 5302214727)) (lf 15906480301)) (node (node (lf 10805715081) (lf 7527109337371195686940) (lf 10805715081) (lf 10805715081)) (node (lf 855786745484361882) (lf 693629111150739464) (lf 855786745484361882) (lf 855786745484361882)) (lf 135804653068487) (lf 210014640652350)) (node (node (lf 2214846491) (lf 116561118134336) (lf 2214846491) (lf 2214846491)) (node (lf 97926681079912863791333380) (lf 7453376395475658784780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6376087631) (lf 3195179)) (node (node (lf 1324114368627269666) (lf 9150593961442522431532) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 57729796874249) (lf 8781587010278994346006) (lf 57729796874249) (lf 57729796874249)) (lf 108203214782563847118798918) (lf 3375473))) (node (node (node (lf 109960827576452) (lf 136352864600136) (lf 109960827576452) (lf 109960827576452)) (node (lf 12550856883) (lf 8265096218100487585864) (lf 12550856883) (lf 12550856883)) (lf 8781650092566125297862) (lf 974931)) (node (node (lf 945853788618670227) (lf 7822320292945868685340) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 106115691405471) (lf 7231979435594699227144) (lf 106115691405471) (lf 106115691405471)) (lf 6510256201) (lf 3547567)) (node (node (lf 14966579355) (lf 125358553464916) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 891800691847462932) (lf 125907840311429) (lf 125907840311429)) (lf 6510338081) (lf 3244351)) (node (node (lf 102815948431523) (lf 7822320307239519846454) (lf 102815948431523) (lf 102815948431523)) (node (lf 1044949476249747592) (lf 8560172043696106668064) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 9076870068535266394278) (lf 3391869))) (node (node (node (lf 918828891648401540) (lf 126458870415456) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101717107957911) (lf 8265096220299510841420) (lf 101717107957911) (lf 101717107957911)) (lf 1008921229322190992) (lf 8121147447)) (node (node (lf 1269787) (lf 8043744272225569259548) (lf 1269787) (lf 1269787)) (node (lf 141300197744825) (lf 855760899175251980) (lf 141300197744825) (lf 141300197744825)) (lf 122610245001371) (lf 3260687)) (node (node (lf 123708011454609) (lf 7379517379178834346028) (lf 123708011454609) (lf 123708011454609)) (node (lf 113812943986883) (lf 5903651740395191353366) (lf 113812943986883) (lf 113812943986883)) (lf 1859683) (lf 3293511)) (node (node (lf 130304007577771) (lf 8265123229802647207990) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388921925) (lf 8560226092389193351210) (lf 44535388921925) (lf 44535388921925)) (lf 128108608659657) (lf 116558702215196)))) (node (node (node (node (lf 1204357) (lf 116559775957036) (lf 1204357) (lf 1204357)) (node (lf 7449468967) (lf 8265060181606887161914) (lf 7449468967) (lf 7449468967)) (node (lf 130305886822541) (lf 936859785516154954) (lf 130305886822541) (lf 130305886822541)) (lf 1941613)) (node (node (lf 3288473613) (lf 8264916049926136627228) (lf 3288473613) (lf 3288473613)) (node (lf 1531963) (lf 936836691275677728) (lf 1531963) (lf 1531963)) (lf 14765695186) (lf 136905708339384)) (node (node (lf 18143888236557) (lf 119858981978166) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 7674566187574735667212) (lf 13624729795) (lf 13624729795)) (lf 14832853149) (lf 3211553)) (node (node (lf 1315075282931302404) (lf 8412616112101741101100) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 44535120453641) (lf 7305766419586253045782) (lf 44535120453641) (lf 44535120453641)) (lf 128108474179749) (lf 3318163))) (node (node (node (lf 11074117765) (lf 119859250413626) (lf 11074117765) (lf 11074117765)) (node (lf 106114751783085) (lf 7822338327135587500096) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731143) (lf 8560226109981379395658) (lf 7449731143) (lf 7449731143)) (lf 16040911055)) (node (node (lf 14027071633) (lf 8264979100320919928860) (lf 14027071633) (lf 14027071633)) (node (lf 4362575917) (lf 792708304429285384) (lf 4362575917) (lf 4362575917)) (lf 1108007568553951430) (lf 17248821441)) (node (node (lf 2080595991) (lf 116561655005256) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 8781587004781436207116) (lf 125907571876035) (lf 125907571876035)) (lf 123710025162959) (lf 3391789)) (node (node (lf 127005875364007) (lf 7822257256844736544822) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 7674566195271317061658) (lf 110514274869385) (lf 110514274869385)) (lf 131407277777063) (lf 3482023))) (node (node (node (lf 42334217805837) (lf 136353133035596) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824083) (lf 8043744296414825070664) (lf 12550824083) (lf 12550824083)) (lf 6510223433) (lf 2023635)) (node (node (lf 1252030385236402194) (lf 8412616103305648078876) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 864796144299327646) (lf 8560172030501967134728) (lf 864796144299327646) (lf 864796144299327646)) (lf 1549291054145634376) (lf 3227913)) (node (node (lf 8191210140627843104918) (lf 126458199326806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412634141899923931268) (lf 1044931877552914452) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 12986944728738600452128) (lf 3375425)) (node (node (lf 12550758563) (lf 8412616117599299239990) (lf 12550758563) (lf 12550758563)) (node (lf 1486230763086635074) (lf 7674755349754201849888) (lf 1486230763086635074) (lf 1486230763086635074)) (lf 9076870067985174806694) (lf 3506557))) (node (node (node (lf 385041) (lf 102265050841116) (lf 385041) (lf 385041)) (node (lf 135802102669479) (lf 8486484170782192386124) (lf 135802102669479) (lf 135802102669479)) (lf 5839167571) (lf 7986798679)) (node (node (lf 10404368998033204142098) (lf 8486511165991677591580) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 141300197695665) (lf 936825693675880460) (lf 141300197695665) (lf 141300197695665)) (lf 990912328639266970) (lf 3195157)) (node (node (lf 1008911880453079184) (lf 8486322023603420708908) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127007486189767) (lf 8191048005539336503318) (lf 127007486189767) (lf 127007486189767)) (lf 15369789635) (lf 3244363)) (node (node (lf 130304007577765) (lf 7379562422871689527354) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 8191210149419573297200) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 128108541542600) (lf 136349911810076)))) (node (node (node (node (lf 1597587) (lf 125355869110316) (lf 1597587) (lf 1597587)) (node (lf 12819243183) (lf 8412670162993851039802) (lf 12819243183) (lf 12819243183)) (node (lf 8707854109071898132620) (lf 7674728344649111994430) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7315693645)) (node (node (lf 5435957257) (lf 7084369465202851627036) (lf 5435957257) (lf 5435957257)) (node (lf 11584834534455804051482) (lf 5682227753418909384712) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1761367) (lf 761917)) (node (node (lf 18143888187405) (lf 109963645616186) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 7674638245168773726220) (lf 15235375299) (lf 15235375299)) (lf 14832804045) (lf 3309861)) (node (node (lf 15369281699) (lf 8265060173910305767468) (lf 15369281699) (lf 15369281699)) (node (lf 5436416069) (lf 8560145016600784257046) (lf 5436416069) (lf 5436416069)) (lf 1044961022799544484) (lf 3375461))) (node (node (node (lf 1122313) (lf 109964048269376) (lf 1122313) (lf 1122313)) (node (lf 97318457409680) (lf 8265096213702441074752) (lf 97318457409680) (lf 97318457409680)) (lf 14966989007) (lf 7449944113)) (node (node (lf 1543675923) (lf 7527136358968959959068) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244535) (lf 7231916385199915925512) (lf 35738356244535) (lf 35738356244535)) (lf 1108007568553853078) (lf 3195139)) (node (node (lf 6375596055) (lf 136352864600136) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 855766396733407252) (lf 117111747322053) (lf 117111747322053)) (lf 8265145767599913156766) (lf 3309873)) (node (node (lf 126456052433063) (lf 9150422830154240180278) (lf 126456052433063) (lf 126456052433063)) (node (lf 128107132035269) (lf 8560172040397571784730) (lf 128107132035269) (lf 128107132035269)) (lf 131407143526599) (lf 3408249))) (node (node (node (lf 95118293082253) (lf 126458065109076) (lf 95118293082253) (lf 95118293082253)) (node (lf 1458340) (lf 8486484168583169130568) (lf 1458340) (lf 1458340)) (lf 123709085573321) (lf 1728691)) (node (node (lf 10256777044239291965458) (lf 7896125283639350624284) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1581121) (lf 675616911396077580) (lf 1581121) (lf 1581121)) (lf 12765570287955625001034) (lf 3178765)) (node (node (lf 10625756950164884652048) (lf 125359358771296) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630279) (lf 1044942872669356052) (lf 1630279) (lf 1630279)) (lf 123709890896033) (lf 3522881)) (node (node (lf 33538393350187) (lf 8043699250522946633782) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893214411) (lf 855785095410728998) (lf 13893214411) (lf 13893214411)) (lf 8121032807) (lf 3408255))) (node (node (node (lf 647215) (lf 116558702215196) (lf 647215) (lf 647215)) (node (lf 100617327796375) (lf 8265123246295321624660) (lf 100617327796375) (lf 100617327796375)) (lf 14698586323) (lf 16577781975)) (node (node (lf 102814874558611) (lf 109962706092076) (lf 102814874558611) (lf 102814874558611)) (node (lf 1153027620231119024) (lf 6493929530858903093260) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 6241869909) (lf 3211543)) (node (node (lf 2885984291) (lf 8264979109117012951084) (lf 2885984291) (lf 2885984291)) (node (lf 963883583378350274) (lf 7674566193072293806102) (lf 963883583378350274) (lf 963883583378350274)) (lf 15504007331) (lf 3490125)) (node (node (lf 1062946280693907596) (lf 8043645209526441345082) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323595) (lf 8191246178216592326704) (lf 130306155323595) (lf 130306155323595)) (lf 16040960227) (lf 1572928)))) (node (node (node (node (lf 872488965) (lf 116560447045686) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 8486511182484352008250) (lf 16040452267) (lf 16040452267)) (node (lf 5436465227) (lf 8191291221909447508030) (lf 5436465227) (lf 5436465227)) (lf 1941709)) (node (node (lf 9731940489) (lf 8043600157037493141532) (lf 9731940489) (lf 9731940489)) (node (lf 104466155454634) (lf 6493884492663606050824) (lf 104466155454634) (lf 104466155454634)) (lf 52232641372183) (lf 1941725)) (node (node (lf 990879889489084556) (lf 123157785346106) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 46734412161093) (lf 909828289194442764) (lf 46734412161093) (lf 46734412161093)) (lf 53332690034775) (lf 3260711)) (node (node (lf 1026915284114751620) (lf 9150539918246993887276) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899512329) (lf 8560181045397803286550) (lf 4899512329) (lf 4899512329)) (lf 61029942616135) (lf 3408231))) (node (node (node (lf 145140366778372) (lf 119860189937736) (lf 145140366778372) (lf 145140366778372)) (node (lf 1499315) (lf 7822338331533634011208) (lf 1499315) (lf 1499315)) (lf 16040714443) (lf 1657385143260479536)) (node (node (lf 12013723795) (lf 8265006121918684200988) (lf 12013723795) (lf 12013723795)) (node (lf 4228341791) (lf 882806691161735176) (lf 4228341791) (lf 4228341791)) (lf 8120885333) (lf 3326211)) (node (node (lf 12819112095) (lf 125358016593996) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853765) (lf 855768595756695572) (lf 117111478853765) (lf 117111478853765)) (lf 1004422578034032798) (lf 3522871)) (node (node (lf 1342097980676988962) (lf 7896071254737473241142) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1044949476249747652) (lf 936849888300892192) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 135805726941351) (lf 3539321))) (node (node (node (lf 112711552835717) (lf 125358687682646) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512784544503578662) (lf 8486529204579442917448) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 123709085524113) (lf 958549)) (node (node (lf 117658348609682) (lf 8486421093999130017820) (lf 117658348609682) (lf 117658348609682)) (node (lf 1441187619047702560) (lf 747674506507747340) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 122610379350219) (lf 3293453)) (node (node (lf 123708011454623) (lf 136354743648356) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027736546106405347394) (lf 1044943972181000212) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1153045214564941984) (lf 3162439)) (node (node (lf 33538393350181) (lf 8412670160794827784246) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698537163) (lf 936849888971980842) (lf 14698537163) (lf 14698537163)) (lf 66527500738633) (lf 94568469331996))) (node (node (node (lf 1695889) (lf 125354795368476) (lf 1695889) (lf 1695889)) (node (lf 135801968320663) (lf 9150593983432754987092) (lf 135801968320663) (lf 135801968320663)) (lf 14430134467) (lf 2039929)) (node (node (lf 120409073868947) (lf 119858310889516) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 7674521151578461880332) (lf 1597507) (lf 1597507)) (lf 6510321741) (lf 3326231)) (node (node (lf 12013838499) (lf 7822284272944942678060) (lf 12013838499) (lf 12013838499)) (node (lf 1035945575865442498) (lf 7010555464011580047382) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 57731139018789) (lf 3342673)) (node (node (lf 3288719403) (lf 9150449853951027707962) (lf 3288719403) (lf 3288719403)) (node (lf 112713566560397) (lf 936853188446388286) (lf 112713566560397) (lf 112713566560397)) (lf 16040878251) (lf 1753174))))))
set_option maxRecDepth 524288 in
private def p29444 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e437287b30df235fc0674dbd857a209a6ddc75f0d9536e635e8d8a9b6f1c0c3b04db5892e14fa6d9c3e508c936c66b181589b5f0c141e94dad8cb60b3a38cc71900f136ae1038cec9b5302c46d24da78ec21db63e1876c9b4b084c0434da380f21b843e086cb007a000c6774d1d80f23474068476380f21b8437287c10f661b2c3b18da186ba001401e4d9f842a021a6cec39b08a1364e0988d929b3701fc6ccc085046d365e3eb86a49b2b09743904d938176364612e8d409b1f01fc11c4d8d812a109c6be4d8b883e0c146c4c38f06bd361e03c86e51b0b1b3c01e46eb8dd601e26c1c07b1b03020411b4d7f84b606c26bec3950d7535ee370807899df33bc0d349078572241a4d8c2bb136135e614982c29aef1b3c39a4d75804600e26b9c09304021c826b8c0251adf0e8401d4cff81023382390cd270f1e1c840d28007000633fa693c6d30dfa349a38cc71903511d263d287489adb347c3824d07801a01e468386b68e5b1e3c396475d8f661d723b4c74d0ed11b8e371807898e301e42288c710dc11bbe0108093021a00ec37780c89a8b35140aa4d1182f634426b5c0bb019d35a614981bc8fab196c3ea4d6785520ae416e4d658fae1d0e3e487429ac7347c388472b8f4a1caa6b0c0ad04711b7e396878f0dbd357e10a82389a6f028c0f68d369abb1ee43a94d5b831a095a6acc2150361355e34086990f6e1f243e34cab842a33823eac6610d011e1e0f681228e9f1f243c347419a9e1d043ea874e8f731eec3dc46e98dd201e2392c725195608b2669c2dd19a61d026aac16505f5354e33585230d5135462ea8c529a9f08f415e82968ddf1bbc3e186cc9a9b10e40434d4b888a14ea360c09f0d8133ce0a48cf28e4f06fc03c8d070e4d35263e087249a8f1ecc38e4d458e221b3e3d986ce9a87027c0214d4180f2347406b4d3f813a01e269ec7d50e8134ee04182d49a73008401c46d98f861b6262bc6a90fa71a6462b87d28f6331043cb464b8c961ec43cb4d37805e018a68dc1791a5606fc38d8d178f861c9a38ccd1b0e391b0601480628d7b1da403c86c10dd51ad638c87210d6a1af436587671a2d34d637280788d7701e437086e50d6a1aec36587631a2f345c01e4d33860234c603c835f0dca34be3d987629a5b1c843c787669a5705e40d34d29860a127c1b24d27807200040674d25805631fa691c433010d348668e80789a33346403c4d1f8f661be268ec6f91a371ecc3724d198dce327c06747378d7a1cda68bc00506bd1bd63e086f49a2b008c0498d13807233a603c8ce90d95344611082690361343e3d2870699f733ec38c4d0d825e033a685c7c10e311c0e3e187028ebf1f043af4d0980f21c0c683c7c30dc5341617482d09a071ad438681569a0301e4674870c8df71bec3d2871e99ff033c01c8cfd8dea33ee3e086ca99f30554064870f19ef1f0c37747b18faa1ec267ac6bd0e4133ce13580dc99e3085c051823699df1c8403c86bd0dd133b60bc81a499d702f40844733845a01e43998ce98f821b82673c07b19cb01f416a4ce3844233860bd81b08f5b18fc362c6c50f59011601680449887110429f42cf8cc2310a166c2cf01020b3266fc3370e7f145c24646c78d8e1cfa66ec185030e196266dc5e90d111d3e3a782de8d931ed436487d319b3198435446c38f721b0c3a982dc8f2708fc12a454f8d32153c3c987c699af19d4143868c99ab19d435682890d19334e364874e99a31d3c36487d31995333e0be802f033d333623a848e999719b43544cc988ea331e28c848e8e731f5439c47938f921e4a662c50d0d41330e06186588f0b1f543c24cc18d861cf41304cbf843a074265ec5170c460d0c2084cbb8d561a223d3c61f0a1a0f74208446b8d4a18f43e987d50f4d1186230807f08d532e62c9869f091932de33682bb04bd32d60078017069932ce25484a1018d32c6054804298db0c3c6364caf8d561a42656cca515aa0e445684cab8f821cca654c07b00fe14ea653c07f010605aa652c3a307162b4a651c3790cee0dda650c765193f1e9437d4c9d86f2326e2d485b10cb132661208252992f184464ac65d0b0a324e34c879b0f761f2a648c17f03021962258c677096210ec1bc4c8f88760dda646c6730a69322e22280869913144c20b4b5d8c9a194c2594b3b967612745ae4c87828214da642c6ad0d21320e338868e9903029c021478b8f821e2a0b8c513083505b60b8807b02d931fe1de804698fb189c3504c7b8aaa10dc2344c798bea17bc338865898ef02a40234c758776011a639c0ad05da08e2638c7c10ef131be10c863298db10ec1f144b7896e193c25845598ab2155c35045538aa615443504c6586123192635c435075614e618383788a6b14e4041853498d305042aa84370a75319e21a83b306f1011605583b9008931961f98c6388660f8a630c43507660dda62fc69905ba1f1c3e4875098bb06740cb801a98b7189c62cc51b0d41315e3ea87c498ab060c0e84c538cb61a042c18c518f6e1e663e487988e631a6439887af0f99313e3138c4d8a261a82625c65704a931262e08c34988f13d426c4c4588ae117c0434c438d021a9c3da8c418faa1f4a61fc0c5020530f6329864f0b96171411181b0987711e423d801a987318541158642986f08f415b82a9052930d60c1821b03710786115861503c1) (ReplayFast.packedGroup 6 0xa6c10e82ca9e070a6c65f423b8146019a11ac23b00fa08d2780c51b00c2048a77fc21705a93bee77d82fc9dfb11146374efb9c62159277cc8a9056227ca77bc5690b053bd635686a09de714447564ef18a221232777c47d09d53bb619b84949dd7123432985929dd311dc66f4ee7827e3b9610e82d29dc702942334355861e0de21a5c34b00260d52770c7cb0d8a190a1ffc03107fe3b7e184834c9dbb19542cc4edb8d561a8276cc50b08ee123a76bc3dd1cf53b5623b84929da7066c12b4ed18482095a767c34309253b3619e8ecb88ea1242764c33d09293b1e0e582a49d8b15b43024ec38d5e059417c4ec1856a0a8275fc50d07ba13a275ec50f1d7703ec2754cb9867a32e226dc52109b53ae610e82d09d6f15c42b7801a9abb11dc27444dd89ee13720b1cd5d05bd05760b1815d010d3ad60e586069d67072c14f4eb183963abe120829e9d5b1abc35044dd88e21372755c50d09dd3aa601880649d4f1b643b04ea5812e022c04a8b169d470c141ca8e8e9d43110409d84a10ac613940b185369d3f05040578dc49d3b127c3e18ca101ad1b5e013808d1d361eec37a86d69d37045c0284e9984060b6c1614d6f804a02546b74e978ae6181274ac20305b61ba43a582c29d2714540914e91804a0e24747c35f1b7736ec01d4e8d80520192745c0bd1bd53a260a180bd02013a1e31384188ac7139461f455d8ac61a742ae4e85818609040804e83815231d60168c749d03050c06e4e7f85b604ac6a24e7d826a09740674e7b88fa142429584e89cf3067c12182549c3b187470e41058202041406284e89cef08dc0428464995b081c0bc829304ba32b273ac13d05d205ba739c0b1046d39c6011803c9be315ec6f84e6f8b6e16f432c4e6d8a321a82735c31306221962734c76906b9399e12e8d6b0df60692732c21705c63962731c43506f1398623a848c9cbf0bbc3504e5d82ea35d467d81a49cb708fc129448b8916212272cc0b10471395e05682e90471395614782d49ca711041bf4e51875a0de2595c4251655393e0a480869c9b15540b74e4b857a070a724c14b01b9391e30f860a9c8b187c62c4e4385c60b2a720c00f008538fe2b685929c7b086411b47298e52347c6b54e3b810205a271cc2171ac138de28b86a09c6b0a4c09880ec9c670b1c0434e31842e05346e34c8b829a322a717c6330ae6182a716c47519bd38ae2a684509c53125c06f4e278c4207e2712c30b06a1388e2228e009c43096c0d44c8b844a322a70fc44109520df270ec56d0c15386e37d81a89c33161c32c45e38bc6032263fc0ab18fd385e1dd80489c2b145c2474e138156010a696c1d91a59384621a83769c1f15340ab4e0d84a21962705c1f10d41382669e87c49c0f0c1c1a64e0580320d3a3adc3a500811d362a3849b02ae358c06845e38dea1bb2194c1a70e361c8c3ad87690e9a0ca41b084bf0bc5380e24f80d69c0308943194dff9a9206fa6fec1791a1635240d281c304b637ee14782ca9bf3125c2ce837e8a73110c29c4d9d9b3a03726fbc30106bd377e22180869b73187c3504d9d817e09526c9c28f05ae0b2a6c4c0510db61bc40644d7b8d9e01026b9c307069d101e052840700cd34b602886df037d1c960ea81770e4905ae057816a861b1a643ab82de86170c3418586589a5300bc0f8840f00cd346e01c8cfd1a19345611282d2995b070c3948d4703493296696835e8e4b07fc39247d1884e36e23e7c1291a2912c625884b28f93025c6ce47c7841a364a3e1c4291a511bbe05c86ee8f83174465647bb8252377a3d9c12901a11ebe0948d728f4b10846c447a3840e346a3d0c3a519491a0632d868083c30abc0f045858cba16122c0c65d0b01160e32e85828e7b1eec39e479b8f761e6a3cac7c90f8d1cbe3e4872e8d731ecc35c46f18f661bc23b5c7c11af51ace3e086b28eb31f043b547578eb21d5a3a2c7590e891dde3ca87768f3b1ebc3d047758f5e1dd23c8c7af0f391d363a687a28f1f1d343c847838e9a1e0a3bfc74d0efd1c5e3c787168f1b1e943c647818f4a1e02389c7a50e251ade3e186b68eb71f0c3ad47158f861c5234cc7d10d311f363e786988f8f1f1c34c47c58f8a1a623e5c7cd0d311afe3e58698801b1afc00646b98d72003235bc6b700191ace359800c9a8b024c6a24df5852604c410482c29a1b02ec6864df38ce61a3263dc0af18f5323e1878c8e98ef00ac63b4d2581563492392c725037d35166a280389be315e400d4def8a8e05626f6c6b10d4134e604a8d38989b1abc6264deb827a03726f4c6730d11379e101809905b608b26dfc13d1b7d37963578c4e9bc701f43194d6b826209746b54de183aa063a6bcc53b0a7a11f4277472b8c4207da383c72b0e0d33b605784648e971e3c3a5471d841a04c46bc871d19d934fe34e82f68e3b1c743d987469a0726cc15c89c09343148c4d047738e9a1dca380c7c10e011b8604c8d3f0a9a340c3704ddf816e033a6eec01706a5376e0a38dc69bb304f413680dc9baf04f40434dd582f6067a698c38d1a61374e01580468dcf176423540798dce01e269fc41f1a7d350e0148d429ba300ac6404dcf805632c26e6c3b5008d372e0588dc9886a021a6e3c0b11b8b10dc0434dc3912a0aec4524dbf9b7e03726e0c0df1b7f003c640404d805a013237cc21904711bce3d286f28dcb)) (q (ReplayFast.packedGroup 6 0x3be415482ad117122ee15482ad117540463f387e509961fba807c511091d401e05880ad0ab92a2e2ee90068bb317742ec85e1151540361c78c22a01719e42b585c49f57175c49a47c19f561f023d0cfab0f422b527d5c3931f55402649990078bc2257a802c325064624b2801c5d30bba176c531500194c2175c52f4c438942310a272c0c509c93ffe37d80d49ffb05d410681a49d1b027c7464ffb82fa067a7fcc47709d53fde32c830b1feb15dc00d4ff3860e38427f8c30307ce0f327f7c2a505a93fb62d68f7a956310f45584feb817a33ca7f4c61f0af20f6c3024fe78b92171413f867701c93f960e581f49fc719343298cdd1fc308540d94d6d9ada03c27efc7150e353f7601880629a0f02ec0978d069fb7012c024807f00260dda7ecc6170b013d8633185691ec21a027ebc61718a53dfe2d28f7e9fab146c0914fd3847e095a7e8c11900c93e2e0ba8f8a9f9f139c0814fcd8252026468e4fcb85c60b4a7e4c3f308c93f1e09b8fc5893e0342611cc2307360e846154c2398420e9c6114fc38a1a105a7e0c1171f811ade0bc86b69f8302340294fa9871a3ea27dfc25d0f5d3ef633b84b89f7705d40d245a78c56169a7dcc62b05762caa7dbc09504021dac68e86cb000200e27dac391073a2b2a7d9c39f0752308a7d8c17919dd34ae1038d2a8d931b243ea4faf95a60e145674fad825205627c3c0fb1f0d3eae1d283a918553ea61c38acc9f4f15ac2ca4fa58ca6193425a4bad8bea17cc2b585988b9b08346ca45c98b9a19342e44b0d8a2e3332583cb07175a04545864b07822e04345834fa38dea033a7d0c5891c193b3e23a85171d9d3e7e33086a49d4b0f743024ab189ce14ea554c62700c2106a553c12f1d492a6628586a0952f2a5c5548a93021e2a9a54bca97153204545584a97822e043454b4e8f8016000c7474f9d89ea315a753cea700a53e6e31286a09d230c047484f998576332c16e8f978eae1f6a7cac50f0d413b76312819b1dba094a7c9c56b0b953e460218f8f802206c26d0c6d10eca0e3c6d04f8d8c02180c2e24e9982563a627c5c20119dd3e2635a81a69f0f091c1504f858a1e048a7c1c301070a0d727c0c1751eff083c0d34d8588a236143be4f6380523d8a7becc3b09211d763ae876e9ef7110c1bc4f798b6a3cc27bbc5730b893dd610d81e7046d3dce18483e289cb13940844f2599ba06c2076c29303b23dcc0768001000e3c927b9c7091a1e1cb436e8d69000601427b8c4d501e13c960ff8f249edf04bc05d80d69edb04dc374431788fe0c5c32c4f6b89ce31b27b4c20703553d9e06084a501c93d9609a80d69ec7027c0234f618f6e1e642c04f5f88ea3d7633d86588ac314542b0441987ba10622f3c56b0bcd3b7e2ca859300663b7a7adc24504ad3d6627a852109ad3d5e313806103ed3d561978341003537760078ddc9ea700c40354f5185ee3d3e114863e8f571e6c3d54b9d8a261abc6dc45e78bce164a57dcb9d15fe0f9c57d4b9d87d20fac5ce4f4d846e0bf27a5c4590ac93d260c682589e8f146c20b4f458c521a9a7a1c6990e8a353a7a0c69f03ed2f562888ccc859f196c15e82ce83bb07740ea8b1496232c440ec8bd49e7f0b5417d4f3d8e7a032c1304f3b8f961b1431e47ad8f5a1f2a751c4271d4538261308e090d012d163e986a68c831f2c36286409617195412b4b05960a3cec5a281151615330666087d8960b2c145d54e098d8e1efa359c1790d652cfe0748e09052d2c2608b810d16112c1659f811716093cee086810f15cd3ce610d818303653cde6b88f3599fa033a799c2151e61062e4a38939064224ba0c4c18903161962798c17b03653cbe29e807b08cd3c86213830506ca369c1e94e51860e3942773c42b060a16941b24ebb8b4a0d8a752c0bb1a3936ee214876a9a5b083409c8d34831f05d40c74c51828a0a6c0804b2b8cd21a9a55dc0ad157304fc0434ab785da08d255ac0ad0282021a559c43508c92abe10981e5155b05f40e84aab827e3c82552c6111ded2a8e2ed858518a21a02550c47d1d752a7e28a8ccc953b00cc7124a9b87d20f9c574400d801a0a3254ac2af0456317a3c0c63f0dbf1b143de400d859a09047738673059a04fc0b786ab02d21454350828f054a046407d80f71bd60b4c04281fd0442085c112800d096a194c23f848a8bf736ec1ae448b8c1a187c1f1400d8ce605bc3558deb02d2145435086890cfe150408584971e5e156c2508659091e16a4189837904ae0e041da83ad1922006c00e85fb0c3e0034752803b0da21e04268400d801a2a7c55d8aaf15722adc1f4848a801b2aac36f8aa515462cac54e8a9515362a841f38303079e02dc0bc877300191b7e36f8ab3156a0fb424546df811e076402886df03812aae5498aad1556023c0bc8d2c9e5f05bc35581690a2a1a8433986890762187c2324f2d815e02845774f2b88420e3c6dd83629e530fa40294f27871e0d8a792c1d91e492cae20f8b2a9e4b014436f81bc9e4717040dc4f21842e0b2a78fc21d010d3c766368f1b8c3e181a78cc22103613c5e05b80bb15b13c4e12d82e51e253c56019801a9e2709041664f118aea3c3e33c865880b308c4313805903ed3c360ff817703aa06fa785c42f0b3e0d7a784c08500fe06cc00880469e0f050c05e80e486ab10ec1aa4d218252348406a4f05828a) (ReplayFast.packedGroup 6 0x427684f909ca25f13345004283850644b6060865895830e341d38ac0a25719ec3e0512996161652893c243048a006a892c335223909261249124880f00c420351258496006a891c2bb057a2452890c223036527fe41d84c91081270e4ff82bd1385447e07c84eea23b3d6c12b82430035446e33d848104961962487c90f0a42244285ec5191876123a4f6c51d208d278e12c8257047e0a324d8c0611e8d219615c89b090bb27b44f1485b90b62194292885ca07f40fc85e49f38cfa19624dec9f3057a26f24dbc2bb057226da88cc9f70a4a27d288bc5151db5445628d8e86a227042408d5111817e12d2887c44b221d13ae24284eaa21f184c7705047a08e3e7a719c2c51c654436310910b8a2a3ab216cc2d91b5944068808858a213203c265880a90a3132c4285107901e12fc408510587ee1a82881c6770b8d440642384bd10c512be25a8e49095d324e1e38c93008543fe07d84eea1fb01f403d82d2a1f70c1c1bd445d864a117287cc6af21ef059428a856499b719c43558cdaa1eb01fc29f47d385761f4c59550f38fae1a9a22ec3231485115622e8455010d43c62648854a1df13dc4f350ed8ca611e484650eb8cee19647fac5751fe915de2bb801aa1d303ec15044d98a4a1362873c33109254396019834f19b300640cf44d98f6e1ed43a78c4119b213624a1c4fd12852a8607d8aa10a663b92871c3cb09ad1b0e2ed822b0d85438625f885ca1bf0a3412a4c99851a326286ec2bb05b9436e14385e91905436602e8fd48f371e6c55250d781ce0472623c6ad051637ca323c647188d43560c68252a1a713f462b50d189fa41e24d0c5211341216e290852310b529e627e84f514f11d561158c390eaa0b72776c0a70245116e28d8eec88a7114c22d50cf86160d3a866c4b3096a110429d50cb84463c9285ed0bd1075432628e86c8a17f42fc42047558d8a1d52863c47f18b9249e1158926863311fc1b483188c8308ac1578640925308ac49450c58ce60a1c34750c388fe1962860c2870f2542fe25e885ca17b130442846918d5a0a2c34850bb8062048285ccf550b253b961528ee5054142de115863ea16b05ec2e54d978f2a365a53bc67714ed41ae2b585969aa30dc48354a7786e2172a532cd5114c9299e08e81210142019a532ca6709fe13d45324a6794ce13e453b4f0f8ad63c3a859ca3f09fe291a858c4c909962102857c6770a76128422285ce93db27b426389d2951313f427b8a88a15b277426589cca15721a442384c710b142a621b83d50821429e84d829e94f713d453d50a5827e0472851c5190929428684d82a0a13f130c266883ca13b2104262885c9787427460f854d178542762a385451781426e126824f0035426608e8121014205ba84bc69b0d1142560b082faa12714947cf50918f021f52847c62b0bae18f2846c5cb0b8e422e2218376a0ab188c82a43ef889a013c1f750898576354a2bbc6790aee1962843c4f510f5421618d8492a10713fc47750818cee1962668c2bb0a96150c16fccd105bd41f683e84ff0a02237283fc50710f941f6538850711d93fde33c8ff69d83142c23b803309251e2629087890fb2136c66cccd901ce3b0283dc2bb18bd276e4ed84f513b941e64cd84f513391b0e3618680a05718643ca4f9180660d426a8c4f70a0613f45364b23809e2c8a470c0a91f211f362b486631aa11dde017806a8e63143c81541e38e62078a1f8c04f0f9a1ddc1f848d5a0f241ec46a84ff11c141ee280850714cd41e628184fd0a0a236a83bc02f00c941d60a9830ca0e70aec16f5071845207d2837c22903ed41b624280ff09d541ae33b85c4a0d3091c7884c93877e00b41e34b339926160a597c05f03ed2c665978b190c762cca833c6710b9d419633b85cea0c7020c16950618c223d8282fc517068a124a82ec0ab008d116e22d8086a0b719b415d86a6a0b3175c8269047a08e1f6282bc6530c9a12ba82ac3390bcd414e0a180bd020541460578468a09f176c31f504d8cd218ac352504b8036093c3e0c4810cb11e863e087a0950714945415049846207ea20dc0330835411e3dc87d4965718ac59550458f2a1edc3ea5043898e13245305041842608e281fc4c7097620f281ec4c310a1361604b8d8481db080c076474d825a1d327b0c5d51ec1169e33485a69b43025c6d04b11814e012a0eec1dd16213cbe21b8f2e9e57025c7954e9d826e3a72733c20d1ccd1f4604b87d0a01b11248064fe58c423f9273ac0ad1ce93e4610a8f909f530e547d44fb387263eca7b8c1331ee110662868418831f008c0c74ebb885e3aea81dc0b115652aee10b8aba9d37009c74d44db89ea136a6b4c2091ad140e62138daea05b143c8164ff1883e3fc2558c14715613f3e0a38fce9f83009c7e04aa98a362aa281bc21918e52a962e98aa49e47088c79150358576332a819c14d1a292a862878aa09d0302f47404dcd81523732762c61d1d8913960a384e49fc716ac7f150318d5637ca2b1c1470ac5315610d8c54a05f16947c4502d81f613b2815c0fb09d6195c1525029843e021a2b0c1650ac1409e10a81b6a04b05ec0da50238c221602810c56d0c3a1652245c48b0c0d407e04a8f88a03b33f401d400d85ca003280dc241054140661808360a02f0294034501583aa379a7c4ce8f1f11404e222814d0a753da60bc8f689df3))) (q (q (ReplayFast.packedGroup 6 0x17fc7f74fe5831a3f9291dc4fd0a0221da91cc8030fee054c3ee5237818604024d5c2bb135548d64c48505111148ce15782b1111148c61c78383159d48be054804aa3cf3b7c1a544df87f6137c8f3508188ea4202916c3ab0b2548ae19e8e609d93144476452298c421a82913c2091a31489628486a09847194432a85c4952b185454a4b418ba20e546114b07960e2d022bfcadd0afe2ba2911c53d0a1213ba698c0911a614886697835e99a71da466940ed821e03b26dbc7c31b6e3dc28ebc6230b253aae00b84831d56475c274521f9656230a509ca1309f613dc4544a13915a14145094a1ba43e286c28088aca43f13ec27a88aea43b14b40e390a6a14311dc1988ef08a5b006c07f90a087ab0f5429684e8a43713fc28388ae8f5b196c2eb87aca4330acc2808794a09f1844827521787ae1812643c4e7190d48561729032a42702dc0694aa38c222a8a908c1650abd192e32585809d4f02448ca83e91d4d440e04b917682c7199c0b148678992219a832d10320ca0dc42fa520f8cda0af41568b44a41b18842b98606a417072c0e7819e97b7145c77b4b8d97b62e3412e8c00a0e30aa415b8c3705ba06ec8385111a22212ba904c2211e49481e32c85cf19ba481a702c0111c09481e1108273036148166ac8cab0486094a901c62503363e9a900c6250b2945ae8b5801a956b111455a502d87ba40b28acc14722b147fe23e9132975304bc0998ba896f304bc093813316f1459e59589849aef35dc6ba4f9f8a423e7a7e0c117004e0234028861b1f811d76284851502050c9e18183cf0eba0c9a014c02922cd47f615e823d052947ee311859aa3f31464249446b8ba618ac334846aa2e3087c8b851f7841a06a2817c42f205d44e624e9138a3eb022c01e4cd38256026c3754785886a0df2352cc37056e334a323c52118821e1432386a4a3e7145c24a51f18ab602bc2af51ef8cbe14143ca4b4196822baa5a3c013008d2d065a3810f168125865748adf15d610bc0ba8301070a32924afd1ef12be174c4b046df8dbe190a8f7c5db0bae25728f6c0bb01a106260c481d0a3d7188475651e9828a0a6c08251e7887a3dca8f2c1830b5e06ca8f1c189197d35de6bb822ca3c30b5403e846496d704ac5b551df8d4210140588464a3bb1854308898ea3b701ec0418464852f08f414b51d99b4a3aba8ebc147020147560a580e28e4b2b8c56e872515c132b65738ad715b22b7c6568ae09b6304a46d880cea3a705d40d351d18c42445a8e7c8cd0a42232a8e6c6ab0ac9383e04d8e0ea397060c10d81b0a39333848e3c02b238b01f402151c3810203728a3c0bd228d470621d830f06fd46fe35e835f237b002c6774d8f8432363c6374e2b871638aa8c6c61d231946ee1ee8eaa836f088c0db51b98d5637a2347c6730d1d46de7cb905aa36b15d41b985caa36710f41f15073856241ca8d8c6570ca212ca407c8150992203a7a8c62b0bae0b3a77bc61f1de91ec63158ef70f621e6415a87a91ea1123661d848ca35f0f84274473382720b0439951ad890212d23d8cb2b0f622a928d5c2850f2546a61568794a34f196c156850720893b8e1428e5a8e670274211873287f30fe4771501f8402407a660c66d1982332a8d2c13b0201468e31382349a0b04fc68251a199ba06d28cfc5b51ca146768a28cbea337108424e8f82a33302ac0a68dc4a32f086c0435195884e0c141ae5193817a3f3a8c8c12f01a10bae17586a09c0704dc701518f814a10cc1fc806500260f8a8c6c56d0c0d3fe62858ff8a317025401e51898ae63ad28c3cc9f01a1461627f8794a30710bc0ba8ca4a3030f2c302517f8712309236fc6df0d0145f611e82b704bd3ad63108eb4a2f70cf42f351798b8244828a9c50f22a544560309114a1ff143c87f45618d5e158220cc61f0831456e1d8903a9d37023474d4ed58a12456a275c50f09d5065631281949d2b142c76a4dfd82563a5220ac2071bf9104e20a869f082532962d28ca51efd44e60949138a2ef0e6c012803a9b431c7c36880390006069a2fdcda1071e327c3d98009000217ea815c65d205545d632e8794a2e713e435f5171815e35328b7c18d0b09058e0b18680956b086455a516d8a42332a824c057209145ae124912aa2d3193c32880c6a2cf027c033456f8ade0cd42c95165811e03b28b1c5bf0cb144960b28e92a16742cc27e8503148142b633c85ca90bb42b442e4571869244920cac571032a16528b0c13b0211457e00d80f72141430e33d90c2a2bb06748984f11847e3c42138c2710cb1456e2958eee94eb0cd423c84928f8319dc3e04a6b94ea29fc27f8a6a94eb13f42818a74a2b30534150515781ee04824b1c2bb0572258a8aac97f09fa2602517c4fd09fe28ba8a9c0f9024145462e49103191d13ae07c84ea9ebb11f47ae514f84260864303514d842607428a5c02d0091452615a8daca28f050c06f5113848a444a8a2c24104a9450e172901aa2830514084512f8612006a502d12f140a132c50a512f899244ba89cc0b701a144ce18a83e2a15b42b42669132a18f44e489590c6a1eb01ec87a513f88820de289ec49f154d44ee1548d4ea27308fc7ae51378556353a89ac2930fe944ce4e389cd0992274a898d12704a9270e33c82490cb126de4db89c293570ae44d551238252347284fc307224d241e89189071211) (ReplayFast.packedGroup 6 0x4a40588aef01120e3c2fd849f1ce22bc436586cf0ed64aac1058ae7259f388c57a52cd811202a454980b115de02b456d8019025201fc1bc837f0702125c738854d0d961b4436786f50e264aac06a8fad15ce096c16b90fca597107c210842315da2bac57892592381397609482071cba1f3c2e6825b084610945728ae715e22bd4964c2e320654b1e06e8ad69b2707fc0ea8d771b2606f2962c497093e4a5a745c137026604b456b8ad91d162b6a961c221002a030c9618659225619dc0dc52c3802a08842dc927b03714b063af927b189230d4575859d0b5e0d8c1ca8af2a57f12a457852bd80822a4a933c42515dd461e62285f89c8705343008de1a44614fa1f9c29b09ca05342208f1f011208741f98ae301522abc5498add1bc22b7c72e825b1c862b926f0d1cb1e7219e413985bb0cb1330e5728d1115b91b860558aef01522b8c1da84638c762bca1f9c29b09ca05341f98aed191e139c25381090c06330a1f9c3f305361394220814d1e3e022420f80790e261534370815902160b5c6288f05001e005c2de43f386aa44fc576801718a2042c370434d892e02ac8c3834d15d610d423183f30b3a1684633926715e5118e38d871f0e2a327c06a80d104ba000478b8ae71ba6051478f8add010e2b8410b8de115c50fce7c08dd315b90d3624b91870156083c2d2842f257a3b9c92f836515da2ba417f843307e600b41a68bd508c54af63b28767193e33d406892bb800e069a8c3c38107660ee45758ae9060210bc92f8ca50eca001c8c352b9876a012a95bc3b50b6a3c241bc52b58b3a18ca959c0a9010d4ac614792af82160402956c12b04061daa955c2091a6909d603880750842107c211842515d62bb45788af523822ad413a8ae29b5308041038ae31b522b82954cae504da2b7a78ac30b1e294a9e6ba803915ba00740bd802500360c2c57452a3826a414e5728e2b84da2b5a026d2a301360544182841f1c562b8c8f2804d0ede34d4095812d0252049c5738af115ae2b6420f863915ea0f4c26990531d26404a715d2a715e23a0c54d8ae90152026c20f8043001e38ac3be8d2f232a466c24b8ad70296037a953ce831536026c20f854908a21df469784992329451e3198af4809b34bc8ca8497009a04a40938ad7228e2b62026d1e5083e026c3b58779060a34bc1af859d0136107c7158a9b0c720eec0268af5254b01f403f8632a3cb07f40ff8201040a2b8456f91e515e94a8e1c18ae9005a0e0402452a18c722b8a94fc1d515c14a760538f2d15260e2c0119284a537008c751529985c62b9294bc0e515ad4a562128af4a52705ec0c2825692072b8456e8ae303e607544814f13885a3c4c5784d07a51a2b7c10080a718ea2ba41808ae51ba232040258add003a0ef40ba8aef084202748cd8d070ec21d9c56c871519ea069412d825d15ce37841728f0515c14a366b08af5044616bc0d9801119013586314928d15ae35849498ae29ac33a0c574842f1b823e0c3b38cf51b9e2b7494a82151ac14a5656f820f0b4a05d40d58ae504ba0bb471c8ae6a527029c02583bd0bf14a36053928d25232bbc947c3bd00954a3657a80a718ea04f41ab928715c6373c56e9289010a35866b0928b85da2b92944cd9f12c14a1e31c8af49b83125c24e8ad7027a3702942c09700794a0e2e880a706ae112494183bf00954a0e0168c80a50309b4572527f99c22b7293ed1cb24f709a45725279860a0c0c5758ae9075e013293bc6eb19de1dcc00583d29a4b349493ac63715e549ce2d2842f1a5e351c1af924780163dfa8ccc09d041e3fae1c7902e9ed702ac6454f13884246645774cad8b42491a2fcc63915dd16f62b989c28b6f3fac57244df95b602cc09582eb99162b9a13ac59d028211042e085ad15be2bcc10086311d3e021c57780a715260e9c1758aed04ea137a175c41f1b4509d62d68af315de029c54983a70b822b7c2ce814104ea2b9c2db8ad705d6097457491f719f635ba2dbc36b06e216dc2ce8f6704b647dc68586cb007a007406f83c98182270a13ac371014e16b40a090f50792138c1758e6f04ea038a26fc441028218c404380a71526170456f8201191e12a42508ad71b2a39bc3908ae71e262b92175c5c10b6e16f426f92731ed618042fc82eb195949ce2d68af3156a2b8c1f992718c762bba175c141044a0bac16982d1048e19642718c429ecf03947b380bf1cdd36566ca8ad6a3270544094812715ae2b647ea9192a4df0034572526d9e722b82935c2db15cd49a60a480dd001e0e2c1c9839115de2a4c63f8af2a47b089491e400d824a49a456d8deb017a038c56c813115ce0b9487e800ca4d3049c7408ad8a4cf004c63f52658952498e3518af0a4c318d431b8aef15c6085c6e5525f8b4a0c0421783649bc305dc6f050b1875a3fb202bc057024542ae85589ff93fe42c42668852a4bb1f9c3f584c90fdd496e40b861b1099203630b880c92c7258c4b282bd12e1496625084a719b9206e049815487f70fec72f480f901e206a92bc4ad0cb1495628d8410a4a7494c5b083eb15dd494e1f683e715d92c5614981c296272c4c1048b14a4a30c04785524f888645e42e0801906fd4936094849d01a9492e0098378a4931dec3b683cea48f083c6d152459e723ccc0fc52439a3a1af4004835ca4830a940a2829ea47f2c14447523d8caa)) (q (ReplayFast.packedGroup 6 0xb265498081093612745788aeb028e05041648ad915b62bcc0498f791a42346c0118adc98eb1bfc3b483628dcb01ec63a8ae904b606bc56d9291085e0c0404d83830dca0d7c5738765028a053464f8f171c062bc21c8c1af15b631d495b83bd15d22bac577924d1942466a164c14b029a050456b82c915b5036e8bc8aeb010206cc2d78af3072206c412d859d00f644d406d8af10296050456b8adb0592127492680430dfe00b43b4901915d1036e8bc8aeb010206c4216849925d61ffc06d8ad6a26b05240a68ad7096e2bc424d87fe8e4b2a4c092817b15ba008c3928ae7027e05240a2814d15b62b5c78b8af10126126c01c8cfd01a11c960c18ae1030a0ad43928adb02762b646c7c2a722691c960c18ae104120ad4549817b15ba008c09280930072344c36886d30e261cdc80a8ae31b1e1c945788af302960b2456b4d8f824a151c2168aeb02b2170416b8d8ea5d7126c0928081036606c48bc859d0b5e096c5758af301aa0e4437f87691c4f127c1b14d2184b61f3e040929303611c9603d85af1c7a3ce471346e5824a08442178d21093e2bc40a38f171a310b2639282c915ea2a4c0498ae7024a0204372825b19562b7401181b70362472c01c85c102e62b8436586cf15d608249558d49085a2bc40a38b1515b11b965498093024a1b9456e80231a3600e456c86cb028e1bd4578849b01a91b961648af51526024c57387cf15d60e54372804115e21b2c0a392e98dea3cde6868ad88e4b0b2457a8a9301262b9c092808301022b8c16d8d7d04b6349c3a587371d32379c14781d318aa18cc57085c105262bac3928ad90dca051c5784d7d95262b9c16d82030126338456e80231aee07545708c49186a2bac2ce86011d462bb2164ca9301262b9c1648ad9028e498a3e7c0810b823cc2372c093024a01ec0408395093e10b43b1820304122b8c57084e383ca08da164c2c9024a2a4c2718aeb0b3e10bc6be44e382a2032c073814f0592020c3148a930dca00640c3817b0306496456e837f0b861f3c66e842b09c62bb2372c0bb0592020454986e5084a10ac5778aed25d20c3c092808301022a4c670825b1e6e2ba40198c6b075644bc12485bb22560dda372c0bb024a020437242c981022a4c037820b042208145708ae715c6060c0a4814515ae2b6416492e995ba008c6bf8d1a859332ac1648aaea5c7021c10b8f8e89c7138c2454f2b88860dfa72ec20b15ea07fc5718f2b1cb94a6e94d859d036d4a6e03792e315c632ac94d8adca5c707fc941527da5c62b9c972927d15c14b9e0c191cb2502375a971c20304224b8a972c1ff04164b8e5718af5016210e46cf5283a3962b826ebc0a9042a06cc0218ad7005a375c054804b15de2bcc1df85c10c6a2bd26ebc02d15d216740d78adb01522bcc12d839d00960ecc575849d249a328480c4dc1871e4a12640c0ad1bad09de13b86590616030461d848696230ed457948e1860a0d7a0d7cdc115d60ca45888af325062bbc0228ae51ba232042bf8011001e376456b849d11c206bc0d99121042a25367c78af4835f06bc8358e9f096e2532470cc8100222c445798dc115d64a0c57780451ba215fc19491cb11c206d483589029b832c445798329014e370457881410882021c1118af51b3e3e3e31b8ae29b833e3c6e0528d8d462bd27ddc3b3168e319a7c7c329252645e26e0caf506523e3c6dfc6a315cd341e12e8dab0e461da424e901886532c4457980a706522bd46838ae31b9e012c0218add005a18d44b08d6187662bba683cb1124e90ca656f8b1115e6029c6838ae306522bac02583b324e10ca65888af325062bbc0228ae906020e442d18201014e010c6e8801d15ba15fc0ba83289a0f0864053928b04712c465888aeb1ac22bd49718d07085a10845788aef077a31ea683c0a718ea2ba49468adf23ca37047c18d070ece2b5c67a8dbf04b63eea7c7cae5044209a47c78c809c37386c06a4b11876a2c42970c38107420de41838ae89f773eec97052e395ca40dc57152e19ba22b7296fd2dd15de0854571822315ea07f43b5870d010a02043518af10a7a15042aa8adb05b6056296ec21515c6088c94352db826a097469a8d411a8e001c0d552d983fa085410b8adf15ce05e412e81ab0df63dba96bcaf5010a01f4212842f08622bbc5758af106e60dc42b9848b0a5611a296ac1f303aa23da969c12902564b4656b827915cd3cae2d78af300fe01ec03e8f2b152602ac95992cd95de44b631d8ae29e57170457585af15e602240118395007a1b2c6a48f2b1e1a2b8a795c0b115de3cac210842515d6170457a4f2b815a2b6c0588aef011201fc03d86f50ebe008c2ce92cd15d60e3c79587a5250a125c00486d10e264b44039820904162b9c57a85b90b7e44b456b849f019e2bc412d90330a7a0b5c2a08158a25b09e407280bf22594b463e7876b15ae049c0958ad915ce09e478352cd81622bbc01185b515e60e9c942859d0d96342c7b38adf0b8216d457a92cb8c6a2bca7b3c177040e069a67dc0a91526008c0588aef011201ec03b841f0842108c2128aed15d62bc457a830f0952422c8e083811ece170412d8adf034a33ec01e4e5d81522a4c0568adb01622bbc044807d1cba2b7c96692cb03654b3604480a9152602c457780ad15b6397456f807d25a22bac96681b2a5a302b456d80a91526) (ReplayFast.packedGroup 6 0x2bbc0d78adb08820ddc2548ad70252128424b913f0b3a001c03b842515ea39bc0a58ae7044a386c12d824105a9052e12e8fff23ed036e0d78adb08820ddc2548ad70252125c89f859d000e02ac06d8af51ed62b9c12e808701aa087c37e8ae1022333d47b440db835e2b6c56b81290699001e06d8a93000e0e0438740db800e06141d28aee800f036c56f818515de001c2118af1029a2b9c0a58ad704ba050456d81471e2e025c2a683b91b61001e0c28aef012e036c56f812506522b6c0038ae7029205140a68ad715b23c5c578854909361d3468e80d10222083c37f877f0f06114426884cf0c2647bc33090f2800f0614577809707220ca456d80db15be049410680790e26001c56b814b15e215240ac83b980f6020416b82db04722b8a003c0db15be06145778097024a083469a8d4704ba06ac0038d188653061457780970722036c56f8125065204fc5498ae7041a368a04bc097013634821c8c59d07722bac0c28aef01b62b7c1c88a93035e2b6c3d683b5075e2bcc57485a10a9a2bd41dc8aeb030a2bbc09287cf2382125c58a80790ed61e343bc845107ca31b426985330a522bc258ac0db25ea2b7a3e7c18515de2bb49298303249211423d6c3b915d6020c03d8b4706f10e463d680db15be08340d18ae725d60e423d6c59d07722bac04187ad15d239448c88af28f5b009497843b981b62b7c1dc8ad702922b9c106818515de04f456d809b0f5a2a4c1c784211f12169457a808301024ad23e3c02515d11eb6387818515de10841dc8ad7024a036c56f813d15b6026c0a48ae7041a34d4697814b15e2020c040838109320d8c75d859d228d0ee60c28aef0842036c56f849d07722b6c194813b027e2a4c56c8ae7012e1f1a1dcc49d030a2bbc1c5842101b62b7c092809b0a9a1f3c37f8d1f0ed21dfc3c1871106c63aec22884cf09a2383c0ac86130a060ac469a82010f5906160c28a93035e2b6c1dc86ff162a2b5c3e78aeb07663de23e7c0db15be49343e79134962b407457181851526399c58a8af301b62b7c03d81491b9e2b9c56e8043041a05d40098c67034d399e39183b98ed23de458a8af3030a2a4c06d8adf07020ecc1dc8aeb15d2168c80c8499093a399c578501d962a2bcc0c28a93035e2b6c06d8adf024a080404c8f7907020ecc1dc8aeb15d2168c18091bf251a10b43918af10ed2052c1b08fc7893a2b5a633c59d0b46319c5754f79830a1c3c5494e6782962b5a6f7c42d1ef22baa58ac18515260ef4387c07b0095061606d8adf024a0614579870f15ce04fc0a48145029a2b6c56b8f1715e2024c58a8def15d63de47338c9f0f662b9424b8e651fe62b8c5748201004a344a733c18515e61c3c573814d15e2052456b81451e2e04fc56d8093162a37bc5758f79024a1b446ba8add1cce01e27bcc43108522bd49488aec9ccf036c56f8081040e08047334def8e1e2b9c0a28ad9027e2b6c049814d15e2052456b8f1701b62b7c0928081085a127c7e38fb7227a327c57182070da22b846ba872515b92c561c083b707622ba45758025203a3f1a387c18515e6036c56f8125010208347bc8ad7029604f45788adb01261c3c5718b1525f21c346f752f9824a36ec3b58aed086210b457a8aeb07624a461878fec962b0b5c72c470f9ef22b5c09e8adb0126052c578812505b637bc7bc8ad7027a2b6c049814b15e2036c56f820d024a1c3c3868d170ed64a4458a8af49ef3036c56f825d024a3de46b580d515b2051c97bc49b15e13de637e8cf51ef13ff66378af49ef3036c56f825d024a02042e68ffd1b56025456e8e6795c22b8c392c1e51ce5061606d8adf1ef2024c56d813d027604fc56b8ad915ce09740c28e670dfa327c0018cf50da21c942ce91f6a5d733f40204f799ef24642352c2a90d49464606d8adf25d62bc41d480410d961b3c37a8d2d15ce05240a28ad715b2126c78b9190a5eb081c979c60115c14bc60928d12a5df15cc30085c69ef3020c03d807125d62bc42148aed1ef20e041d08fc915d13de69488af500e24bac578842d15d63de4976c6cb00814bae06d8adf024a052c0a68ad725271734573529180e201dc06d8adf024a10c4578814b029a3654573528d80ee036c56f85a3085a06a4578814b029a2b5c89ac25d15cd3de668586f500ee036c56f8f790b3a34ac0d381a915c2001c89a8ad704ba2b9c09f814d15b62bc424d87b2a26b052c57884291f8b18045764f798dea352403880db15be04947bc8ae7162a2bc40a585cd15ad3de609f8149028a053456d8ad71e2e2bc43d98429092e47045764b1580e201dc06d8adf024a10a45768d9502862b643008ae102f22c5279bc099012a348656d81af15251f3e0928149028a053456b8f171f8a2bc2392c039007e025c1d0839515de2ba46358aea830b04f409d8184872305240a281859e6e2b5a06dc0db25021f3a06dc0db1a42061206dc39115e61f3c06d8af52526375c7c746e5a4f62b9a1c8c7cf04b6036c57a8ad700f602043928aeb0dca16740d9801100320e44023472581024a4c164c5b50365061656b812501022a4c0c280930592035464f86d1008200e41d4839300462bcc5758f7915b9036e06d807b0022010c3924d8f95c22b7457181f303aa23ca0c2cadb027e2b9c0a08af1030a036c946418595b604fc573813b15b206140c18d8f15c1)))) (q (q (q (ReplayFast.packedGroup 6 0x39c62dd85c30cb108261418af5085e167400380e30cee19642d58af3072a49bc35d406f83fa005403782090361386e57780ab15260e5402042099ce22bd41048aeb00de01dc05a800704b6092c75c859d0b5e16e4317828315e644ac060848515ae14fc5788e031d3a1bfc57687690c02389c570838d1c362bba75cc06f03fa39ce00a81b29ce301bc0fe8015036208447388ae69ccf005c00a8f230b8217f41258e72841301bc73386e5049601bc00b821104122bd457085c10bfe39ce8958f2a9ce349ec0374e6780de07f472ac0150361390e7b88aec8a53035c6509194850716e48b1406f95be081c570820d15ce0a0c14d8017001e426c037820f15ea005400385ff0a522bc471c8481209612ac0634e399c86387e242853e8a532b7c1038ae1041e2bd43008aed041a2b9c141829b15b20a3c1008ae3000e07f403792b315262aec56d8da915de01dc03980b5002e152426a8f710e0a1c2c36787730f1e0f4c2948005060a125c575908b07021d32141cadf04022b8c00381fd00de08345738087040e2b8400a8cbf04623ae2037cadf1b522bbc1038ae104022b8c1068ae7041e2bd403781fd016a001c2228af11c3e0b5468282d104b6092c56d82d705c617fc2a4828304fa36c456b4e1f841e2bd421f8aed08862bac182844515e2081c570820d15ce01dc05a828f05362b6426a8f710e161dcc1e94da9841e2bd400384391b51386e972820715bd376672a8f709b9b04e4006826b15cd1f261c085450846025c3bf878f08a20f9463684d30b6e14a23c5c3551526151421180971b9a2b8c6ec8af3075a2ba48bb85b70d961b543c5877f0a521f2426983e518d9376621d86351ff9373621d8dcd15d239442314dcd9526108c04b91771b9a1b3c57385b70c724aac9798af48b6f04dc099813915ae2b642db8ae69b9b10ec31c8e0115e9361600380de99d3108c04b8ce899bb037c56b41879a9a496457881870a8a2bd40c18ae10416109404b80191b0a0de48cf8381076a2ba45498dcd1e3a11f466e84ad15ae04dc674cce922ed3736212844915da494c3e783032491361621d860c9a9b00641bf91c11e560dec5768af508822bc420e92cb07020ed41d68a9315d22a6c2a280251b0935161d88e109a6717b44af8af29a4310942178aef18e7372c5754c67825202d40008f17255e3512004c1350d9e025c9558ae10d961d7c06580090ed608341018adf15c6319c5498f390b3a17043d28aea98cf060c79c91cb0b5e375a5a3c135012e2c545a386cb0d9e1d7c37a80d5019e125c0048ab715ea493c57584210f4a4aac2ce926c968f025c1d2803a962b04d404b80050002008c0678add0dfe347c79987690b3a1e9457585c115ea2ade21282111a691c96573813902562bc456d80ad0e492a9e57386cb0d9e1dac6968af115ca1c96573813515ae04c456c80bd02562b6c003800d05da099c06f816f053e14ac08446b78d961d7c36683811cca0ec41db8ae715d62ba410683010c5a2b840bc86b7016a1c9410c8af5085e16941af47258c5a2b847328ae70da21c4c3658d49000e39647398c7305ae074c56d81bd1ad204ac1478ad9255e0552316c2130e490e462ce8390857f18ac57584210c6a2bcc31682be8fa32ba4575830108420e0404b8007087a1f4457a8aa715b62adc05492b31b3e369410b8adf15c22b9c2d2812b24424aaa55bc44907812a9e22481af07811f4621e8449000e086495983c084e31e3c3b48ae9000e137c575842123363e0c31c8ad7092e126457a8af10bfa037c8ea8ae50496030413844df8702153404b84df15e2108c096863b08a218e457983e515ea31b42d684d32382125c29444df88c64a1c2a68151012e11242218229076a16b47288a9301662ba48bb86d10e26137c645926b02b11f3e04b844915da494c20f84508f5b110c003878d84324aca3c1c0071f951dee1de80b100951de610c8d4c8e9b024c01d470f8c522b946398ab704264832299c7231a161da4365835f000a00fa267c4cf027204b45738adb253238e2268cdd915c9133e1c78097085e082c3b586cb099e14cc2d28adf1e661342299c20b085e025c1c786ba899f025c3748cf50dd61da41c780070b3a1e94713836300162b5c24b80e304b606ac95442bf812e06bc7418adb15d204b41c18d328383085411b81d30c523f8c1ab843d05122bb46c587611a2e1db426785b30a662b8410590390fa2070414782bf01d62b9c56c84e5240d14ce21e8aed1b161da436a838f012e0794268ce7115b9133e79c81b307e72b840b983b9841606fa144c59d07722b7c10a9027047208dc92286250bda0a2457243b98b3a169477e8af48723169479c8ade869b1af41ae41858156012a06dc0db002606145798c7f0026373457191e5035e2b6c04c830f15da0c1c5748311002e001c5779253083e15341cb84510ef61de43b6876b255a3fc4094812715ce134c56b8ad91c3e12a407290692281061606d830f060e2ba40c28aef0826494c1cc8838830b036c0558b4681b7110489f80db15be17042da8af515e618d40c28aee8653001c0fe8205069906165798007015601146e991971b3e41ac2bf890281b7061406d8aef088206bc56d8007065207f4100834da5662b8a194d13f0b3a11041bb849709522b5c094814b15ce025c7d88aa715c20fcc56c418581b6) (ReplayFast.packedGroup 6 0xd6457385fd00ea04a40978adb15b2030c062870906fe1c147378aef1e5a2bd41d892e315e51c260068ad7016a125c069470581c62b8c00b837f1cde4a1a2fec00d15ae02d40674359801a2b5c05a8135019d038e0068ad700de02d400b83590432085410b821315ea2b7c5738ae1026a038c69a809715de17f41d88af30b423da467a86fd1cf917f61bb8379092e16747b284538df63da21acc00d15ae01bc05a8007010e02240568adb02523462153cd2115ea17040d94209842a04ce00a8d7e81c7347c6a380d71bf23da206ccd410183096c0da40bd8e0a351c0bc825d0349003603780b5002e02f405f80c115b2003409980d915ea0864112821f15c62b9c5708f3705263bf40718aeb1ef22bc47958aed1ee210a468440e3801a036457a822315be114c10f8ae11b56096c00380e3001a036457a822315be114c10f8ae102f201bc007821915c6069c2d18af3017a2b641128ae705263cdc05f82a70266030405a80151b1e082407887091a1e1cb403c8d69085a074c578819f09563862104c00f001a01f406c8af504462b7c10c8ae3043e2b84229817900de069c0218a931e6e04cc26982090d9a1b8c213842106b22bb4577918b18ca1f1a104c00d01b22bd411280bd043e2b645738ae10526088c1044453801a036457a822315be02f456c822515ce087c570829302f201bc7fe40d9801a03645718213042a2b8456f84530e3617f42ce8d2a8bfb114c38d800d01b22b8c10a8adf04262b840bc85fd1efe2baa2fec00d01b22b8c05e821715ce02fc042801706fe32cc9314453817a2b6400680d915c6085c573821315c20a4c10a820995be05e40378ff081b3003404280c1017e005c00a845315be08245758e7106fe03640da420988a62b7c79b85fd15262b9405f80c100de00541368209036917f6006807d1c81114e79b8133001a021400b845315e210c42fe8a930c062bac387859d0b422c441bc470f8c062bac79b807d1f162b7431b8b111ba5180e79b85a51f162b7431c8d2515dd17f6099806f1a6a34bc3748cf5000e17f457585a51efe1c64005825b06ca125c07145fd826601bc0068085018202fc00b845709e30e0464e84ad87522bca22bcda31b0e32b42ce802515e639445744453802e114c212842f15de2bac2548d4524e9114e79b800f08a62a4c31b863915e631fc5774453826601bc69a800d010a005c2298aeb072649ca229c4a906fe0ddc2ce827d8702368a099c00d010a01f405e8ad9018202fc037801700da04cc093813115e22b6c5738c8b035e088457a8a9315be09f45758393205d09f600392e309522bcc64d837e801b001c006808708a62b6c796827d15ea3204950445389e22bac13e8af5000e005c22b8431084a34845788aef15c612a4708918708a63cba22bc0bd15b2049c13e8af50c56395456f806f000e0034043808909e22bac22b8aed04fa2bd47298ae7018202fc00b8fb115c2180c32c9261095a2bcc2d8837e89e309f457a8007001a021c0448e5315ce395456f80bd15b201bc2d2842f0bfa2b6c09384f08bfb02240d78f2d071640bc549445784fa2bd42158007001a021c0448e5315ce02f456c80bf00de02d42fe8aeb08ae036465982d515e20a3c0998d091ee1115e2fe8aeb04fa2bd421583cb000e003404380891ca62b9c72a8adf017a2b64060806f016a005c1bf859d08ae378457845fd84fa2bd472a8adf0b4a1c3a13ec00d0c66001c05e80bf0182394c573827d15da1674737870f15d509f62fe860104fa1962387c007001a021c0448e5315ce395456f80bd15b201bc21384f1024e2b6c0d78f2d07163e2454944f18e3246fc12d926888af04cc38c807904b6343c6ec443b84d62b9213ec27d1fdd00360068e5315ce395456f80bd15b2030404b8f2315de2bd421a843708662bac57884f115da169426a843b152602540498ae315b60e4c3878a5708ae39d221dcad9012e2bbc2198aed086e2bc426a843515ea06bc56d809915c610ec3bd85c888772b7c04b8aef086a2bac2d28954801b394c573843b15ca09ac006443b883a395456f80bd15b201bc00786e91a6a1bac67a8d2f0ee636bc57a8f83087610cc5758aef0b4a491c20e807f06be1e947f14f83817a2b64037841d1caa2b7c37587731b5e3e0a7f1ca930702011a7c1caed15ea107403786eb0ee634d43678d2f1d8a3e0c26a8af1088210dc5758aef0b4a0c141af844b079d3e0e20e8017001e0f4c1e8830506060f945758ae9069e0e041d792bc9b5f10742218445087e2bac5788daf15d9394e05e8ad900de04c47298f231f0610742218445087e1bac5758af115da1dcc6d7c4d51b5d3e0e7298f23017a2b640988e5515be030405f806f000e3e0c2ce8e6f15d63ffc5708fe30c022bc4576842d09aa49da7ffc06f02f20a4c6958ffd8e363fc668b81c29fc717fc30086590cee488c255853e9f0718cc7294f2b9e5617f492b4f7989523caa791c0070112025c043843915dd394e0038af51ca6022404b808715de10dc9314e5395ea02f456c81311caa2b7c0378efd1e4634d46978e53092e499457585a51ed746f41b24e53a4c63c8c00b8e5315d6475472a8adf0b4a02f456c806f0262096c38c4f23817e02f4218842f08562bc45758aed1966470277ec0071dfa19dc33c80e29dfb030405f8eb98ae6196272ad2811ca9)) (q (ReplayFast.packedGroup 6 0x2b5c003841d0842021c57780ab1e5a2a4c7df8ada817b3cdc0d58af500f22b7c00680e722d22b5c09780d115d601bc05a8007010a089410f8ae715c2097414980bd04ea03c421684d315e246b429f41ab80f22b7c0068ad7025e0344575806f0b4a10bc1d984f115c63cdc0d5825d095a2b9a278c3b301a22bac03c8adf0b4a003456b821315c2127496c43b381a22bac03c8adf0b4a003456b80b5000e0ecc2788089012e3cdc060808715de2b8c12e843708662b9c5728af115da0b8c6fd8db689e30344575842f00f22b7c0068ad7025e01bc3748cf509e22b8c3018f7f152616a60018d1289e3003456b807915be06ac572825d15ce0ecc3c1448b9b162bb20d5c0d103562baa1d9c0d115d610bc03c8adf0b4a003456b812f00de096c38c80c181a22bac0068ad7016a001c0448097010e2bbc21b843315e23a745764079802a01e40608f371fc22b8a060c0e700f20ecc00a80c104e90ece0688aeb001a0054003841d085e10b457a8af1044606e4043824b018e121413ec48121e901e600a8079044204ce93d81b080f300340739169002a01e45798133012e3cdc5778ae31ab208543bd8e5904960a0454982ed01262b6a099cae700f22bcc2d585af026603445758af5035710bc0d5427581a22bac0d5c00d15ae04bc05a806f093a3502099c0d115d62bd4217800d15ae04bc03780b5002e005412d820915c63cdc0d891cb0dc602145708703052603c4269848a80f3039c0688aeb001a2b5c00385d10356088c7918079083a10840438aef1e5a386c05880ab15b61b2c57186f51a1a096c6be4079801a034407385d10356088c79185b915ae04bc575806f016a005c0078015000e01e464f81331c063dbc5788497088a14fc24289c3036106ae8b48c230b8a194c06340e3886a2bba06dc0c3018a39c2068c275152606ac2ce80e304b6003456b806f002e0ecc56f825d15ce2b94068806d026e04a40978af115b62b6422082e5018603147828ae102f2069c68586cb09e20102068c00d15ae038c1d98adf15ca097457380db0356167412d806f000e12b40688fcb15c503460068ad704ea2a4c06d81ab0b3a01bc05a80171e6e16a42218da1193e034424b827d06ed16a603780db035616740068ad701c6097457384ad15ea18dc57981ab0b6216a457a80e304b6005c0078015000e18e45778d4520960b52256c217043a2b8c5708f371f610ece0d580e304b600542e085b51ab22bd47c78af284eb038c12d800d15ae00542568ae704ba2b7c13a81b107664b7457744ad84ea06ac003836f076a1b845798087044a085c4a64275801e012206dc27501b62b9a13ac275152606ac071825b001a2b5c00b801504ba2b7c2e091cb03624b5c96e8c6115dd036e13a8a93083a06ac00b800701b6021c78f822525ae2bd4630926681b71b8405580db15de108c578427584ea01c403a841d035616740068ad700de02d400b804107020ddc24b80d1193e368456f85b5095909d601b8075083a038c12d800d15ae02d436586f51a16034424b870f15de107c212842304ea2bb457a8af10f4a2b7c12e870915ce2b9496480b28e1f005c20e80b500ea003456b86cb0dea034424b837701c6001c1d88af309362bc41d58ae30e1e117c29e470f8d96342c20e81ab0e122b7c2e0863715e91c260d5859d01c6003456b800704ba34ac26fcae71e3e2b821d5c00d15ae001c38741ab801a2b5c05a801703560dfc1bc849709be2bbc1d98a93075601d403880d119fa1f1a1d5c01703560de426f8aef07662a4c1d58ae9004a00341c0837f092e2b5c05a870915e204dc0688c9f0da200fa384c4df15de06ac071800d15ae001c3848ae30e1f38c40588ae71b3e097456f4709802e06ac1bc84df15de0ec4579800d15ae001c79b8709025204d456d8ae71e5a322c9718af489bf06ac0068ad70e1e2bc426f8129026a2b6c5738abb15c61dfe31c92ce89bf005c0d5837f001a137c549809706f20e0424b8ad7016a4bac06844df802e06ac1bf83790702125c0068ad7016a06bc1da83af15b62bcc57481290a9a18d40688af50dfe1eb43bf878f15c6137c3e7470f812e005c0d5837f092e003456b806f016a04dc2118d1c8e13005c0d5837f092e0d660068ad700de0a9e05a8d1c84e30a6c57041ab801a2b5c03780b5083a110421a8af115de04dc04b8d1d001a2b5c22092f681c7003456b806f016a038c20e8441086a2bc45778137012e126c6a040e3801e09c40d58aef01c6417454940e381c62b8c79b801704e20de42ce837700de1c2464f86d11b422b7c2da8af307520102071c1ab15de005c138837906ee001c07180b11b961de46d292d68357005c13883790b3a0ddc037809706b22bc406d8a930e1e1c241d28ae30dfa327c1538cf50da22b7c01d800303551c3e00b827106ee1c2464f83a50da22c421acc097002e09c41bb8497001a2b5c03780b5026e108c6a0427187020d6464f86d104e22a4c3878adf054e2b8c588cf37008125568cf8af28f8f0ec41d58af31ae22ba23d2c4251cce2bd2153c015000e038c10a82a68e1f09c45498359193e1b4437e8cf5070201bc382870f15c601c4071427186b21bfc3bf8381035e0ecc1d78adb15de2ba42a687cf04e22b8c07187ad25291c3e1c0806f0bfb17f401e4705a31617f600181a486b3003456b8017000e) (ReplayFast.packedGroup 6 0x2a4c03c8adf083a001c03780d10a7a02f406ccab115da109c57585c124b206ca05ec00700de3c5c56c80bd051e49ec16a40d19526032c20e800708aa311471185c10b7e2bac1c98427093a20f457691ff096901e6037807100ea01dc00387af1f7e2b9412d8ae720660b5416b82e7051e01e478b8ad9017a15040ac8e2301831c4c2ce8da0817b01d420e853d2026125c2698d6d0f6501e620e8007001a0a6403c8aed084e2bac05e853d2026128425384e10cb217dc35040bda24a388c2b18e6e80f32ac48928fce80df088c1128adf1f7e2b9a006c007002e003456b80d115d601e456c806f083a10bc216842708422bd45788aed15de139c1f18c6915622b6c22a8459044608641128adf15c62b9c0c28fbf152501be03c8ad9001a2b5c03780b5000e02f4578835901fe044457a8445010e03045778f2d1bb62b6c7e68ae2818303040d58ada8183034457580d915be0e2c0888af5017a2bc455a8ae3035e2a4c80f859d001a2b5c037835901fe03043b181351c462b9a0d5c0ff017a2bc40608359001a2b5c03780b52245044605e8af101fe03041ac807915b20344575800d15ae003c0888ae31bb62bbc0d58adb0bf632c454941ab81fe02f4578811115c60d640068ad701b22b7c060806f01a22bac2d292db1cae2b9a088c0d115d6036456f85a5017a2bc407f80c106b2003456b806f01e204a456d81af1d3e2a4c8cc8aee81ff0d6406c8adf01a22bac0068ad700de03fc08881ab15ea169496d8ae7042e08745718ae10c7234ac57787230ed23b9c92f8aed18ca2ba2088c08506b2036456f80bd15e20344575800d15ae02d403680971e6e2bbc57183ab0432084c06b8af515c21bf42d2811083570d6406c8adf001a2b5c03780b5037103fe1ac80d915be003456b806f016a03fc0d58af50373089457381351b2106ae03c8ad9017a2bc42738aed09a60d6406c8adf01a22bac2d28f2081ff02141ac80bd15e2003456b80b500da025c79b8aef15c60eac06b86f70eda06aa06cc0d115d6003456b849d03722b6c0d78a9301b216740068ad701fe08545718f3700de088457381351a6a34bc03c8ad9018a030c0688aeb25be0d8c33b839504f906e607f80bd15e201bc10a8ae31e6e003456b822115ce04d43758773035634d468f8085016a001c6da87b281b302f457880ff00de08545718f37001a2b5c1108ae7026a1bac3b981ab010a02d400a80071b6a03620d5c07915b2034457584d309ce40e457640ff817a2bc403c8ad9018a030c0068ad700de02d400a800701820d640d58af5050611140dc808704b63504094813515b62b9c96190f50a7a03fc0b382d083570d640d580d115d6003456b80b5002a0a9c549838f1ce616741b18765193e06c412d8f650dc90d660688aeb001a3f1a153c07915b203140068017001e00540d881b3138616ac6eb92a084fb19642d58af2841310f464341ab817a2bc406080d115d6003456b8aef1d3e2b6c094849d06b103060038089012e021c21b8aee817b005405e8adf035608846bf80bd15be06ac110800d15ae04dc0688aeb093e01bc05a8d41002a03020d5c0bd15be005457381ab04123cdc57182150183030413ac59d0365082657380d115d602d40068ad7035604dc24f806f1a8106ae05e8adf04122b8c79b825b001a2b5c09b80d10a3a01e456c80c5002a06d40d88fbd25bd02f60068ad7017a097413e8ae6817b06ac57180d115d602f457a85a504ea003456b8137093e01bc05a80c11a8109f60d58ae301a22bac05e8af50b4a09d4003825b1f962b9213ac0d115d6003456b80b50426085c5708ae704ba114c70140bd83562b8c10c8f23017906ae79b80bd801a2b5c037813701a22bac24f82a680f30344575800d15ae01bc097807915be180c57184ad1e6e167405e8af1093e10b4078c6eb0ed23daa05ec27515ce180c57180bd000e3cdc278808703562bd403c8adf001a039c0688aeb15ae005c00780f1084e10847898aed1e5a2a4c56d87af04b616c2078c27515ce180c57180bd000e3cdc2788087001a2b5c09780e700de02d400b800f0dc61c0c370825b05aa0a3c84d80f1018e134c13e46e180f22b7c0068ad7025e180c5718f37095a1674037871884eb180c571807915be003456b825d04e9180e0d58af500f22b7c0068ad7025e0344575806f016a001c10c8f2309e2021c0588aef08422b9489e8d1915e2096c12e92c915cd13c60d58af5001a2b5c09780d115d601bc20e843f088a10e43758aed15e22bbc3b484f0895b06ac57a800d15ae04bc0688aeb00de2b8c79b86030dd61da4256843f088a10e45768af115de13c6182849f07160d72256cae3001a2b5c03c8adf095a0974573825b017a039c00b800f000e13c40068ad7000e039c8b481ab15ea2b8c05e84ad04b601e456f825d15ce1b845788f37025e01bc30186e30e0602d400382d50c020a3c72146e1802e003c00a923d05aa426c8258e390549180e0068ad700f22b7c256825d15ce096c57180bd03562bd407380d115d6005c0078007084e2bb42d8c60109e30b5484d8fee895b2b8c05e807915be0344575800d15ae001c13a8ae7095a10742108f13010e3cb454987af15b512b6571827515ce3cdc0d58af5001a2b5c09780d115d601bc05a8d41093e0ece7118af084eb02f479b807915be09d40688aeb001a))) (q (q (ReplayFast.packedGroup 6 0x3400385c9062e00ac0bd801b0aea17147f3867915ae32ac8e58ce302522b8c5708ae71e6e4aaa18bc629009a01b42e48af3057e2bbc022906b05864b9c7c742c3809a2bcc15f8aef008a15fc56e806d15d610bc574838706020d7c3b08d1701562b844818177042a08dc0e983b8857f0134965406d80da01345798435037b18d4577406d800e01b456f81bd15c602a46cf41bd809a49d2036c06d15e236fc0268af3000e18dc5718217256501b60268af3035e2b6c003806d02564984573406d809a2bcc7c78329000e02a46d292b315c2085c57381bd04ba01b456b41bd9a561c7c3a4871b0eda02a415f82d71a561c6c68b8179057206f40e98234857f0034003871d05862b64147810909a6139c576842b24f20f4a026c2bf15ea013457583b51fda004c024404d809a2b8c8f2818515de025c0d78adb062e2b5c1a6c42102520e2c24e9242857f013457181850bf1013602682bf15e901360c28aef035e2b6c00387ad0bf62bac0268aec857f48bc741818515de06bc56d83b515d60afc0268af10fa22bb218bc31715de06161de8184862f17dc0d78adb001a001c1a6812d0256049c5788ae715b212a42558aeb009a2bb421e919309ce0f8c0848299062d0d362fb8007069a2b8c74180a90b6217ec1c18af515e210f425487d1251231dc56e45b1835e2b6c576804d0b622baa1c1c51d069a2b8c7418ae9035e0e0c22480070bf62bd42fe83b50aba0e5c49845fd869a0afc57145fb887e1e322fbc00d1b0916c61a68ae301524ae21a6c00d000e0d345758ae5076a012c7ed80dd009201fc2528267002632721a6c34d15d200b470b4383835e153456d434d86020e0c21091e5012e003400380df092e0d32229c421070637da0a5caeb15be080404b841d0c722bd421f844515da2bc4182838b029634d4697849906b9052e0068007025a04dc56d8ad7035e052c54991950ece1da467a86d508a617f22a5caf5088a2bc404b841d02f6060c56e8ae103fe13c4374872d1e1913c674582c9826e04e4968418789e2110c57a92cb030e0b22278c4ad000e021a0dac007088213c41d2844115c6152c1bf84970952496456b8b110d961bd40da81b304b6088406a813515cd152e00c9121250d14ce00384f1895a367a13fd2d304b62b8c79b800d000e49ec57382db04fe2b94136826f04ca2b5c9538c671e6909fe969825b1e6e003414782471d321d1c3a586cf1a4e4a9c13f8ad6895b12b481344e19c922bc2256c0b115de09a6572825b04da09a456b8b4715cd129e0118089007909e60068007092e127456b827901c9115679b8d7a88a7096c06e4415860e18ec579863921622bd21d5caf30b5a2bd21c8c6d504023cdc1aa91c1092e1f2457884a906b21dfc573435995ae04d46ca42a787260e7c5758ae9086a39420edc0b10ae6021421982371d2e079c30641d78ada16620d4c0231e6e00f43658d49000e0814786902f15c2465c56f40d187562bcc2d68aeb0b3a075c0558a93054e2b8c21c8ae506b20e4456f820115b63cdc3148449151a10540208da1203e1b2c369871300ea0344685873703b62bc40d482d705b6096c8198ae68757075c21c8de2872301f42d78632845b125c24f8cdc83af2bcc57282a715c64a3c549835915b63cdc21c8449000e105402086d10da61c4c39b81d7010d076e116815902aa1854159839083af3cdc3148a8d044a087c5738ae10256379c16d81db03ae05641c8c54b1e750d660578f3708720e442298ae10d9635241d58adf04460d62229c1af152610e40208415873e0e4c5748aeb0b5a39421d5c00d000e342c6d5825b1bd62b5c12e8ae7044a0b9420a4391800e45c21acc0070b5e465c7988ae11e1a2b72153caf3087202c410c82a706b211941498ae50162396472f8627046d0d662d78adf0ef62a4c2ce8381076e2ba40128ae5206e399456d8ae701261d3410686cb0d6e342c8e98adc854f10e4637429388ca144c234416f84f236fa0a5c00d000e38a201bcad71e6e2b8c04b8aef000e00dc01f8dcb15d60e540498adb0112052c726816f15e212dc24f8c451079052e79b8ae3012601c69458ada807f2a4c79b8ae300e2086410a821315ea2b7c57085a11a5600fc57583950a6500fe5498f3715c6086457a821715ce00fc036c00d000e499406f403f95ae3cdc571821515be085c573825d04322bd42d0821315c234ac68586cb0e3e327c04b8aef00da052c0678497000200fc1c083a11fe62ba2088c0070112025c5778f3715c61de457a8dcb010e2bac2198111060a2bb2099c215026506e631081fa83570c14215875f06be169456f859d232a125c3ac8d49001a001c0d58ae12072134c0dc8ae3042a06cc0b981c3051e0a4c13ec10915b106e600680071e6e1dac09a8cdc83570c14215875f07220d7a088c3951e1503fe0968dba81b30ec457980071b963e3a068c42d15d60ec46f740bd80de2bc456d8547100501e6058877880df001c03782191b8d01be56d8a9315c601bc0388075083a01e456f80bd15ce0b6c06c825b01a215046d881590c66000438885c10d9e2bac1c9874c81a3096c56d82db152601bc03a841d000e14f429d80d1092e2b6406a86fd0e9637d457085ff1eba099457240d995ce0b6c549806f00e201dc6be8ce115e62b742d78d77186a4a7a068c41d000e036429e40bd95b6) (ReplayFast.packedGroup 6 0x34b494c8ae682df083c0b74191809a2a4c9458adb01261074042800d000e03446e384331b522bd45788aed025a34d46978ee70f86125c66e416f809a2a4c04b8fea8223013454980d1087e122c57740799b321a7c01b8af3248a16bc57a807903b62bba071d1cb195607e203cc03715e6013454981c115e2133c5708269239501b601f8aeb009a2a4c0368aef00f238f437c843f15da362c3b486d51b82008c56e81ef01a901e620e8aeb009a2a4c01f806d15de025c1c786b51d1e021457a8f7f15be01e4576843d15e2133c5708f750472035672f8ae480f31074575803f009a2a4c0368aef071e025c74786b515ea3dfc56f803715e60f2c0e0844680db00dc01f841d010a2bcc0268a93000e034472c8dc708662bd411b8af115da01b4012802315d22b741db858f03de3bd42fa406d83a6396403c8adf00da2b7431687a315c101b67c08fdf00d901e6182807906ca1d843b28d17193e038c12d82c902de035456b40e39ab2472c1f94079801a001c03c406d860a074c7c0817523061c6c0c883811a2e15f42fa83b91dea079c570403f807e2b7c2ce803715e601b437c8af50b4a2bac071835502222bbc8ad8c6b086a08d41498e86822300dc579806d0df22bd401f8adf0b4a2bac2ce80e306aa2bb40268a9302222ba4728808504710446224842b004a0e6c92983270afa17ba071c381007e2b7c01b8af300da1be457a820f07620eb45778ae901c6001c6d2804d152600945778097007e2b7c2128087042e2a9c01d40e3888206bc578406d807e2b7c2ce803715e60134549806d1c7a08dc57a808503fa085c10985a515d63944574802501c617bc1aa8e1c81c700dc579804d15260e041d88aef012e109455380718e9a01c2036c03f15be167401b8af3000e08bc0368aef01c60444575819515c2081c0d78af10882021a0d7c3ad15d2013454985b719d1065601b8af3075a0134006800703ca369401a836706da353400d411181c60e0401b803f15be08bc0368aef012e074c579804d1526003400385a508420a2457a8af102222b8430081e515da2b74011803d0d961d7c116919482232bc404b820702f24a6457381390e4d038e01b803f15be08bc0368aef03a61674579804d152617bc2be80e315d616941c78af502222b740f28c6f087e3872088c17500464a140c887170da5038e00380870882038c2218af481c72bc494c8dbe80db001c0688af50b4a31ca01fc59d042a3ccc79c9027007e2bbc72c823703f2189466a8d32807f167401b8af31e722b84003803f15ea0854043806d15d6013454984cf05122bc201fce3d0c42491201bc04d1526003400380370b3a00fc56f85331e6606f456e802300da2bac2cf839515ea00f421f84450d962bb4578875f232a01e6572849f1c564b12036c215009a2a4c0c380e2807f00dc00385a10b462bd457582191bbd00de03c8af5009a2a4c003803715be04446d2808715c200fc6958d0b0d96010402683a9152500de036807915ea17440268a93001a001c6cf841d035e2bac61182bf15de10dc93e8af1058632ac56e819501ba00da161c04d15260e5416486bb02de00da15fc04d15260e540068097032a2b74655817b0cf23c545748453004a1da436a9284835f085400381ae80db0134549800700da2b7c29982151e662b740de819515d6372c0c38aee837b0134549800d012600dc2688ada832b013454983950046107400680071d4600f457686cb087a1d7c57883631c4e414c962406d80f22bd40268a93000e083c0888da5010e2b8401f8d2b1a161b2c0368aeb085e0652036c04d15264b840364111841e01345498007010a1074088819515d606be6e581bc832b0e547c44111809a2a4c0068007006e04443b38cf51c42037203cc04d1526001c03c821915de021c21f8aed08862bac6c587690daa0e9c04b806da57a013615f859d058601340d78ae2809b0b0c15f859d032a2bac0368af5009a2bcc0068007062e2bbc21c8045010e2ba4111821f044a0e1c1808adf15c22b9c69587231a0e1da456b8e2906c10c5e0268462857f013457982bf032a2bac0268af3062e2b7c2d1806d15ea003400381af15c618ec5778439008a021c574821f044a0e1c5708ae71a561c8c683876915ae38a480c41af832a2bac0368af5009a2bcc0d78adb000e01e410c85fb15de021c576809708420e34222830515e20d7c2a48d2f0efa114454d802d805a010a18bc06d15ea448400880430587013457982bf815202ac96641f3a57e2b5a0cac04d15e601b457a87ad15c606540559270832b01b457a87ad15c6110c0268af3035e2b6c003808703fa088c10f822515be2b845738179032a16740d38d470e6a405456e863b1ac2374a0cac06d15ea1eb4571804d15e60654938406d809a2bcc036859d0b3e2bac0ca81bc808f011c784924a832b02ac7dd406d80da0afc5778045032a07cc4b08adc83e70afc577806d15d610bc0268af3008a2ba41c3830106be1d9c67a819515be02ac6928ae303aa34ac57041d58426138a0cac31700da2bac217804d15e60afc577804515d20e1c180835f0ed202ac0d78adb1e722b8410581d525a61bac79b8ae3042a3ccc0d982c3032a08da0eacf3915c2409c8128ae303e62b740ea8904862f01b4575842f009a2bcc15f8aef008a2ba41c3830106be34bc31481af15b6)) (q (ReplayFast.packedGroup 6 0x1db40e1828f08ca0f941e884d301d609f203cc06d15d610d400e8037007e2b7c1008f37000e04447d8807909bd044601b803f15be080479b804d1526007457a806d15d610d422b811115e616741534079803a00dc01f8adf04023cdc00680070e32096c03c411195ea18dc01b40e595ce10d40038135027204ac56b8af115b612a42aa853c81bf2bd40368aeb006e0ec493a407195ea00740368aeb006e00fc56f8201009a2a4c79b807115ce037c8e0835507020ec45798359195a12a409c8af081bf00fc003806d15d6348c01b822915ea01c41138ae715be08040268a931e6e00342ce80df06e20ec41ac80e50cf24bba06fc03f00da2bac01b8af500e22b9c00e8adf040201345498f37191e125c96d8ad709522bc409c80df15e60ea465640df80e22b9c0368aeb191e007401b8f37007e2b7c100849725b62b5c252830f086a327406ac00d000e03741338ae480e301b45758435009a2a4c01b803f15be001c78f92e315c22bcc1d883550b3a07046958ae91a160094365839f231500760368aeb006e00fc56f8201009a2a4c79b8007083a00741ac8ae71e3e2b840388aef01aa037c57a8c6b08562ba4576802506aa00e41d886cb15e6342c2d08d2a80e301c45788037007e2b7c1008f37009a2a4c00e835915ce10946458af481bf001c0368aeb01aa2bd42158aed1a46107401b803f15be080479b804d152600741ac8ae71e3e2b842ce92d71a56323c68586cb0f8d03560388af1006e00fc56f82011e6e0134549801d06b20baa038c037007e2b7c1008f37009a2a4c00e835915ce001c211843108522bbc57a8aed044a348a00ec06d15d601345498037007e2b7c006800701ba037c12d84a509522bc4211843108522bbc57a8aed01a20c3c69183a9043e2b846d58d0b0d96462c6b7801d15d209247fb8c6a80db01b403a807080db00fc56f806d15de025c0268a93006e080479b83931f11025e2d285a301a22bd2038c037007e2b7c100804d15263cdc0388af50b4a10bc2d48cee80e301b45778037007e2b7c100804d15263cdc06885a3072a3634576860115c234ac68592ec80db0d5c01b803f15be013454980072332052c57a806d20522b82036c03f15be013454980370402108479b838f1f1216748cc8af506ae052c0368ae7044a01c404b8e4f15ad025e09b83b280e300fc56f8421009a2a4c1c7803704023cdc3b592ec80db00fc56f817908420134549838f006e080479b800d000e01b469a87631a8e125c08881a480db10840268a93071e00dc01f8adf04020034003813515ae01b40d287231a161b2c8c5800501be125c734406d826a064201fc037007e088c57a85f9007e00dc036838104422b9c1118af503fa3cdc0268a930c6e2bcc1d883b715d62ba42178301004a00f46c386cb027204c4095875f03562bc456c8adb06ba2bb42aa8497041101b601f822315ea00dc93a803f0436088c0368aeb0b6a398c1aa83130c1901b601f822315ea01c40368085006e0134549809715ba06540d440978b1e409486085f080e301345498ae9071201b401f821b15c200dc1148071204a4b5456e4071809a2a4c5748389004a00fc1118af5085e088457381fd006e3cdc0268a932546361a036c03f04462bd4217821b010a00dc79b804d152616742d5806d15da07047488ae880db0f2c306403f800e00fc5778d2315da01c40368aea80e300fc57780071b9101b601f8aef000e01b46e28af080db01345498393084e00fc57780371e6e0134549806d01a22bd410284f10d76361c2ce80231e622b72036c037009a2a4c003808708722bd42cf82050b6e363201fc037045200fc8968af2807f00dc01f85af250d00fe01b8229000e4a840d9854b010d00de0268a9315c600dc579806d00e22bbc01f8adf042a16d40c3407984ba4b1a01fc07115de025c571806d007e001c57280d51b4a01e420e844108862b745788af502ea3e041078cf502de33ba06acae500e22bbc04b8ae300da00fc0038ae1040e34ac6a38cf501aa021c20e84410dd22bc40b7cdcd1eda2b5a06ac0970432085c57a8ae70e4a2ada03cc1d515c501c65718007006e2bcc03684351b3e2b7c0388da515c205e41d884690526034457a915b007e08d48d181d300f21c6c68b83b880f308d47b38add1db6066c2fa4071806e2bcc0368435076206bc0688af5000e3694570820b0526456c1f2803f02f208dc10b80d515ce0fdc2028aed15d210ac18183cf0ede1dc46a3872d1c963da2036c03f006e2bcc575806d00f2034457a816f00e2119414981bd07ca10bc0268a9301aa0fdc2028aed15d20e241e78da706bd06f6182830115da07045744071876e2ba4180804d15260edc5748025070210bc1af87690daa01c20d7c465052611a43138eac82df05bc01b8af300f201b4575804d152606f457681c115d20e24575803715e601b403c81bd15da0704574830101a206bc57a41c1876e3f220decaeb006e01e40688af5085e00fc182819506be1d8468b8239046a084c0e98ae102f20ee20d7c42f194a460c0bc8add0c5a2b820cac04d07262a4a0c8c25b24de2b5a0b7cd5f15bd01e603c8aee8223096c12e929680f301b40038d9f15be2bac0b78af50432021a036caeb010a01b411c841d007e00dc0268a9300f22b7c9458adb01260644577816f15ea11140888af11a5e) (ReplayFast.packedGroup 6 0x2bac0448039004a1f1c0008ae918d63fcc2ce84971b42327c3d9409780f2007403e927f009a2a4c03a8ae300f20074044807d000e35d436586d31a921cdc04b8ae1202a02bc573409780ea2b8c03c800300da2bac61a8c490b6a49d457a407580f2000c03a800b15ae0074044807d009a2a4c00380b11a422bbc57a842300de2bc456f8ae525924a4a03cc00304b601e456f807500162b5c00e8089009a1c845494079803a0134549806f15de3cb4058827f15b501be0368aeb009a2a4c211842515e22bd42e081b480db002c56b801d009a1084217842d15de3cb401fcaf500de2bc2001c00b15ae01e40758079012e1b2c3af8d4900162b5c0978ad9007e000c56f806d15c60304139827b019a2bac06a8add1e1a2b840c181b91e05035600e8f2d00fa00340bd807115d209d422940cd803a3cb40058ad7026e2bc40978ad9009a2a4c0da8ea11ce1030600e8079012e1b2c6a4800b15ae04bc56c803f00062b7c0368ae3011201f40268a93001a001c0608ae1015e330a060cc5102c23c12057c1771b2501e60018adf00162b5c00e8089009a2a4c68980010046346456e825b00f1000e01f800b15ae007404480af00061b2c0608adb02521daa001c097000503061728ae4815f01b4571803f00162b5c00e807d009a2a4c0038003025e04dc0948ad915e22b6c79680970d96342c0578aeb23322bd4819825b05a236ac13840af803a002c56b812915b63cb409b8af1007e18ec31c83ab0efd025e00e800b15ae04a456d803d807a3cb2001c06d15c6002c56b801d011201fc0268a930ed634d46898fb70d96351c00184970082069c1c0835b0b3a0df4575406d80162b5c00e80ad15b604a40588aef01120134549876b01c900fe00e8089009a2a4c0058ad715ce04d401f85cd15bd00fe01f804d152601b40118add00f305ec00e807d036101b60058ad715ce04d40268a93003a02246894025809a2a4c012801d0112013401c8a92807f2b9c01f8adf04b6002c56b8135003a02240268a930ed634d4365870d1a3e01e4036910315d101e60058ad7026a0074044804d152600340038aef1e5a02c456d8ae31a1a0b6c6fe8ad92562206a036c00b15ae04d40268a93003a02243b586cb00fe0034224806d01662b94132826f00e22b74011929d1b0e2bac1d3895480e305ec78a406d809a09a4549403f80162b5c5738135003a022402685cd152500de0f28234801700dc56f807104b601b4685801d001602b456d80b115de022401f8dab0d9e2b8421d8ae70256083455b876b15ea107c7e24071801617dc00e804d152601e456f84ad0cee01c203cc01d001602b456d85f700f22bac25480b115de15340268a93074a401c04b895906e224c204bc01d001602b456d80b115de17dc03c8aeb0a9a12a48038af100da125c044804d0b3a1e2c57680ff0346244203cc06d0ebe007400580ad15b602c457785f7092e02240268a93001a0e3c2108ebb232a2bd4576860115c2081c3b1812d09c101c6036875f003a002c0588aef0bee125c03e804d152612b4655859d15ba3c946ac84a502e62bac67d8f2680db1b2c01fc01d001602c4577803d811201343ad8a9280172b8c01b8adf04020134549801d0112002c1d283a915de2bcc01e80c1054d002e2fb800b15d612a4578804d15262b8c01b8adf003a022422a87110efa00f457784230a8a114420a863b153618e45748af315da2bd488185ad072100f62fb800b15d612a45788ae3003a02240578adb025a151c0ac8ae505ae0b6c573826b21f9002e571803715be08042fb8497007a1b2c3af8d0b032a00fc04b81a700160d8201fc5f7092e00f4365875f032a2b8c01b8adf0402013400e8d0b001a2bbc059842106ba002c0d2825b1bd500f6006800701ba01345498ae3006e2b7c2fb8497003a0224006825b0cf600fc57884a30726129c01e8add004a03546488f1515d100fe100804d15260074216803f025a2b6c796838b1b821c140028e690e4500fe00e8089009a2a4c078809715de0e3c3b14037801a001c94080dc803b01b45758079003a11042db8af0803b00fc56f807900e22b5c09a8ae7000e3c7c570801d006e1b2c6858dab019a1ffa038c01d0bed00de00e807115de01b4575804d152600dc79b910300822ba41c0830706ed00760388aef009a2a4c01b803f15be3cdc00380df15ce3c7c570801d0b3a34ac68580e58d961d6a00ec0df15ce01e40388aef006e007456b81370efe2bc200ec49700e22bbc00e806d15d600dc79b804d152612a457883a50a8a1e2c22a8aed0efa114420a8a9a81bf01e40368aeb026a04e40f9407980f22b840388aef006e001c06f8087043e4a1a06fc03700da2bac0388aef08864a1a03cc07115de00740368aeb006e00fc56f8201009a2a4c79b8fb11a6a1674367910315d20c1c03c8f7b250d01e60268a93006e0e0422a4071803a01b45758037007e2b7c100804d15263cdc003843500e20344043821f15c201e469a8fb10d9e16746b78c6b15d101e6038806d15d610d40038087044a0392038c06d15d6013454980371e6e01e42ce8c6b15d20094038876f0d9e00e2038c0df00da2bac21a80790b3a0de417f807115da00746d983ce81d704a456d407980e22bb40368aeb086a001c06f807901ca3c7c570803f15be05e400e803704020034695871b1a2e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42c06486ed00760224045809516422fac01781ed003a2abc00d8bd917be0bfc359403b96a200840858bb50172032437986d104aa0964245803a893f05fc019909f033e302c2c783951821122e1cf848b0066301a0a1cf850285126e05b808f004e032437686f10dea1b6c02881d917be31548f18bd91cfa2ffa024c2590702066424d80491585126e12a82590332122e1c9839f1816427c603446b81ba04f45df4463816211a222fd09d108d105e24c849b171d104620b8fdd0821115e30c880c88ab0f740014453a0420ce42f944518cba18448d44447856e1d02221d14f1cb110f62268642887713ec52a443186720e0a216c8a509f627da215c6311d2d0ec61d8922c85bf0aec16f44299b860ae415e8896884f47c40b4855e8847140483a441d941e1404453441597fe2fa431c8c0287e311f41f843f994161324507424b8caa092c85c43f187e213a21f9c61110990fc623e8eef1d1212c2131c26305990c4e14b829506261bec69541e783ce13ba1f7c0c3020d0f5615e8d5287a7185485b434d81360d321c6c38d24610f461ec8eaa879f184423543cd8262459213ec0b104f90a9e35782a68773189c66243b783d2333a1d9c02b1ba90eb628b90e6875714241ea401f803e47d21c8c2171a090e2e33b91b4871310cc1fc43878a1635721c1c61d1c7d050e0a18cea86f711f48574367855e1d521b2c50107dd0d8630a864084d309a4880435f8a263d2a1aec54121a10d6628690a886630c1c18884928653293c2918a54864f1814305844320510c7e0508ea8862f02847e84313825e47b2181c5130aca1a6c208430186020e4c1c5838515990c06180839f072e2b42180cc21074a2b2a175c6ab0ab5086e356821a85cb356c2c2429d8c4e0a74597909a85a3100c72f42818a460af462b415382a60a020b7c61302dd0b2635785151df63b0a161c7810d010afe32d9044854f1454908429b8566185435f428f847a2cfa144c2b10d7d0a0681a8f9720e509fe8f884650ab509f621c846884f719dc25a42798cba197c52442758c364862138c60b0c0a087c319426b8c560332134c267098a2142133c83b097e20f2119d03f217e214a116c217046e01ec77f4221a3963abc1528221028a0b4a113c2871cb5086e14582530ca21a320acc56902b1085611f90c683af18740eb42118a3a4132106c5670c8a3d14303420b807a194c8dd42098572354a0dbc5af036d081e100888705522212100c2af055622920f9c2b3056226020f3c101020e051c27441c395f62e6a0c5c1c3031624fa0f1ce6b06ed076e03e8e3a8317062c0e1831f1265070e802818a8383028403441bf805e04820dec1790e5235a20dac52f0aba06be21a84b6835708fc788857683533adc0cd80ae834f39ac1bd41a58336068e34f857103ad0656706868a8323449c32c418f90ca26fa006c5d90019061e30f8ea4830700640e8821f1fd105de2bd803c82eb494421786bc802b0054007819e82e700ac024416f889a18f20b0c19d1da105661928fd8829709940d6912b1e2904ce0cc8ed082230ac415488ac8213141446540ff90ce215a078c45902e103ae5408523150d039606f886910b212ec43140df81b2438442940d9899240f206ac8491096132442740d18c9e195c14040cd8c22174c2b4863d0f561602060c2b30c360fc2027c2b30c36013c28381e2817b0cdc8f940af8c4a166204bc64d0c9e32e2048c629231901e623984d880ef188430240758bea4542039c179040e06fa037c257063645ba036c621241a07d43148f4e809b0abc81540418c42072c305403f9d823b4201ec3dd1c8d00e60cc8256800f01740038c3b066247e201bca8914f629fa012c6271361008e1128ab8800b108c04883e909aa03bc3858d0f0ee61b741e6800500a5007610a8cab235608ca006d0032001002e018912e801318cc21f860a800f01748af40038c3e3a5a000c00704b600dc56f800b15ae000400e800319562b7472e92828007001c12d803715be013454980250002007457180b3040a07fc0018af515c22bac0688c35253617442df8f8d15d9001e01b8adf00162b5c0268a93004a000400e8089001a001c0048ae3016608140ff820300062bd45708ae715d603440c18395008200f497486ca801300dc56f800100162b5c00e800915ce008c5708e5d15ba05ec099402380122b9c01b8adf00162b5c0268a93004a0074044800d000e060c01e8ad91a36008c56e8d1103ca4672004c01d01622bbc01b8adf00162b5c0268a93000201dc039808904222c5457a80390d9600247d1403d8536314478181090a1e015a01bcae5009a2a4c00e8089006e2b746ba86cd0e2a00041068ae704022b8c171823503a6063a01bc001041a2b9c1008ae305c6081c01b8ae0804b000400e80ad15c6080c57381ff15c2081457a820115be01dc0268a9300062bac01286cb04f24b02012c03d0039000e000820315ce07fc570820515ea080456f927b18910006005801d01120134549800300f200047968423084a01bc5788af515be0d64572921515cd0006001804d00ea0074059802515da2b6c0368aeb00162b5c03e809715be000436586f51a1600fc22f80d9017a2bd201fcc8f06aa125c2ce92bb0f6500960058ad7009a10ac214803e80032b6c04b8adf00162b5c0268a9300ea0074059800300da) (ReplayFast.packedGroup 6 0x9246e782d707020ebc00f809b204a07f41d78c2304a907f6812859d02f606c40fe8ce3084237441368b7b17462e5c66988e085af00ac06182d7239640948c6920d1ba90b5e0bd802b04930b5c0d940c3861200ac0bd912f075e448411185bf19c2092406183391f1a0bfc6ea409b973e09b4606401fa392007c022809b1ba22f4204dc17b0056026c0d9d1c50365034e09a922681370e042ce809b01a61bfc3b4831c81a7096c00f8dd1169602dc24e80d28137007c1d78dd1179902661978f55018a270a00fc3af008a0e04094801f0132096c04d8f390b3a0d343dd86ff1a3e1da438883531c1e042c08b8b2903d21b021a9c59d06390d365af8421249a0a6624e8c748137373c8e38f31070201141d7801f01320b5c33c859d04b605ec1a983b3067208fc78a80b50186026c68887928137026c09482990f7632841a64353808a0ebc00f8099238e3cc416b920305fd0d3618e8be5183a309c20f9226863b108418e42ff9e6219e4015817b047e350c0fb830b0506189c61d8352813305ec65581b119c607f411182ff013604a42a6834d183a30b416d84251a023eb200fc129075e01140bd8b63185602dc24e801f195606c45fd81fd0446026468e842f1865007e0228381075e30ac24e8b6322721bfc3b49195185e00ac12d8dcf0086350c03e8b2d1e621b5c33c8f8d003d0c7624e836285ff2fe41a68bfa85af0ebc33c8f7685971274294429996a62d8c5af8b4f04060d32136c26d239109762f58430840315940a0855a83e315b40dec42b04e105fe2068ea882f3010421f8eb4829308a47f2414389fe41fa09ec35b160d04ee310857b0392181a098c131025e04a409a8baa826304ec093813116e904ee5b58b668257072c39540e38cb6355a064c01b036606c42428f0e818710fc8908f73090a0a0a050d1cb1e7219e47c6409f890a031a023c3b5256e16d400c804700fa06ca04ac145053248da045c08b205d024e24c849d16762dbc08a8b00811f01ec041846880cb062c60440538a0e140c463405188fa12ca010c2b312e5007e5f38b2d03b22fea00ecb51003e451400e8e89176a02e43c9825904aa09140108beb1a6e2abc6558b2117be2f640bc80511b060372028c027048a074c0cc912705fe1ae436d8e9b08d5008612a8245003a1e4c0108bff0093052406e403b817204546c4402184aa091412c879316a2007c8a2801d1d122ed4010803b164204541e68bdf23862ab2010c255048a09643c9801f228a00747448bb516a2066402480dd00f604f40218bbf0dde2b0a00ec01f228a2d445c58021003a02840288beb0f26096412a802f007641dc32a817f03a607a40f8811917be2ed46a18ac300a606f45ec81b10446181a029c1ff17fe338c5ec81791a7237fc3654051803a007c69b8258803b09645a88b21004e00845c580b7003e451400e81d304aa09148d28bb5022a01445f5808f1b110146010801f228a007412a8245234a2ed43c981d3171607bc0f280e317be2f641c881bd17fd00765a88b21004e00845c580b7003e45140288beb015a00745ec839117fe39f437b8cf7019204545da813b00a501465a88b21004e2e2c8a2805102fa31545568cbf17b202045ff825d00ca2ed408a80b70bc63432032c01f00a73a1412a405196422d44010801f228a2f7c0288115176a4694061825480a307640478b51004e2e2c05b8d888077007c017809f00c500865a88b8b177e007c8a2879304b2095432b865100422c84017809f00ca04645da810d0fb9008609480b71522009c08b808d019233e409586f105ae1b6c388805100a63f040ab81d3040213fc24d8c5e803f45145a8810b0f26007c12c8255177e091401d8b8b00422c8418e8027011a04ac5ff40219a86008201dc021003e45146a181430235008612c801f177e1e4c0858b5115860084049809517fe04ac01d8b8a825704ac05b80c919f21bb416d86f517d639f46558bd8812b007c12a824504b2451418e809505950c7608d81230a1e4502165d1450f260b3200fc4a5003d025604f82cb17d61e4c6718255048a19543289145005e025417e869b0d3a1ab408e9141028a0b54112912718260c740cd8637182217d42f6836b0b9d0c760178e7900ce0ccc1ec9254859707b4678409fa28a2d4403e807b0146028404f8beb177e2b0c01082cb02161e4c73f82d517fd0b2e0508bbf16a2027c561802101462fac8a282cb17163a245da80b9021a032437986d11a710b2e0508bbf16a2027c561802101462fac044807b00fa04a45a880b7228a1e4c12a8e85176a043467c82d705b60b2c5ff411987de14341e89126803f2b0c00f879300773a0401d401f96a22b0c01082590f26042c8a28b8b016e007c04a80c9176a1bb437986f50e021b4408c8bd91ad634e45ff8aab17d5046667191cb17fe38d45ef401f96a2008408580b701921bcc36886f10db61bb412a86510cae09643c9914502322c84045801f00a2014c0e9849b093e2fac6038aaf19560c745ef86b317b1025612a824504b21e4c0858b5102b603745c580b7012a2ed408c8b21004e032437986d1094a2b0c245801e894b374412c409584b202546e88ac2812b2d4405b87930216008406486ed0de61bd438086d1012a2ffc6b58e3517b2472c5ef409585d234e45f5403ba28a2d445da80b900420954122825902fe)) (q (ReplayFast.packedGroup 6 0x5ec000808d04a234446e8859d000a0e0424b8371012615ac2dc8ff51baa026405a812901ae1bfc3b4809b16aa40645ad409b83a600ac02180ab2392096c6a18dcf01961b5c596809b162d01c60158043015601fc03d801f02f6000404691c9050e19e41288dd100e102665e88bc517a62f045e58bbd040a04d40ba4071877e16ec1b58045032214fc61d8070811b007c6e8802b02f60ef42d985e90b5609448e4804300f601fc022865918760234049d0c322d5023629f80718aba0392023c3f52209011632c8027890a120c00d4005811a4724015804300fa3cc486d80050056010c03e8f31015600040bd802700530efc1b580db0035009e015804300fa3cc48e4801f04ca37440028679015601ec000817b077e16ec1b583710036064404f8c3b01ca310c2ae4005a392007c132802b008601f47988679015601fc03d8d431ba200040bd80470b5616bc0028659187600a434d869f0aca009c25b847d0a75009e08d853d004d00a633c86591876046c74b83150036027c88d913302e214dc013d25d160e024c06f8862800b19e40028017018a0642002c01b1e22120c23c83150206104c74980d515f6070c0028afc803f1e4c8e4400587da2e82000d1c9047e09541dd801f0056010c03e8f31011a000404c91c90cf208fc1d78dcf00e201fc03d8d431ba201141c08d11019200a401380050142387c14140a18192402c0638dd51bba07ac6448fc30a6d009e1dd802b008601f479891c90cf20ebc6e78d4301863e3406340059a2200145ca8b3716ea2e3c5c88af9082e009c08b8ea6800b344405a80a1050603140988004805300ac1d783bb003e010c03e8f312392023403f8d110192000404c817b047e373c03d8d431ba202f461d8ed9201e0a0c7b985370052028631d8b890d462e12014c029172a2e645ba8b7f171e2e440968205016d0266015804300fa3cc42b983bb0056010c03e8f31075e472411f8dcf0cf2000403880b504b6350c6e885c50cb2446c061847b018a121405090f5019e034404c40cf819604a45bc813717610266022802b008643d42ae83bb1906350c08d859d075e0e0492e8099160d02868e4802b008601f411f8f310cf201c4050911b0cb2031424280450056010c6888dd11a862c1408d90f50aba2f0c43e40a180560eec1d7801f008601f479891c90cf208fc15a830b00e202d406580c90b3a096c6e78dd1008a0e0400080a10b7a121487a855d019e216c31d8bf6819f04d404c40a1877600ac021807d1e62000406791c9026a096c6a18dd1075e0284068c41f08422d645938bc9022e383c6b187ba819f4724015804300fa3cc433c83bb047e01c409a80891a86373c6e883af018e0a0c06280010186033c210841f17722c9c5f98be301da2f22067d1c90056010c03e8f310cf20eec11f8071075e373c6a180c7018602d401583bb075e373c8e48d43008601f479882b5018e096c09a80cf0dee1b6404480d30cf20a0c03880c5000234641018b1317662f740ff8b4c818f19e4611900b0b8a01c46ea86531e82123c0fb86271bb902de31d830517122bdc2cf8d3081330a6406740058c762da431d8b85166a2dcc57b8b81021a001201dc2bb05620c32014c421084a107c614400180520ebc0228381005637446e791c90086350c12d86790112046c000808d0076031c09880b70f762c2468f871102aa03243f48099093a0b6c5fa40c98cf209ec7d2814b01a102de09880b7175e2f2c5de8b0f1782045424e83cd0a522eec7c68bce818f0e041d78029000200ac0228dd11b9e350c046803b016e046c0218089239219e412d8d1104e6320c03880c70ca611ec24085c5018603245d78bcb179e04bc16540c982521eec68f871116121fbc06c815680772db45c18aff16ee049c01d82db172634445c5408da39209b43c940019ba2350c08d91c904b601140bd802b16862d24000810f011a2ce41368b50811b049c5ad80cb0176127429487e916c209ec240912e80530ebc02283810052023459c8b5b093a03242ce8dd11b9e47245a4825b249a1bfc3b4919506c62d8421780c316c903260bd80b9805606ca04ccb93093a306a046c08d00520ebc022802b1ba2373c8e4804316ee2f2c5de825b047e1e4c03e8089093a34441378f3124262f040388d1f026a080c0628d35050610bc5e9408d811a0ecc0bd8f55018a0cbc2c4802b2392010c03e89c31e610236014801f008a00ac0e991c91b9e02640218d4300fa3cc433c809b0b7208fc046409b84b6074c31b8b190dae2e9a04cc25b008a350c5c186d7162d023632c80c500e100a61d7817b04da026200fc045003e00a40468ba481331e4c12a81b1204a088c611408d808a09b4608403b821a02e4046802719f100a600f802b02f6373c0fe9121044616fc67080291baa074c17f81e9047e010c3c98f150506022413680c5167a2dc45818027007500a60fe822319c205ec89085b90b3a16fc6e782d707020ebc00f809b084200ac1978591067204941258f552236032404c8277167a2e8c5c38b7111c202743b086d903fe2c0c0f4802883ff009c08a8f28824b164419781fd044633840bd91210b72373c16b83af003e026c015824b1eaa0f247aa832f224216e42ce822308420e045d18b8716fa446c064809911c202740ff8b711a5e34d40928ba9088a14fa0fec02b02f6) (ReplayFast.packedGroup 6 0x261c30f80030c0e0f2c1eb81cd09ba057486b41bf848204cc76380f7044504de06a8ee5029a04da051c053139e06fc4dc861101460b644dc889905621f5415f87bd04f609dc28386c5007e27141b1896707a618a431582c886c70d8c6d690a1056a487216cc899056218441b789c68147273c0df805301463b644e5861105b219841208257057e063427c8aa3138a0c6c124873e8147014c0518241154209a21b2c0fb0482035409a814d1dc9028e02989cf037e184405182d98cc226e4157896706c60b6416143638c5218ac8c489d086b714247564329856640aa182c52b00a10b9e289856485b70aac815429787c21812132c3290a421494528424b8492403a04fc2bd188234f4665851d013e0a5a060c5211f39014e0298936813f039c7fc4053803e20741258917013e014c15e88431db2184433380c104c903a607484fb1e8503062888495018203b2132c6c9057e150c21d91ce8497014c28c82db2146092c6668265081e3ab422f42db80a607fe28c8249091d04263588c58813f042440e8827013e0ab446785db1ea20b3c468862903fd082e28891ea83ff48342b986211d2e17d48e5915083ef1abc6aa410980a6146440e86671086043c85180c1831a0a0a051c2e7057d014e13c8109060a014c5268a6113a62824308866d057a028c3a28d4f23fa039c0dd81f711a6141490786290c56298c2b9820b0c1a483422e8a43079603044c941f7949a184433682bd01461d146a780e70a1e09a476a8eef14ba147486940a38fb61a643538b2b0a0618a453184551485014e00f82db060a042413c866106c6028c52489c7057a18440fb87450fb61a643538b2b00a618a45258455147d07de4638d4f23fa039c0dd81f700a6082c51f41f7a3fa06ec6a780e7057a315c90787cb0a3a18a43158775149615cc306820b241a0f7c30383cb147e262434d869f06ca09fc52340a382120b6c182836304f212fc0fb835b057a198430880a30e8a1f6c34c86a7165607fc282862908aa2342051c4c91a9e039c051836f8a0a0afa051c0a31daa23321adc85d06b627220fbc10903ee294c1adc50906b50d8e5008a05097e1424501835b9daa14ac73d83f11d120c3c25b42db803e0b6a147c629051d0d4e3a18d4f23fa0c7607381bb04150b264e8845513890a3e510845514550426164810913a6282446982bd055a0a3a084c01f060a0b240848279063a207442182bd021218443e28d3d052e20fc0749010869b020c149431d940e0c5630882be860b0b2441382ad20210b2600f8304854f059416482a6860b211c16dc2db1b7a207216dc30521920a9c855411b82361b22084c10905b6231a147c279149a29844e98a0914b2234c0848611051d0c1616582cd003e17d4181c28d18010bfe11590dc85cf271c27b89ca8147028c46342db8a0a13ec52242d78c5e18c404342cb935626e44d582bd13dd080e1018e96854311040f14299806630ea141c31b154509ee44c8501139909de44c84fb139509ce13985070a022902139c8cd09fe2312137c49301b211ec23c81990326006a136c07f010605a2132c5191db2123c23d8120826304c413283e907ce2c72132cc0507da2c7a098cb21181e0fac603412182620482125c5191db2123c24a847b08f20d3c12580310261001e1208eaf04ae3f540be800684b71464666845e849742ec1a74145828a4292124c65721bd091e08180151da1028e46984bf119101a60518068844737c475a420f851a4512102d233116a0acc4be4203991e173a0ffc5050a062312082c10509d907f63138ef483ef410c52d410989ee04220e3c51b1ded070e313806103f106fe2ed89d28367176c51641b18cce038a0c4c4490a3a1582035c06b1ea600bc0eb4175888a35e20b8c61f07ba00f430485731c45055e75f902d0ca6055a09bc50f026d055e28683dd007a47a42764155831a3b420a5c027235e006a09bced1048203ec81681bf1d8e299a09ac133026902460dd8090826b1cc475e81c7004d04c68b08122825f02b4820412d8ba61ec2094c6ad0d1a194412a408b841e022a092c6231899046e28e82a6822f0f9c26b40d981b2095a08ac2570cae47e2087c2570cae123a086c2e70d4103b6076825681e3198428380e281db195c80740db9976193c80740d98cae124a06bc0610c4e07ea06ac24121d1034e62591f881a319c434640cfa4163aba064c5110ab5031e27d91a88187061c3298ebe817315a42e98580816f072c76382a30caa091c0a680b59a2a3ad204cc09915aa45fc61540ab8caa194432b85cb2196308a050c0331cf1027e15582ad1111026e302860b043e062204cd00d071a2b4a046c5eb067a1a2434d869d1dd502265e38bb7021a2d5a014c5090a22121a00fc01f0bb6402200fca8b126d00164b18bc3247d00060bd80b9003e05ec000808d000a11241288d110056022401482a081134724000808d000a11241df802b003e05ec14383710b760dac044801b138611ec0724089800a112400f817b000202341288dd100560efc2ae91790b8616ec1b5836f1ce2139404c869f0a2a144c746808881330004046800508920efc1b7836b0b76170c0bd9179003e09446e8802b0aca047434d85e71baa02240f48e8d008a3c74181408981e201141f18e9680e3144424a400580e200ac02180ab0112472412d8dcf003e))) (q (q (ReplayFast.packedGroup 6 0x27e2267c8bb13e913164bf82b3117112e641584bf105912c625889f1055a22da258c2b10552229a254c6770caa12a489344ad8072433a255c67706e211d4257445585763002203c4551de1045608a840704ad12a61b985ce894f06348428584894b30fc772449f89f6038a24ec657075a120a24dc88509f625d2245c9df09fa27a2241d05f224d11fe4ed84fd21dd11ae53c8a7c88bb038c33286671041115619f8c3b201d0efe1e28e13077d10fe43b82b311f5085610a886f056623ca21dc8ed05662692164c2c911620ac44fd43bb8fda0acc40b42c985520ab4460426f84ee255a125c33704dd08ee08a91f9033a0eea02bc5190496043c03886af02ca449416486a100ae34a20f6c1ed047503160628c5d062300641888c3c885f144c31186a086af0d5c1df436b8ba202ac1b591268857208c264881e884b21fc283893e81d30ab407442d39d5e49041694055833201540fd40fd81fa1094276865722b1109607e84ee87cf28f427e8a38853b0f9c14e40eb81d61484541431792421754491429d853a238a16cc2d9062e2302210c42111260ab44bd442185660aac459424f849e21c4157886a883f107c44982af1185107e15882b31309105e4f584c913c1025604a8254881b034c12a8407867e0cb489343f187e2276428189dc87e313fc27e89d487db195c88843cd879a140428389d887d31a5c6684143828624f4280887487cf141428188dc87bf090c12b43d7a16a30f21e6c89b09fe22821c6c38d13aa141c44e438d8a0a140c44d4381871a14141c0426784ce48ec4a243c99102141c4a043bd8a0e420a1ddc19718750ed61a4833500350ece28c8a75021e123c23d8c5c87631f1462090350576151c18643958c4e38da1c8cb411f522b2c1cc8ad086bb2b04561839518150d6628384fb13ad0c5e1598982859343dc203912484cf141427e887c849f0acc15888f483cf14240f34215855a0aac435420581560dcc89341ad86ba41e427b89a2824700bc09140018356000410a81ad1d92037a0d6c001042a2f540d5856b0ba218741c1917b0ade08140d6824e842b085413383b30bae0b22133c1ab06de06741c84215842a18740d54215835617447d38197033a085418b8359076108560d585d11f4e15ac10a85e104cd0ece2eb894887631ff41d7c4bf0ffd0e3649c850710ed0e0628188748003000406f81ab07020cf41c643918356065c11f856d01250e0600085d701fd0dbe0d585d12041037e2f08faa800306ac2e8838100020cf41c1400183560dbc1c080df0ad619e42e883711f2606b400083591ea90006000859687030e0484e438d8ba20e0a098c13112590e060d5867f0ad6085477189e2849f15ac1a4824e86df06ac33f861d06de15ac33c85d10b2645ec1d883411f2606b418b835901c90dbe2b585d108c2188c8eb8403235637b21b1c4fb0a0e29ba1acc56d22350c5e2e88f551d6e164a13dc27b09fa13fc49c427b84f625120a6c14d21990bfe1ac853c82bb057442f42d9855e0ac444842c9897e2182103c617230907de10381f7055a0acc4b842a38032004c0cf429d8a0e29a2147c475097109ee27e8503127909de26187fe84e70ac4455425b88ee1962127cc3b1385093619f8494800300041e14249898a1ffa111c8ab0a4a22b2102c679211a42b423c83071de107de1588206836710d40f141ab8bb620120aec4bf10a9052601381aa826f43c44ab403f803e00fa051c47f21d501b615a820c807f00fc036861f189a27fc586909c80db01b48ee8137057e028c139825b2165028e03691dd026e0afc01f80a310e6141c49641378faa1edc03689330d2e04dc0a4825b13fe052634b87d50f6e01b4499803f014604de47b832910e5028e8ee811a80db24cc3ea87bd0d8a014c01f813700da21140e580590c424624314862f0c6238bc8278e3307b608a414f829d054501b602981cb1266184405187d50f7a1b1401f815d231201b40a486290d3a413c6d6904704520ad428e812b053e0a8c83b802f049a093c03d814b0205057602989330faa04dc49a4149839618448c4806d0c52413c6d68229056a04ac15182fb005e0c5a09bc7bd0d8a1edc3cc862b154a052482740a38146014a08dc6610a2a0594357811b03ee08a436f84490ac9046e15a811a814706fc0e5862922923aba01fc13700a6028c51481b30c2222d432d87d50f6e0574102897d057e47bc90c850709f6288c5138a21144a00fc11182b51d5e073c850852c84471f543da8c411b5a2cac147415d82ba0ad475840a3803e014c051813704921f543df875705761b2428e8dad0c521ee43db865b0c2218ac13d869709e6437411582c904ee41b41c382231112141c1ee8986844700fc111427784ee222427d898a84ef09dc27d918914ad0b2634b923504ee47bc497427b952a0a244448277a3122342124c8cf0562007c15d87d51b5a1efc314862b0eae297c86e91890456263a0aec7d50f6a31046d68b2b0c524624515413780a609040ae80fb026d0576029824102ba095c0c689330146199c551831b049247e20e6caa30636428a0aec01f00a624cc05188370faa1ed4620905b0c521efc3ab8fb902ba295c8c4898b055e0bfa0aec2bb0f6a31047dc861120b618a43db874f0f3245b40ae81b109ee24ba0aec241055e06fc4c4898d132214542b982e5064a) (ReplayFast.packedGroup 6 0x15cc05140b38bce050401483a5050a1abc17d8251031a0a2c00a82a30eee33cc0da82d50aca1574059869f0a1214c48d98c8b1e3e182216ac1b5003e2f541a591db05aa0de425b8fa50a5646cc08185b70376170402742d5836a119403e91db003e2f541a58677060a0b5408182a50376013c044d01101120e7c54b45f18ad6028a1cbd0e505460de41cb454d8a9a179e14585f4874b0a2c1d290aa8b770504128828b005217d42a6c19d032e15b42f980a38f82028c00d43a580520504128838b074a18742a6856f0bce066c14585bb08bf24dc06f845e8bcf0d547bd8ec48b7715342df45979ee609c22a6c029028209441c584ad851617ca22fc8f70bee186c49643a5828200a4128845f0c9a0e942568eca88bf0a2c014814104a20e2c2f8828508ea0e940cc846108be133602984911ae61e8222fc1991d6a033c0bc8e00874b439476543978be211841cb438b8ae642020a0c141173a0e2c810838b02820a2c14280290be619dc12b824507da16b41b9845f1bd60e9222fc1410052095c122838b0d5e0bec67983a5a3620c148d98ec4871705045ce838a872f02642f1438b8516007c2fa8141050a00a45ea82571da20d2c1228053072e059c6f5838a872f2f541a586af05f633cc8d881b5068e14c48f0438b835e0d1e1a3839f072e2b521a3cacf074a30920d7cc7b035e1192199c54d06660d1c88e41a38346165a147c7bd0fa9053632884a906e6404c1474141851642ac142802904ae194412286571db2123c34e814d05f637ac8d8814121990536328865719e605348d843358cee0e2c7fa8190849320242668802805300a4094c28b025100a62f3845f0052092414cc13f069638142718299091d09261d98268827f146428d834a805304fc2dd833505160a1401482490bf6065c2f145fb8bf6092419a8285051640842f145fb805200640088335051617d40cb911c8bef24b447b893710e6141c1dac2b3057d092609f8335005200641458249032e06040bd85f50bee381428b848f0c9e423487d83b50f4117de19a828b08bf04fc24a851108bd0ed62028c4d08bd09261ef8029827e0cd40148249076a00cc61d828b0bed17e641c844d10810ed609f833505160a147ad83b50bc517de807845e84930cd414582488bb3141c1944029866a0a2c09f8f7d001e004c24884950052117a2dbc60d044a3fba19ac5bd0669013e01f899314c2290c469865d009d0df6227844b10950cd612c813f06fa16dc01985d9066a321487285e7973a117a2ecc13f06fa32142fb45b7827e16dc2ec845e8b6f32141bec37d0b1e17e21bec13f06fa17d430e85e6836f472c0db918c86fb17ec09f86ad17b603442f7861d00d63bd454c85110b6e1a341be8c8d04ca202c41c8b230fc917ee0cd85f98bea03442f745f78c42179e779845e8bc700fc49b45d98a22176219ac335226116fe23087a084930924404445f8b7e117a2eccc4b092517561c780528b7f42742df40d18d5a034210ecffb043904fe134813f0435002600486068b9701fc138413f827e0a2c134413fa28a04fa116c4bb1005087e10f81d0827f04fc3488268843b37c4303413f84d208b42e5828b0d5a0bdc09f8cd50d1a193c328864d0ce216cc16a8c791c0208742c686068b970bb40568aaf05e6172c2fa85cd81a217ba2e5c19b1c7a4632116c26905161ab466a868d0c9e1944326822d033631e22e4cd591e320bea0b5c55902d507a60f482a4811f023c17a453f8a1214fa2e2ccd906a111a66558ce305ed118e6558ce31a7d0a4e2d982d500fa0a4a047c5b3011e339423443919cd6006a174c2e904590df6231837d060102661c880988b8700cc12c45c19f663eba1ebc6af05da477c21b855e8743194c32783d6873702c473b439982e6452c06c438f87420e3c1d38399157d0e3e562839b18110d761ae838e8b7f21a426088628b7b05cc12c45bb82e6452c2dcc2570cae12422dbc08500fe329c7a6438f958a30441c78c0c88c7118c82882fc8b67021469d43a198222b0c1d08c06845b0bf411682f886c70d8c46f45b189fe13e428388e88b5f16bc28384f9115916be50684fb114d168e2d18a3109f622da2d5c8b909f628d22d4c4fb09f2236a2d2c87d09f625421acc359113613e444f44f192d213f44b644ef914213ec4f344d789e2135a26ec4ef09b915d628285748b47141c27c88bc8b3f142c915446b88d629e427b8a848b2f29d406c8349223915fe28189968aef13fc505457589ee22f22b0c4fb147515560c9911c834b06940cd81a91da629d41a491268a9b188c5d691fa83ff19fc0ff454b855e223a2a3c7eb09861fa22a2c49d04a9133e06980a084a7066c76e84cf04a60c1c29745439e02035c09781c281a7034c19a84ce8a7b0cd4893453799c6472c7574533955244bc01240a184b20284069452f8ca20fb21b4c65107da0da4893452985620abc44544f185620aa444a44ef85620abc44141a99eb606a405786550071120e32b8482807f19fc01f44e78cfe014a272c571047502e630880b889c7146408740978bd6025a1e8c50d07a10eb623c83ac89c338cc8ec437b8ca60dea267d15d04b1008626782ad0041133e45482ab111509ce45d8273099d135626a84df85620aa43f044dd912e0acc4b244d983e622fa26bc9a9055a225a26ac7e3055a2092268c8bf055a)) (q (ReplayFast.packedGroup 6 0x15920c7c18f182a0e4c56341a5869214f20c7c39f070a2b2204fc09f0f69060e0c182bd057627c20c1c9ad057226ea0b5c3a7182d056e0429062829b15e40a0c183005104c60c782bd10ca27d2092c5750b55047e4de82b9057626ba079c61f1c8e087c30240b38a521312056c6110fa502a661d840681432fbc0ec8b24812b1aac346408f8c260fca044c50114d9013e12091270306013a029c65d1665013e32a8029224d00260e8800880930f840f3402987b6391a00cc0f30031008e34e82f3023d007630a86130c22266200cc2c72035003600680190d5e16f40b9804b050a3b4403e807b014e02a479f401980320a1400681731da2012c03d80a9014e01f479f800d05161a741cc90aa803316f4006c019001a1e4a00cc01d001a0a9c00680290046094c0068029011200348a28053001a008c03280490bea0064027406584b206648984019801a00740ad80530046006400b801300ca3d5c29991711fd101962fa846121561464198835c809f003404782930b8644c4183835c8093008c00e800d009e0bcc024404fa15609640f78e6c809342ac28c878704b1008e01186ad005200346f940238046007400680d32155008e011800d005202248554023803a0034050401da3560074357800d005240c40598023189e066c2fa801f17aa0192011c0b3003a1abc00680292062012417b82fd02ce057c6ce914504aa025432b86510caa3b5425a91e3009e11a42d980231e3a02b4092819d0eee119409840ad8d5e16cc23482a306f2059c81885b300464192024c00d228a007435782e9001a095412286550ca2195c0599145155e00740148d3719561abc81882f9015a057c8d282371b3a3b5410c84b5009e3c740248125033a0e6c098c4a90be60e3c0984049a0ca0122059c00d04b101961a58064803b00340148089215600740068544803b46ac0068029003a02263568df2803b42ac230800d003a17cc12c914504aa09140598053028200348a2801d04b217cc12a82450166022402940499b360a8c1bc401d801a0074902825904aa091402480ab016609548a2846100a60506027838e8093095412c802908ea17d40d2819d0b1e124c74a84a90d3a012471e80ad05f10226230835c803b00748554049a24e0914024814c803b003400e8ca705ea45142d9401d88c2003412c91450112066c029837d003904661b980aa8113003412a824504b202242f98397016731742b7869f14e902260068255048a451412c802908c202240558373009e31742ea408984aa091412c802908ea17d42c7819d18ba124c74a869d1a7e118c0a68deb05f9013e2e1909e801b013c0068089189a1abc0b2851b0aca102c89240b1886e1192044c00d051600a466490aa80d31874885404f801a0a2c0148cc9009e43e4855404f801a11840b285150d5e157c21b8465014a4492006c0b30516013c00680690162022465e8140811302cc027800d00d20bbc176828b05ce0224006804f005204640198b0d0b89046605982571da20464121914c8233013c0068257016602c432a8e4681630ff41fd4069880a0b42006c0690706013c05982ef0516003462780898c4e38dc855400d809e01a405982e305160a14014800d1a6e32ac00a80890526104c0298eaf20363a047e7816b096d0226006801501660a1405881e50166013c0d780b1005200341518015050a34dc128806905c60bb41458119086a398c65181d51d5e09f4044805284fb0a2c00f40899d9609f41828107011109f613e8002823302c40da84b700a6456421b84e0801b013c03480b305de0bb414582850052095c76883df00a617241498119001907966c080dc8233102c2048e5e801b091432b8ed11d9600d419a8119001a02220d7c3f707ea397a0b5c3550cee4bba057ced303361954900404f80d202cc1458029009e02bc0b581e504a206740cb819b0be206bc1838d9b06f107960278069204106be3d0845e82d702bc0278069016605ac34f912903360e6a057c04f00d20e0a027c06901660b8c1458285005206bc128804f06964394019847517aa0794230829f0999013e05981af031a01a4171828b050a02bc14980531d5e06ec0f2804e835f01a4059828b050a00a412b8ed10ca20fb402981af06962f5412441af80a640ec149416b87ae1182057c06901660b8c1458285005202c455981b500a63abc80d82131d02376c25b4069851600a403482510a9901a614585e7066602cc177828505da095c12185c90caa19442f381a3051600a41f685f30b5a0dcc1ba84a900d2162c72f860507c614248554069815e01a401a4141824a42aa059c0b3173a02cc1458029161a42aa059c141035e066c0cb819d0b760e9401480b302be059c5ea8251051617c40b5845f0f42381c149c34707520e741d18acc82d705ac2328591086a117c0dacfb31f6a17020d7c029074a2f541a585bb05160a140d7801f068e178a0d7c029074a2f541a585bb0166059c1458285003e06bc2328e81086a450c2e0805281670e9435782fb028202cc0148251033a065c2f8829317aa15b430e83831dbe32d467981b504e10a4e014814104a202cc0ce81970be212b2059c5e7028200a41d28bd506960a1435782fb04a20a2c059819303321884756801f0bc60d1c051862123b6154c16a8e811d8e0a4a16ac1b516ba12dc1aa82708147) (ReplayFast.packedGroup 6 0x6a2014c5790051023604b808c800b0b340024121847a0c4a08dc65d0c9503a6335828081c31844096406b810a07c2020c04102f20f8a005c0e90bb603a40358ed1001a0454005862901c23b8c1b982cf085501ae005862901c201ac3ea87bd0d8a3b8c09b8ed10c52411c28e8dad0c421f543db87b503ea1804308811b070e1fd416783cd057e114414888a10c8e227a08dc7d502421eda005c0e100d6002c09d8ee301e2003408d8d59045204540af411b827618840dc8d4300b603646f8801b0c0a0c2418783890781036600b911c801701ac310800b1616181a005c0f100d60384005813b1dc635641148ed10c421f543db8743001a06ec308815f1eb603640a787d50f6e059c228811b03bf08dc2a3411b8faa1ef4362904f0c56046c21e88ee82cf059c0c4c2370665059e3ea87bd0d8a413c315811b087a287a0afc67f02be15cc83280e482bf1f543de86c5209e18ac07f400b80d63b4409d80e10c421f543db800d1dc603c433f81b903ea472c0908f5b01b2002a0a7c697042a0f3206cc50b052e0cfc06c412191aa0dcc228835481c301ac3ea87bd0d8a03843148dad056a048409bc229209d048688686211d5a1abc00681b903ea0bec74686010bfe057c0b38557063e0c9c1e0411b8faa1edc33082c30c56284422888de81c301ac310813b0cfe03c408d8ead221a3b447718d59046208bc1ad800d01e219fc12b82590cae194432a824507de0bb4171860518da173c2f68c93095e154462280e1029d046e09d910d0c420d6c0068ee3037207d48e5800b84ae3a343288655048a1814636800b231e173c2f683c281d301ac078811b001a03a408a910d026d03a6006800100d603c433f80e90416257c11b826e81d303c449f80f100d63b4409b86210002196c1ad88330c26244c43f80e912a5046e078893f001a046c08a8120823703c409b811b01e224fa08dc6130236048607886131da220cc8d3887e81170bcc071406b9dc60dbc03581df001a022c08a81210312196c3ea87b7063a186419492190a8d0ca649e85d910f90c7600681210661062633080f10cb61a043db88170312213413a887e831341f4538843b0639022e0ef806b04f603c4006808b03120aac768837283bf03b400680f1003a01ac0ef818902361f543db838106521f720d0c1a120c9077e1c9811b01e20a741dd82be8313441c129825680d703c433f895f00d603c40c4800d022a050c00e87d501161ef436287f1056621fc43e887511021f340ef843c831303b4035c0f10cfe257c15280f1003a1f543de86c500d60e741cf8189064a3d844034189831225021cfc18912910e764ae8189a0b20624847406b8cfe3b44035429b90ea0a6c47c439381e2007219ec62923010c7630d82be862f311487c42fd857a45b210cc8fd127609d443c4215a3fa16ba082c3dd030e14340208271088a020c08241ef85fa0d620aec3dd030e09c49528439082103c60eb80f1001a0d04197911c81e319fc4f1406b82ba01ac078821503de022c00e85db034b196c34c87450d8e1984490891310fe0af40d2920e83df003434984f307021094730831b02423d841e440f181e20e045ea814281e3241c33081f70cb6022c00e8b450d3218a4363874501e206944848a9511e1069624b81a4836f1b0c47841a5847a097c13085a1062503c62e88921062e177c2b98d5109cd022e33087d501c61edc92d902b101901ae0ae806b01e20e0410a808a81e33b34006406b80d607dc1c0808ba042174418e82be80d740840db85d10c3a075c2b6806b059a05740d2838b067a0a348a581ef01e236b458d8abd17ae2ff41c9808a81e307dc4b184290306186c078415d90120e740ae8257073a278c00686570486101c10c439d84ae091412181d7034a3d54134415d8702007410a815d057d086600e8215028608621cdd21b08390e660428f72872f240427e88fa8383070480b8564871f09dc4044385889a1fea1bec2b10845080e2b98202854b0df4401424784820a949208246813331b46318099078600fa0f6c4ff09fa2652017c02f03d90df626487fc86f30aa422343739236132448f40bb8176038a1aec667047a38221aac87d099221da199c33310610d264ef845111390d1e22981d6866b00e48984333898620b20d2c1a503ad0cc640a84c3102109de13b8802843b005410e431d8c2a184c47c41219eb612aa027c2570c3e146c32b86510caa0914027809b00ba0f7409043078f361afa17bc51105ee0322182c78503690be607f9061026d05a61be85f881630be487a80b102d10bf62d78c370b450be613f8083084d05066f8814100350a5e6f8829700350bde87a816885e7191402942a7888a09c2092c1f7024a0a9c179850509f6266a17ac01d11aa1e52077c61101dd049e89d831d186d03be30a89788177198c333841680e7049c05d80ef0e0e01ca179c88b09ee2232177c4fd14390ba62818a1485ab1854308898285a315cc6a842c7855e08ac1e98d6721ba18ac4da42a78c2a08ac3ca8d6714250a7e28e827d8c52030a129c65106e20fb2087c69f021d08de33b837107da0e2a10fcaa304dd086613785db08b9080608f8131097e26da0aec5db02b907be1aa85390c090796220855c83b310a427d8d0305760af421640f181e2060a0eac48f199a193c87641af8a2e36e20b4c20102d2)))) (q (q (q (ReplayFast.packedGroup 6 0x1edc3a787b9019e03ac159812d028615cc409809f004211cc71688108287005c3ea808f019e2e7400680eb056604b43da8c4111fe3e7c3158818825b2e7440a40eb802e187c3ea87b518821edc3a787b910fa03ac2b9887b013e00842398e2d10f103ae34a87b518821edc3a787990f72005c43d80eb0227159c32a81039ab6160a075cf9f0c523fa430f867f013e00842368e2d090627ca067c00d002e2e74047867f019e03ac1598b9d101d03ae5ce800d019e2e741aa40219f3e18a404f860508e20f2c01082410f1100a60e580290c3e016475a909b0c52017c8379090813f3e7c19e8f5880b3072c759817900b238ca047c08f001a0c54075809e813313bc280809881d7005c13380cf87ba187c23b8e2d066e0e1c8dd814705fd02d60e58eb102e2055a04fc5a50a02421a04cc4f5113d023e5ce80168117061c75f862913d902263ea87b70e860b3c8fe862903763c6a00bc5db016a023c310857d002e027c0c680990cc2033c3ea87b70f6a1d0c620808918a61924106806d037612c414a839b0115022634a8088811f02d4310809f031a022434a87cd0d2e15f40068099002e197433087d518a61edc3da879918821614036831b0206023c74a8237022646a4199408f8cba15f400b809901121f543db80b5013e063434a866118a61ed4620806d0d2e0d548d483f8811315f404f80b5031a026400b808f011604b446a866101d61f543108c530f6a2a8c620831b00da3a540448112811f15f404740b58bb615f404c8017016903ae04f818d057e1f340f840b590ea050c47c8457076902ce0e591890c620b4a04cc5db002e026405980b5013e063433087d51fae1ed4620806d09a902d6310867f013e063430b808b09e637b2059c0b3002e026404f818d0c2e1f3432d87d50f6e050c04581f7083e09041c580b50986086205ac4d903e6152a059c0170132185c04f818d11aa022c05986610c2e3f5c34087b70f6a1e646208585064a01b477c40b38166026604c8017016a027c0c686170faa1edc3cc858506361ed462086611fae1f34006806d01d6469c0c4883481d71f543da8c4103be3a5402040b58c2e027c0c687d50f6e1e642c283250f6a31043308fd7013201b443b91a7105501b631082411d66072c0364099813e063430b80170f9a003433087d51fae1edc2b387990b0a0c9405a8099046e03ac2d882bf0a8e0acc19840eb813e063430b87d50f6e1e642c2831b002e0c9474a80b481330c6c04f82a30eee19fc1de85ed057e10841208183048e3fec0158ecb013203ac29a8b3107d630c20c1c50b04b6398433e40b58faa1edc32d843f05e9010647788a311d60bf445940178bb60694020809f031a02d431086610faa033c0c187b70f6a36b43a18c410c52184400b87cd18a60d8c1069189037607ba0c1c09f016a064c0cc81a50082188433f80cf1b5a18a414b824521bd005e04f818d0cc20afc62984b10ace005a067c199056a033c0c141a58082027c0c686110f9a02d43308c530faa159c3db86af0cb61884350835b09e6005c0818113235220a2089c7d50f6a31042b3867f1136236445382bd059e332c10686290a4a472c83288d68207237c8d48a10816b027c05a818d003a040a05ac0410cb61f543dc80b50d2e0a6a05ac09f031a00741c0808a8083176c0208113013e06640c98617031a02d4054803f064216143c8828e816b027c0cc8617031a19843ea8fd70f6e159c3cc8585064a0e040458ef90482072c06792410169044e04f80410166185c0c681038faa1edc3cc8585063601c2059c617013e06343ea87b70f32161419280b3022501062ed809f031a185c0d286670d021edc3cc8585063601c404f818d0c2e069433386810f6e1e642c2820b01160c947eb85670f9a003421f862106b6085400bc24103963b1c0209241002e040a10ac09f0332064c10a81f50fce0ab425c421591ca0ab450c420b863601c41c041f586d2028a0d2c617013e06340d2808b042a082c0cc86210c2e063433087d51fae1edc3da87991882161419281f5039601b40674215831a1984551831b064a01c44b482b31139069604f818d071a0d6474a86610505027e078809f127e0a0410a81a504ed0a0600580f1013e3b44164421581e2027c212829d013e03c421280f1013e06943098215050212fc0768946853b000430982be8503196c3ca87d70ea20afc4f290dd0c6e416a137c629236d069604f800b01e209bc0d2823f053a3d7c171828105850a7604f80f1053a0694000800b1da20b2415f42c380020b6415f41a5813e03c416181a505c72f5483e42c381e2027c14e81a5801603c404f8ed10592069415f428180723d6c6f8426f81e2023a118c7db20b5085600580f11256027e7e9809e82270e0410a409f813e002c33f81131932137a089c00b013e21c41568ed11229027e2ed809f0462242c333800b124a1a043df87570f6e1d0c43a867f057e41cc0898c991a9e2462118c09f1216199c00589250d0203c4307801d0f7e1d5c3db87431da241c448c409f8bb6027a117d1cb2419027e005867f042a0e0428384f910da21ec64c866710de027c34042158c2e0afa0fac697069226ba0f8ca730a02237a0d4d04d0932169a0b3c44906ad033e0cd80ce82bf00442aa414f847e0daa09bc23f0a5d01ae30e806a825b13d42d440978336) (ReplayFast.packedGroup 6 0x2e88a83db00c9001e2ed8003000e002c00b801d0d5e14547059124803b001c00580170332064c00190bd0cfe001c00580170332064c0c6800d0c221f3407281f501fd006628784eb0295005e003800b000615f400e8029054614540b281230032003400b82c5062d00a628a816502461abc8928067005e022a00ec57d0006001c005801d031a1f340148519199a428c330831b043d00a62be80030cfe002c00a800d01ca203c07f87d506e219dc3db84af08fa299416d8373003214dc06e837b096d001e00680030cfe001c0208de501ca003403a851b1b7200a4032407587b60cac2bc83188083146c125402985e23c02003c003001a001c357816506bd001e2be80030a3600343ea87b70e861d3c30f8db90052103471683371dd2045408682f10e7e001c86c811d08da194c10e8ffb01ce18a430583cb0082411c3fa9137121d01068238dad0082268415e8976805319fc3ea87bd0d8a1e742be800d0c22203c01485ed01fe0be42b4908f0b4e0c6c0b340298cfe000c07287d50f6e00342b9825306e219dc3e0865908fa00a41b9801901ba01d425b408b99ce4252044c3dd21fd01d630f853b1a96485a01cc51b07ba061c81680fb01fa05d2010c61f07ba061c01082d704e100a615582db011211fa010c51b07ba03d427640178052457a001c5db0cfe00841078021017615cc33f80170c3e1f543db87b50e9e310404580030d6200e4350839509e60c540888ef909a2033c15689f708e2027a01cc0030116008405d8573002e15f40fb80990112286c07782be8007022c3ea87b51882008405d85730cfe15f407580c709ae000c15882a920b640d41118629045e4192001c021018e135c34b869501d6022c05d85730cfe005c2be80031b5a1b24314920d2396419488c8273055a149445e40038a821f543da8c410cfe15f415e89f7013a047c001862917aa023a001c5731fd2000c906813b0906472c01c80a900e902763ea87b70e9e0f942658471013a18a435190e30005031e07587d50f6a310401080bb0ae6005c33f857d018e022448a905b057640d40b186290a3a0544001920d239601d422c855c818f03ac04587d50f7e1d5c3db80210cfe0b3405d8573002e15f4063810505ba36b41148629000648348e5807508b20a3420a40eb81161f543df87570f6e198401080bb0ae6005c32e857d03ee03ac04480ef057e04940ec849b0d922f54361911881d700840fb808b0faa1edc33080c7020a06da045c021017615cc33f8017030e022c314847708fa08046d640bb8cfe005c010861f0176040c3588c7d01d6090475881cb00b2056c7008609042e100409540eb8176008400b867f02061ac463e84f30772198434087b51882044c07581110c2206c2075c103002e02ec010867f0d620ee463e84f30226198434087b5188204c407541138042135c18a4103804219fc10780210cc21a043da8c410226040c09882b105523ee44594131920e487c59582ad13f9040e0898017004202ec081867f059a15f42f6813901d700843308017120e03ac6d686110c5615840714113802e008405d81030cfe0b3433086810f6e15f42f680c70606041601084d708520ae408940c78cba27044d488970c22031a081c67f0c3e3b5c08286531d7e14743648ed9040102ee010824f002e008433f81030d6236e427981af0c2202ea04cc0990629040e33f8021041e040c33f80210afa17b41668139004207dc08181310cc21a043df87570f6a31043de86c5062a07641638b2b12dd04e61468454820704c433f80210cc215f42f6801705aa242410782350d021ed462081f7059a038c0ec810301d62fc427d89288263005c289867f0042187c76b815d0ca615e42bd8ebf0a3a1b2415a813108b23ba43d3833b0a5a0802098c0170042187c33f851302ba194c75f851d0d923b5c1d5857906fe159c33086810f6a31043db87990afa17b401f8131206a137418a86930b020c6c20c8f630b8104c615a8021002e3b5c30f867f0a26057432991bb1e0e19f48d0857d0bda24241468b8c8223135c15882a902220aec8b688ae825b049c0c387450c5208c2075c6670d021ed462088a501d6487a089c9b30c22198424f410392e2459c075c5730111033e21488bd22da225a05ad05b053e40d2047d093026236b202cc1cb05a501064b68f5912d500a60e790a68043176c3ea87b70f32023c34a811300b2023c01482ad002e1a540068021016a187c3ea87b518821edc3a7867f0afa033c02080eb1f3e027c3148473241a472c832882c81d70104156882e819f01640478029055a005c34a800d004202d43ea87b51882010448e8f9f0c5620d202cc08f0d2a1f543db87990226023c01482ad002e0164010409d8faa1ef43628dad208e18f484882c10272149c04e8c7080b32e7448f804184820162014c08f0d2a1f543db87990226033c00b808f0d2a2e740068021016a187c3ea87b518821edc3a7857d008200a4330867f1f3e148404f86290d5211cc74b9189241a0f2c8e584db20ca0a4445540298faa1ed439c8c410cc219fc44f8029115a0b3c15e823d07aa18a412f81a111cd010643d8f9f0c523ad43158040819f005c5ce887c816b1f543db8799016a0f44067912701d6159c08140eb807a022c0e48026819f017c19d84188043003400b8b9d011e187c3ea87b51882)) (q (ReplayFast.packedGroup 6 0xd3a00ac00d051a0024338801304a22a7402480150a6e15cc0954015801a0a3400486710026094454e804902e6013c00a804a809f003414680090ce2004c1288a9d19760126006828d0d0e00240098251000a012411991170a2a14dc338800d009e056c87e814503c6021c112857320cd013e06a8eaf203607ac07b82a3090e3ae2024c671009208ca025c2791082209c40e883d1076210c41b84fd0552184407440498a2a003416681730ff204740d98122808b11940c58c1902d62b1a009c00d0012033c002800d051a1a1c009813f1b720a62009c233001a0014768825700120a343439117008a16b412186550026316c02740138a2a323c310860d03a201f4042837708ca004c8e68a6702a2039c3f987f706f21fd2022c00d000a095c0318ed10ff2098c091403584a219c40ca812b0742338404281e2800b003414680090ce200d412880050d121a7402281d5021a123c0bd8033074211ec1c84045801a0a340048671000a011200ac293036606d2002c03504a2003414680090d0e00540248ed900fe3b6400685e502e619c4025803306160d3c05483951c6e468c23d8ffb081e1014123810702da14d442d82cd120e00140508be080973b6433891f3092211840b4830103c6020c220815b10b612944838c1e809308cc00ac00d051a1a1c00485e5006a005476c900f00e211e428880330d420d3c20282f6802b003414686870012179401a825102e619c403a809b05463e4400a815b21fa078c0888048802b0a8c7c8801502e6406c088800d0ff2012c04091db0eba029c213409b801a02ca040c3010aba158c64d4075801a0a3434380090bca00d412881730ce202041518f91022201d2040c00d051a1a1c00485e5006a09440b98671033204c47128075801a1fe403a804b84da012c676811c80eb0b34483818f03c606cc0f2404b84da155c0f18300806b003414680090ce200d4344869d0d56095c32b848f046500d6006803504ae0a343438ed104c608cc0068ed11db2043c71b853508c2241c42d8169183d00d6006828d0096095c07682450cae00341468687001217942e88ed10ce200d42da92091e4a01f4040808503b6040448380750a2604c417386a10892102c0894075869601263fc8465060100d6006828d04ae03b476882450486195432b86870012179433880750ff2026c34f861f038202c41a580350092006a04dc6a10136144c647834b024901d607682450caa17947688671001a04c41a587f9025e476c0068621088606e40528074825f195c1808c8f0b5a079c058869f0405044e582811282571964188908c823b0c04150855a819f0a343388044814f158c75c407f801a099442087e5103a054c41b404b8096061403d807f014e157429f91cc817709440198193027e0a6405d8c5b0d063892031cd4300960474768825700f6029c2879112801300242f7800d051a018c8a590fb0ff204ac0198251019e0d2c2e28e250c4e1a0c35084030f41033e00485ef001a0a3406d80ce825700243fc806321f6452c095812e82631aac627412f8ffa12f43ff412b8bde003414680db04ae12742df40978fba14143fe40638012003414685ef00c605cc12880970ff104462898db8821b124424a864f0d3a1a22022c0450d11018e2dc800d051a018c1194097860a04aa031c5ef0d561a243288256808b1aac11940098012003414683b300c500a658582570b2a194484b4009808a43ec006828d0ada1874004819b24021a1c7cd81a31da600a40dc81f9025e453c11c811100f63a12014c17f07fe172a004c04521f6003414680090b1e025c119861d0ada1aac217922523ce165c0148ec500d609b4086855c812f452c1a180db08c21e843fc4009801a011414690210d0a1a1c2b882331da218742b682570cae090c04d8009085e48941cc4045808a08ec006828d00c7187488b8232808b075c0ce819704a205cc006828d00c604ac3c281b50d0a1a1c2c3858d0cb201143508125094a01ec1a6406383ae06740cb8f7d04a2025c006828d0ada18741c186850d0e196402286a102620b34165800900fa02040ed8063187e2c143f24131894a020c0988513046504c6899827082570a4c1808685034d04961668123920e063a08fc7f106ce1fda08ecd431dda012a089c7df06ce1f8a088c7f90ffe201c09e87dc821b10e43194105800236b2081c7f104561fda07fc50d03f9025633a809481fb18ac37340f58cba081a079c95b09fa252a077c0ef128a13dc4a840ef89ea250a075c1c301ae0c6c1098e5915510396334866b129d033e40187ff09821fe202ec7fb064a1ff2017c33b00ba1062008c14d0c3e0f74008805d01e610647a38653005e31ec75f40c78c56365a04ec65d0c22027205dd0bd068a1252054ce15069e124204fc62b1e750276337862b0a46365a04cc1ed0afe2672047c7dd09f62002045c419076e00f2044c32b001501d631082d70405019e2818a36807f1e7c3eb81a8807337c40c3402fa1b20d4200ec0070c3e000c33f801d005e00e42ac8f00807300941ed828d00c900be017800703fe000a017c007046a007433f857d051a00bc22c803f0bea44242ed84cb124e2fb2017c67f000e0a3430f800304b200bc28d805d083500be33f8007051a09642be8e7880530a9c302401d800e187c001867f0211005e04486530071) (ReplayFast.packedGroup 6 0x48a201ac28b0fed00ce8d58056806308fc1b4402f847e094a002c23b09ca034c2c78287000a333434e8de8805b00043ea402b8d021edc3de872f0d8a078404883d2804f0d0c28b848c803f174400080df009e007a012c5f502c23b440cb824104aa00d42c380930be63c3c61d8268804702e43cc87a90f2e3104308862b165609ac8268fb90e6618fa007c5eb001d008619285690ba602e43cc803e800f0154003401b9e92325200cccaf1011005e30a85d7057d003e33980170032003c24091ad017e196412b8589077d006600b91b90ce637a434d801900363e94018802d0b25006e3478de90d36006400d802b008601ec14380dc8037166c2ca83411d6d006600b91b90ce637a434d8019078a0d0419c83c7086e119c0188f551d6e128c64885948033005c1e2832f1bd21a6c82b8c5d0b29005e6f4869d0ce6005c00c80511dde4314740401986e237a434d836d070615b412e8596802f1a3c33984a120423e841c140158cda1a9c314807680230d947c38135056a1474052400b84f6099c005801701dd002e077800b04f600641ee861f0d2e0af403e86290186182428e81bb199635948fe400b810e099c005827b0c3e4304084400b84f6002c00890550019004600a800b804203bc133800b03a6005c04d801100c63b8a00ac26701de002c0e98017003619fc1ee8015068d008600d80070916008c13380ef0016074c00b80208047099c077801700fa019a010c6290136004401c401b81e609ec0e38266802300bc0084019923e13f448d400b84ce006413d8027072e01c400d8021006e11ac1428e5b031a1984551831b00150086133801b003209ec1cb80610c4e0f7404d8419004a01d421c8f9500fe00f41388021039200cc0a4401b84f60e5c133801909e601cc1ee802500ea10e403084190136189c7ca807f007a0724010803300360cac00640218c4e0f740de802500c2035c82480231bb6008203fc6550c9a15ec2ff8f15038501d6030841901360f7431381870276182432986550c9a07148dd80751e2a06e2039c01904ce09ec1cb8071004e00dc003846a80cf0bbc50b4063828205f40bb4027804e0e5a02dc28b01a1009e13d801901fe03ba00cc267010a01fc013809914d6299403180191f0e0ad4364851d02690066042807f013202040338027057218845328a6b04ce1a5c3ea86c91b5a1efc28e86290eae04ec16e80190452016c0cc81fa80c7026453284d300ce0214535807f004e099c085869707e2199c34087b70f6a1d0c39c806301020adc1ae8c37227645f4039816280c703ec0e580628133021403f86270212099a013c267013229ac31381088037009c88f801a8133099c04c806700e2176c1f340998002099c04c8a6500e20074235409984f600041338071003a099c00b848b07d202d450e87d70e86049a03fc0850142099c0d68099002e01fc8aa82b9014e147405484f104fa0412054cebf0ca604b2053c0850142198413381ad0132005c03f915505721aa43eb8743014a049c27840a580021b22050c99f09fa269a042c085072d026e07c848523750216077809b04ce09ec0428365014a13f4050891e814b099c13d808506ca026c48d80a180c2454c313854300fa06640c98629052d026e133827b010a021e48684fd1221021603091530cea089c11f828703263c5403283d92229020e2c18581031a03aa033ca2f00ce28ca040c08105d2283a040c4fd0aed01fe4b984fd12ed01f63368697057a1a9c1a987d680eb146c0128ddb09d101c6312819b1616166419c800d0a8501ae351854e80c702dc398405f8266090407b915703d2036202cc0591d6608940df4055850a4512026c6110cba08ac157804d18ae3b843a8854905c1013e81083830066065c10280a2808f145473d852b008e156a025c19b01e101161438004806b00341464031896a12dc23e8ca880270a2c3388ed10fe61fdc3fa82570caa090c0278013045235646b3826f0b8d004e01a82570caa012c02780131006201414587f71da21fd415487f300621ffc291820905be1f5c91c80f501ae1fea018c03504ae195402780ab0cae0a2c7688907059a19c41b8811906ea1fe40c882570caa012c33886890d361a740fd8055199a350c018805f0089013e01a82570caa012c402865d0cae0a2c3fb8ed10fea0aa43f9823d0cda241c338859d0bd2001409b84970c2216d42d684a9009e08a403191b10a3a40d466087d70fb21d0c39e8121196d018e3fa87f3047a032c130873b03721e54018805b09e6125404b404f855208f43368f991ace14743a98f3d0965012e2f29200806b0a2c3fb8ed10fea1fcc48382cd0fe2095c01a85e520d608d4055909f006208ac0ee86a4806b3b4414589070fea1fc412b87f705521fcc402865d0c3200d4401837d0fba012c2f4811501561ff41b884fd01d21ffa025c65d0516241c3fb861906fa1f7400287f91992012626387fc806b201432e8ed10516241c3f887f719b61aac00987f90ba2047c2258a950ff613cc6dc401381b6336c8dc80128053184418340159c3a01ac556400989761ffa002c00d051a00243388005002a15ac2f2802904a200d409586590d3a1aac67f80c5213100a62f28028802b003414680050012005427180490ce2094408680330176067c6ea81810255012634384e3198e428c23c80331c8a))) (q (q (ReplayFast.packedGroup 6 0x1fec0078005100a184400080070cba4744081800300260a1c83d87f2802700144028611000e1fec001800f0cfe000400c84cf0ba2005a007c005100a184400080070cba20242ed87d50f6e1ee43cc80f50f2a45cc40184f30a0620043fe84770066129c4f140038a0613e400887fc800300043fe8003001e200c0098c470011006e26387f88027003c91c87f7000a20143088001012e1f7432e801300761fca00bc05d0035004e8608002801f000c00780130fed000e00288050c22000404b800700062022009c6af000a2014145805b100e086c0c680e0801f001440286110002025c3fe8007001a202435580170ce2336c3fc8323097a1ffc8188cd7001e32540c68012802f000404b800d101200144028611000e197440390c10fa61fca007c5d11975003600288050c22001c001c5db057d00063ee8005100a197400087f9001a1fdc00185df0faa1ee430882891db2023a001c001001a1fdc3ee88090006003c04a8803247214043fc8007000a201432e86110bba113c186806b1e75003e4048003000200343fb87f3000a201430880070cba0aec336800f0d56200c06080119db22002007c0050ff237cc3ff84c1100617346574003850e1fcc0008045001a1fdc3ee8005100a197430882bb06fa00f2000c011001e0004404828b050e1fcc00288050c221fdc3ee80070cba02b401d880719b648e2000c011000e0014402800300020c52007c011000a201400b8809000600040074017800a201400e80170bd2195c4038cdf006e1fea00bc01d21aa005a00ec007000a20143478caf19061ffc401809d100d005e0038005100a19742f48029100d003e0088005100a000c11f800e80231f74283808f1dd21fea007c7d50f6e19840038005100a038c81586170fe21fec1d68334800f00144028695001e001c3fe801d101200443ea87b70f32007c3ee8003055a0ac400b401f822a1034851825100dd007600780070ffa00743ee8519081a428c126828b065a42f43fb815f055e1fc200ec01d0ff6001c3fe8005100a009c15887ff0fee016c01c8806803b003c00380bd0ff9001e0038005100a00742e98806803b001c00888092182001c008880900b61fdc15487f504820abc3f882b100b21f72008c0050355001e244800f0d2a001440280111012001c3fd805d097e1ffc3ea87b70f320564403802f05c9001e0088809000a201400e80070fe20abc15580178fee01543fa4007802220240028805003a003c00387f505520ab43fb87dd050a02240324007802220240028805003a00b43da8c410f6e1e6434a800700da1fdc04182b10fb9004600b87f705620abc15487dd0fe21fd40998241003e1ffc008851b00be37c402c8ed10326024a008c489002e1fdc15782a90fea008440187f105621f7434a8005100a1fec02e80110f5205bc31481be80431fc40078005100a1aac66d813119ae201c02e80230fe5007e00b87f7001e0014402801f0ff612ec4018cdb0042201a00fc2af0fe204c4116401789121a540028805188e1ab466a805b05161ffc3f9880701ca11bc2b491450fea0aac156823d0fe21f7408d8c5b00b9003e00687f705521fd415887dd001e090415787f121820162008c79902aa1612007c00d0fee0aa43fa8241055e1fc415887dd0ff21a5c34a8005100a20242ef80110faa20043db80790f321ffc26587fd0a32095c23a84a6800b005c0078005001a1fdc15882af05521f743f887f50a2a18940578edb0049005e0078005002e202402587f105660abc3ee80690fed005e2f5800f0d221fdc15780af0fe1003e00f800f0ffe005c4048005097e3b243fe401f802e20243fc85e1001e1ffc33280f1009600340c687f100561fda00bc0170ff6001435581110009005e00286ab001e1ffc30980170ffa197c25e85030ff21e5466d85eb0fae201c65786890c5619d43f9905b0069005e002861307ca19ac355808d0ff2112c00b80fd100e19c42f28cba802f0014288851d0a4a032413f880108660e1a007c00f17aa0012007c0310ffa00fc3fd8503001e202432f804b002e040c3fc801f221d00c60068017801e1ff401f87fb0a062024078804b033a065c3f88031002e028c403403f800a1ff4007803f0cbe3b5c40084f70f2a1edc40487d50996174421887f8807f202430a803e801f1ff432f80050d56010c00786130c2a1fec62787f08087001435587fd0a06025c27b87fb008e2002007c00523721794403800f0ff2010c224844b0ff6144c175851d0cd2031a021c0052372179440385d1013d009e1588042800b200c00287fd0012200c013800f0ff200140244043988e1fda002c027011a1fe440184c10ffe3b3c3fd861309fe05a423090c1000a311c3f987dd0fee48e40b682b105762a3c18640279006010c1c782490ff248ac2cf869f100245ec4038521004e1f5c82640278086200c404865b01e2012c0cb819d07661f743f88275004e1fea021c2a5101100fe02587f0806f00e43ff8037007b2f54401403787ca0e1413583e5070a13fc01c87ff0ba6185c32e831b1cc21a746f98037013d00e62e9856900721aac315803d10023a5418d9023019a1e5c2248c410422032201ec4f908e614941e7904d0fae1e643a78117017100e61f28803070a00e4400851f079d00e674a831b04d500de14587f705620abc3ee87f10a32) (ReplayFast.packedGroup 3 0x1fca009c57300b61a3c53b8a95050e00bc11089068013001440285d3100e000c2ed880900b617743fc800f100600042a18041032606643fe814f01460022007c00f0ffa000c000861f222e202400684f710023b5c1d7400f8002000c0028805153e02f424e82570ffe09540c68045101219940e640038ff6000c094800e80071fdc3fd800f0002001c00288050cba000c40184ff01ea0e143d48013002a1fc4267836118721ff4314862b0ba212ec00d880705a21ffa00ac007000a201407a87d700ca15e400b87f3206a0aec00a852107c2200200bd0c1001d004e3fb8005100a1844003865d050e0ec43f940038fee)) (q (ReplayFast.packedGroup 2 0x1440286110002001c0c691750fae071c3fb8053192e159c18d808b1002148481a8014801b0034005c00f1006002c27a80108013003c0018001000a20142ee87f90012116c005400980121fc400288050bb620242e9880700b61fdc2ee87f90ba2003c4018611000e19743ca87d700261ffc8448015a182) (ReplayFast.packedGroup 1 0x4001800d1012071c3fb8001001a202400382270fe6002c004800f1006000c00288050a861fc433682bb0099001e00688090016002400788030006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29444 : (runProg 6 (evenMask 217) (s29444,get4 s29444 0) p29444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h63 h64 h74 h76 h84 h90 h94 h108 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z3977 u12 12) u20 20) u76 76) u84 84)
  have u67 := (R (R (R (R Z3978 u12 12) u20 20) u76 76) u84 84)
  have u5 := (R (R (R (R Z3979 u12 12) u20 20) u76 76) u84 84)
  have u69 := (R (R (R (R Z3980 u12 12) u20 20) u76 76) u84 84)
  have u56 := (R (R (R (R (R Z4765 u12 12) u20 20) u76 76) u84 84) u120 120)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29444 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4760 u12 12) u20 20) u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1135 7),Z5522,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1959,(R Z7739 u28 28),Z1959,Z1959⟩,(R u117 Z2761 117)⟩,⟨⟨(R u71 Z330 71),(R (R Z4916 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1390,Z5791,Z1390,Z1390⟩,(R u121 Z2125 121),(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R Z646 u69 69),(R (R Z5066 u20 20) u84 84),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u1 Z1663 1),Z6914,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 Z2364 62),Z3441⟩,⟨⟨(R u65 Z847 65),Z5240,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,Z7242,Z1818,Z1818⟩,Z2581,Z3729⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4804 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1172 71),Z5587,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1984 7),Z7798,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u71 Z362 71),Z4959,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6723,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2226,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z5109 u20 20) u84 84),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1724,(R Z6996 u28 28),Z1724,Z1724⟩,(R u63 Z2404 63),Z3505⟩,⟨⟨Z917,Z5277,Z917,Z917⟩,⟨Z1834,Z7278,Z1834,Z1834⟩,Z2620,Z3789⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R (R Z4842 u12 12) u76 76),(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5656,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R u71 Z2021 71),(R (R u56 Z2902 56) u64 64)⟩,⟨⟨(R u65 Z428 65),Z4985,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 Z1571 63),(R Z6841 u28 28),(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u44 Z2247 44),Z3328⟩,⟨⟨(R u71 Z740 71),(R (R Z5143 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1754,(R Z7061 u74 74),Z1754,Z1754⟩,Z2454,Z3589⟩,⟨⟨(R (R Z1047 u5 5) u53 53),Z5435,(R (R Z1047 u5 5) u53 53),(R (R Z1047 u5 5) u53 53)⟩,⟨(R Z1866 u108 108),Z7456,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2658,Z3866⟩⟩,⟨⟨⟨Z293,(R (R Z4871 u12 12) u76 76),Z293,Z293⟩,⟨(R Z1364 u28 28),Z5696,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2077 u120 120),(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5014,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1630 u64 64),(R Z6889 u74 74),(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2325,Z3382⟩,⟨⟨Z798,(R (R Z5185 u20 20) u84 84),Z798,Z798⟩,⟨(R Z1789 u3 3),(R Z7158 u74 74),(R Z1789 u3 3),(R Z1789 u3 3)⟩,Z2504,Z3644⟩,⟨⟨Z1098,Z5468,Z1098,Z1098⟩,⟨(R u117 Z1914 117),Z7657,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u56 Z2683 56),(R (R Z4737 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z4766 u12 12) u20 20) u76 76) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1143 7),Z5530,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1965,(R Z7746 u28 28),Z1965,Z1965⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨Z334,Z4925,Z334,Z334⟩,⟨Z1427,Z5821,Z1427,Z1427⟩,Z2136,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨(R Z651 u69 69),(R (R Z5089 u20 20) u84 84),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u65 Z1692 65),Z6927,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2377 126),Z3447⟩,⟨⟨(R u65 Z854 65),Z5248,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,Z7247,Z1822,Z1822⟩,Z2596,Z3737⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4815 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,Z5592,Z1182,Z1182⟩,⟨(R u7 Z1992 7),Z7822,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2825⟩,⟨⟨(R u71 Z366 71),Z4969,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1504 62),(R Z6733 u74 74),(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2233,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z710 7),(R (R Z5119 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1736,Z7020,Z1736,Z1736⟩,Z2423,Z3521⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z5418,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R u44 Z1838 44),Z7290,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2642,Z3827⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4849 u12 12) u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u121 Z1276 121),Z5666,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2030,(R u57 Z2946 57)⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4993,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1591,Z6849,Z1591,Z1591⟩,(R u44 Z2254 44),Z3341⟩,⟨⟨(R u71 Z748 71),(R (R Z5152 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1758,(R Z7077 u74 74),Z1758,Z1758⟩,Z2463,Z3610⟩,⟨⟨(R u117 Z1056 117),Z5445,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1870 u108 108),Z7468,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2662,Z3875⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4887 u12 12) u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1372,Z5711,Z1372,Z1372⟩,(R Z2081 u120 120),(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z609,Z5029,Z609,Z609⟩,⟨Z1640,(R Z6893 u74 74),Z1640,Z1640⟩,(R Z2342 u125 125),Z3388⟩,⟨⟨(R Z805 u76 76),Z5212,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1793,Z7177,Z1793,Z1793⟩,(R u57 Z2509 57),Z3651⟩,⟨⟨Z1108,Z5488,Z1108,Z1108⟩,⟨Z1928,(R Z7688 u28 28),Z1928,Z1928⟩,Z2700,(R (R Z4742 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4775 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1149 7),Z5537,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1971,(R Z7761 u28 28),Z1971,Z1971⟩,(R u62 (R u56 Z2783 56) 62)⟩,⟨⟨(R u7 Z338 7),Z4931,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1450,(R Z6549 u28 28),Z1450,Z1450⟩,(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩,⟨⟨Z655,(R (R Z5095 u20 20) u84 84),Z655,Z655⟩,⟨(R u65 Z1700 65),Z6950,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2386 126),Z3471⟩,⟨⟨(R Z887 u20 20),Z5253,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u44 Z1826 44),Z7259,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2605,Z3757⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4819 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1222,Z5600,Z1222,Z1222⟩,⟨(R u7 Z1997 7),Z7840,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u71 Z370 71),Z4973,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1516 62),Z6764,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2237 u108 108),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u7 Z719 7),(R (R Z5131 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,Z7034,Z1743,Z1743⟩,Z2434,Z3531⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5422,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1850,Z7304,Z1850,Z1850⟩,Z2647,Z3833⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4859 u12 12) u76 76),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u90 Z1316 90),Z5673,(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2052,(R u121 Z2957 121)⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z4997,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R Z1603 u127 127),Z6864,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u44 (R Z2267 u12 12) 44),Z3355⟩,⟨⟨Z758,(R (R Z5165 u20 20) u84 84),Z758,Z758⟩,⟨Z1762,(R (R Z7132 u28 28) u74 74),Z1762,Z1762⟩,Z2482,Z3615⟩,⟨⟨(R Z1070 u69 69),Z5449,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z1895 u5 5) u53 53),Z7481,(R (R Z1895 u5 5) u53 53),(R (R Z1895 u5 5) u53 53)⟩,Z2666,Z3879⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4908 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1377,Z5732,Z1377,Z1377⟩,(R u57 Z2089 57),(R u121 Z3046 121)⟩,⟨⟨(R Z625 u5 5),(R (R Z5058 u20 20) u84 84),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1651,(R Z6898 u74 74),Z1651,Z1651⟩,(R Z2347 u125 125),Z3415⟩,⟨⟨(R Z810 u76 76),Z5222,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1799,Z7186,Z1799,Z1799⟩,(R u121 Z2542 121),Z3668⟩,⟨⟨Z1121,Z5510,Z1121,Z1121⟩,⟨Z1949,Z7703,Z1949,Z1949⟩,(R Z2716 u84 84),(R (R (R (R Z4751 u12 12) u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4779 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1165 71),Z5546,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1975,Z7774,Z1975,Z1975⟩,(R u62 Z2790 62)⟩,⟨⟨(R u7 Z342 7),Z4954,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1485,Z6716,Z1485,Z1485⟩,(R u44 Z2194 44),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z680,(R (R Z5104 u20 20) u84 84),Z680,Z680⟩,⟨Z1706,Z6991,Z1706,Z1706⟩,(R u126 Z2393 126),Z3498⟩,⟨⟨(R u90 Z907 90),Z5262,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1830,Z7264,Z1830,Z1830⟩,(R Z2611 u122 122),Z3776⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R (R Z4838 u12 12) u76 76),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5611,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u71 Z2013 71),(R u56 Z2888 56)⟩,⟨⟨(R u1 Z392 1),Z4981,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u63 Z1557 63),Z6833,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2241,Z3321⟩,⟨⟨(R u7 Z725 7),(R (R Z5138 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,(R Z7048 u74 74),Z1750,Z1750⟩,(R Z2450 u127 127),Z3572⟩,⟨⟨(R Z969 u67 67),Z5431,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1857,Z7377,Z1857,Z1857⟩,Z2652,Z3860⟩⟩,⟨⟨⟨Z289,(R (R Z4866 u12 12) u76 76),Z289,Z289⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5685,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,Z2067,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z535,Z5004,Z535,Z535⟩,⟨Z1608,(R Z6885 u74 74),Z1608,Z1608⟩,(R Z2318 u61 61),Z3373⟩,⟨⟨(R Z783 u12 12),(R (R Z5173 u20 20) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1771,(R Z7152 u74 74),Z1771,Z1771⟩,Z2500,Z3620⟩,⟨⟨Z1079,Z5457,Z1079,Z1079⟩,⟨Z1902,(R Z7592 u28 28),Z1902,Z1902⟩,(R u56 Z2672 56),Z3883⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4912 u20 20) u84 84),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1384,Z5762,Z1384,Z1384⟩,(R u121 Z2117 121),(R u121 Z3059 121)⟩,⟨⟨Z632,(R (R Z5062 u20 20) u84 84),Z632,Z632⟩,⟨(R Z1655 u94 94),Z6908,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u62 Z2356 62),Z3425⟩,⟨⟨(R u1 Z823 1),Z5229,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1814 u67 67),Z7199,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u121 (R u117 Z2550 117) 121),Z3689⟩,⟨⟨(R Z1127 u94 94),Z5514,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1954,Z7716,Z1954,Z1954⟩,(R u117 Z2748 117),(R (R (R (R Z4756 u12 12) u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z4761 u12 12) u20 20) u76 76) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1137 7),Z5523,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1961,(R Z7740 u28 28),Z1961,Z1961⟩,(R u117 Z2764 117)⟩,⟨⟨(R u71 Z331 71),Z4922,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1391,Z5797,Z1391,Z1391⟩,(R u121 Z2126 121),Z3104⟩,⟨⟨(R Z647 u69 69),(R (R Z5067 u20 20) u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u1 Z1666 1),Z6915,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 Z2365 62),Z3443⟩,⟨⟨(R u65 Z849 65),Z5241,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,Z7243,Z1819,Z1819⟩,Z2582,Z3732⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4806 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1174 71),Z5588,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1986 7),Z7801,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z363 71),Z4961,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6725,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2228,(R u63 Z3231 63)⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z5110 u20 20) u84 84),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1726,(R Z6998 u28 28),Z1726,Z1726⟩,(R u63 Z2407 63),Z3506⟩,⟨⟨Z935,Z5285,Z935,Z935⟩,⟨(R u44 Z1835 44),Z7281,(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2623,Z3800⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4843 u12 12) u76 76),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5661,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u71 Z2022 71),(R (R u56 Z2904 56) u64 64)⟩,⟨⟨(R u65 Z430 65),Z4986,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1574,(R Z6843 u28 28),Z1574,Z1574⟩,(R u44 Z2248 44),Z3333⟩,⟨⟨(R u71 Z742 71),(R (R Z5149 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,(R Z7063 u74 74),Z1755,Z1755⟩,(R u44 Z2455 44),Z3591⟩,⟨⟨(R (R Z1049 u5 5) u53 53),Z5441,(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,⟨Z1867,Z7458,Z1867,Z1867⟩,Z2659,Z3868⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4874 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1368,Z5700,Z1368,Z1368⟩,Z2078,(R u57 Z3020 57)⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5015,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1637,(R Z6890 u74 74),Z1637,Z1637⟩,Z2332,Z3384⟩,⟨⟨Z799,Z5208,Z799,Z799⟩,⟨(R Z1790 u3 3),(R Z7165 u74 74),(R Z1790 u3 3),(R Z1790 u3 3)⟩,(R Z2505 u108 108),Z3645⟩,⟨⟨Z1101,Z5471,Z1101,Z1101⟩,⟨(R Z1919 u69 69),Z7667,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2690 u20 20),(R (R Z4738 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4772 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1145 7),Z5532,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1966,(R Z7749 u28 28),Z1966,Z1966⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u7 Z335 7),Z4927,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1433 90),Z5855,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u44 Z2151 44),(R Z3119 u122 122)⟩,⟨⟨Z652,(R (R Z5091 u20 20) u84 84),Z652,Z652⟩,⟨(R u65 Z1694 65),Z6937,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2380 126),Z3449⟩,⟨⟨(R u65 Z856 65),Z5250,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u44 Z1823 44),(R Z7252 u28 28),(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2598,Z3750⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4816 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u56 Z1197 56),Z5593,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u7 Z1993 7),Z7825,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u63 (R u56 Z2830 56) 63)⟩,⟨⟨(R u71 Z367 71),Z4970,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 Z1509 62),(R Z6735 u74 74),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2234,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z713 7),(R (R Z5121 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1739,Z7026,Z1739,Z1739⟩,Z2428,Z3522⟩,⟨⟨(R Z943 u3 3),Z5419,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1845,Z7298,Z1845,Z1845⟩,Z2643,Z3828⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4852 u12 12) u76 76),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u121 Z1277 121),Z5667,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u56 Z2042 56),(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z493,Z4994,Z493,Z493⟩,⟨Z1600,Z6856,Z1600,Z1600⟩,(R u44 Z2256 44),Z3351⟩,⟨⟨(R u71 Z749 71),(R (R Z5155 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1759,(R Z7080 u74 74),Z1759,Z1759⟩,(R u44 Z2467 44),Z3611⟩,⟨⟨(R u117 Z1058 117),Z5446,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,Z7469,Z1871,Z1871⟩,Z2663,Z3876⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4904 u20 20) u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1373,Z5715,Z1373,Z1373⟩,(R Z2082 u120 120),(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z615,Z5031,Z615,Z615⟩,⟨Z1642,(R Z6894 u74 74),Z1642,Z1642⟩,(R Z2344 u125 125),Z3390⟩,⟨⟨(R Z806 u76 76),Z5214,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1794,Z7179,Z1794,Z1794⟩,(R u121 Z2535 121),Z3661⟩,⟨⟨Z1109,Z5489,Z1109,Z1109⟩,⟨Z1931,(R Z7692 u28 28),Z1931,Z1931⟩,Z2706,(R (R Z4744 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4776 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1158 71),Z5543,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1972,(R Z7762 u28 28),Z1972,Z1972⟩,(R u62 (R u56 Z2786 56) 62)⟩,⟨⟨(R u7 Z339 7),Z4932,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1461,(R Z6713 u74 74),Z1461,Z1461⟩,(R (R Z2187 u74 74) u122 122),(R u62 Z3191 62)⟩,⟨⟨Z656,(R (R Z5096 u20 20) u84 84),Z656,Z656⟩,⟨(R u65 Z1701 65),Z6971,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2388 126),Z3472⟩,⟨⟨(R u90 Z895 90),Z5256,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u44 Z1827 44),Z7260,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R Z2607 u122 122),Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4820 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1229 u84 84),Z5601,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2007 71),Z7848,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z386,Z4974,Z386,Z386⟩,⟨(R u62 Z1520 62),Z6821,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2238 u108 108),Z3317⟩,⟨⟨(R u7 Z720 7),(R (R Z5132 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,Z7036,Z1744,Z1744⟩,Z2440,Z3545⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5423,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1851,Z7332,Z1851,Z1851⟩,Z2648,Z3854⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4861 u12 12) u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5674,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,Z2057,(R u121 Z2961 121)⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z5000,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R Z1604 u127 127),Z6867,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2295,Z3357⟩,⟨⟨Z774,(R (R Z5166 u20 20) u84 84),Z774,Z774⟩,⟨Z1763,(R Z7143 u74 74),Z1763,Z1763⟩,Z2488,Z3616⟩,⟨⟨Z1076,Z5452,Z1076,Z1076⟩,⟨(R (R Z1897 u5 5) u53 53),Z7482,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,(R u56 Z2667 56),Z3880⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4909 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1378,Z5733,Z1378,Z1378⟩,(R u57 Z2095 57),(R u121 Z3047 121)⟩,⟨⟨Z628,(R (R Z5059 u20 20) u84 84),Z628,Z628⟩,⟨Z1652,(R Z6899 u74 74),Z1652,Z1652⟩,Z2348,Z3417⟩,⟨⟨Z811,Z5225,Z811,Z811⟩,⟨Z1805,Z7191,Z1805,Z1805⟩,(R u121 (R u117 Z2544 117) 121),Z3670⟩,⟨⟨(R Z1123 u94 94),Z5511,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1951,Z7712,Z1951,Z1951⟩,(R (R Z2717 u84 84) u120 120),(R (R (R (R Z4753 u12 12) u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4782 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1167 71),Z5559,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1976,Z7777,Z1976,Z1976⟩,(R u62 Z2792 62)⟩,⟨⟨(R u7 Z343 7),Z4955,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1487,Z6718,Z1487,Z1487⟩,(R u44 Z2196 44),(R u126 Z3201 126)⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z5105 u20 20) u84 84),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1712,(R Z6992 u28 28),Z1712,Z1712⟩,(R u126 Z2394 126),Z3500⟩,⟨⟨(R u90 Z908 90),Z5269,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1831,Z7266,Z1831,Z1831⟩,(R Z2612 u122 122),Z3778⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z4839 u12 12) u76 76),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5627,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u71 Z2016 71),(R u56 Z2897 56)⟩,⟨⟨(R u1 Z398 1),Z4982,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u63 Z1560 63),Z6834,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u44 Z2243 44),Z3322⟩,⟨⟨(R u71 Z733 71),(R (R Z5139 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1751,(R Z7050 u74 74),Z1751,Z1751⟩,(R Z2451 u127 127),Z3574⟩,⟨⟨Z1023,Z5432,Z1023,Z1023⟩,⟨Z1860,Z7429,Z1860,Z1860⟩,Z2655,Z3861⟩⟩,⟨⟨⟨Z290,(R (R Z4868 u12 12) u76 76),Z290,Z290⟩,⟨Z1341,Z5687,Z1341,Z1341⟩,Z2069,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z538,Z5005,Z538,Z538⟩,⟨Z1614,(R Z6886 u74 74),Z1614,Z1614⟩,(R Z2319 u61 61),Z3375⟩,⟨⟨Z787,(R (R Z5176 u20 20) u84 84),Z787,Z787⟩,⟨Z1773,(R Z7153 u74 74),Z1773,Z1773⟩,(R Z2501 u108 108),Z3633⟩,⟨⟨Z1080,Z5465,Z1080,Z1080⟩,⟨(R u117 Z1903 117),(R Z7595 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u56 Z2677 56),Z3886⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4913 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1385,Z5766,Z1385,Z1385⟩,(R u121 Z2119 121),(R u121 Z3060 121)⟩,⟨⟨Z635,(R (R Z5063 u20 20) u84 84),Z635,Z635⟩,⟨(R Z1656 u94 94),Z6909,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u62 Z2358 62),Z3427⟩,⟨⟨(R u65 Z840 65),Z5230,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1815 u67 67),Z7200,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u121 (R u117 Z2551 117) 121),Z3690⟩,⟨⟨(R Z1128 u94 94),Z5515,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1955,Z7725,Z1955,Z1955⟩,(R u117 Z2751 117),(R (R (R (R Z4757 u12 12) u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z4762 u12 12) u20 20) u76 76) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1139 7),Z5525,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1962,(R Z7742 u28 28),Z1962,Z1962⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u71 Z332 71),Z4923,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1421 90),Z5817,(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u121 Z2128 121),Z3106⟩,⟨⟨(R Z649 u69 69),(R (R Z5068 u20 20) u84 84),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u1 Z1672 1),Z6923,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2367 62),Z3445⟩,⟨⟨(R u65 Z851 65),Z5242,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u44 Z1820 44),Z7245,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2586,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4813 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1175 71),Z5590,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1987 7),Z7810,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z364 71),Z4966,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6726,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2230,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z705,(R (R Z5116 u20 20) u84 84),Z705,Z705⟩,⟨Z1729,Z7006,Z1729,Z1729⟩,(R u63 Z2413 63),Z3517⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z5292,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u44 Z1836 44),Z7285,(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2632,Z3823⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4844 u12 12) u76 76),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5664,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u71 Z2023 71),(R u57 Z2939 57)⟩,⟨⟨(R u65 Z431 65),Z4991,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1581,(R Z6846 u28 28),Z1581,Z1581⟩,(R u44 Z2250 44),Z3335⟩,⟨⟨(R u71 Z745 71),(R (R Z5150 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,(R Z7073 u74 74),Z1756,Z1756⟩,(R u44 Z2459 44),Z3596⟩,⟨⟨(R u117 Z1053 117),Z5443,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1868 u108 108),Z7463,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2660,Z3873⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4876 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1369,Z5709,Z1369,Z1369⟩,(R Z2079 u120 120),(R u57 Z3021 57)⟩,⟨⟨(R Z545 u67 67),Z5016,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1638,(R (R Z6891 u28 28) u74 74),Z1638,Z1638⟩,Z2334,Z3385⟩,⟨⟨Z800,Z5209,Z800,Z800⟩,⟨(R Z1791 u3 3),(R Z7166 u74 74),(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R Z2506 u108 108),Z3647⟩,⟨⟨Z1103,Z5475,Z1103,Z1103⟩,⟨Z1924,Z7671,Z1924,Z1924⟩,Z2694,(R (R Z4739 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4773 u12 12) u76 76),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1146 7),Z5534,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1968,(R Z7752 u28 28),Z1968,Z1968⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u7 Z336 7),Z4929,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6029 u74 74),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R (R Z2183 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,⟨⟨Z653,(R (R Z5092 u20 20) u84 84),Z653,Z653⟩,⟨(R u65 Z1695 65),Z6939,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2382 126),Z3469⟩,⟨⟨Z864,Z5251,Z864,Z864⟩,⟨Z1824,(R Z7255 u28 28),Z1824,Z1824⟩,Z2599,Z3754⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4817 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1203 u20 20),Z5596,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1995 7),Z7832,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 (R u56 Z2834 56) 63)⟩,⟨⟨(R u71 Z368 71),Z4971,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 Z1510 62),(R Z6736 u74 74),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2235,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z714 7),(R (R Z5127 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,Z7029,Z1740,Z1740⟩,Z2429,Z3524⟩,⟨⟨Z958,Z5420,Z958,Z958⟩,⟨Z1847,Z7300,Z1847,Z1847⟩,Z2645,Z3829⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4853 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u121 Z1279 121),Z5670,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u56 Z2044 56),(R u121 Z2955 121)⟩,⟨⟨Z512,Z4995,Z512,Z512⟩,⟨(R Z1601 u127 127),Z6858,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u44 Z2259 44),Z3352⟩,⟨⟨(R u71 Z751 71),(R (R Z5159 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1760,(R Z7107 u74 74),Z1760,Z1760⟩,(R u44 Z2472 44),Z3613⟩,⟨⟨(R u117 Z1064 117),Z5447,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1893 u5 5),Z7472,(R Z1893 u5 5),(R Z1893 u5 5)⟩,Z2664,Z3877⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4906 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1375,Z5725,Z1375,Z1375⟩,Z2083,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R Z620 u5 5),Z5036,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1649,(R Z6895 u74 74),Z1649,Z1649⟩,(R Z2345 u125 125),Z3412⟩,⟨⟨(R Z807 u76 76),Z5215,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1796,Z7183,Z1796,Z1796⟩,(R u121 (R u117 Z2538 117) 121),Z3663⟩,⟨⟨Z1114,Z5492,Z1114,Z1114⟩,⟨Z1937,(R Z7695 u28 28),Z1937,Z1937⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4745 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4777 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1161 71),Z5544,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1973,Z7769,Z1973,Z1973⟩,(R u62 (R u56 Z2787 56) 62)⟩,⟨⟨(R u7 Z340 7),Z4952,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1469 u61 61),Z6714,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R (R (R Z2188 u74 74) u108 108) u122 122),(R u62 Z3192 62)⟩,⟨⟨Z657,(R (R Z5102 u20 20) u84 84),Z657,Z657⟩,⟨(R u65 Z1703 65),Z6983,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2390 126),Z3489⟩,⟨⟨Z897,Z5258,Z897,Z897⟩,⟨Z1828,Z7262,Z1828,Z1828⟩,(R Z2608 u122 122),Z3763⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4821 u12 12) u76 76),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5609,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u71 Z2010 71),(R u56 Z2884 56)⟩,⟨⟨Z387,Z4979,Z387,Z387⟩,⟨Z1553,Z6824,Z1553,Z1553⟩,(R Z2239 u108 108),Z3318⟩,⟨⟨(R u7 Z722 7),(R (R Z5133 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R Z7042 u74 74),Z1746,Z1746⟩,(R Z2448 u127 127),Z3547⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5426,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1854,(R Z7357 u28 28),Z1854,Z1854⟩,Z2649,Z3858⟩⟩,⟨⟨⟨Z285,(R (R Z4862 u12 12) u76 76),Z285,Z285⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5680,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,Z2058,(R u121 Z2962 121)⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z5002,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R Z1605 u127 127),Z6876,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2310,Z3359⟩,⟨⟨(R Z779 u12 12),(R (R Z5167 u20 20) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1764,(R Z7147 u74 74),Z1764,Z1764⟩,Z2489,Z3617⟩,⟨⟨Z1077,Z5454,Z1077,Z1077⟩,⟨Z1899,Z7513,Z1899,Z1899⟩,Z2668,Z3881⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4910 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1379,Z5736,Z1379,Z1379⟩,(R u121 Z2112 121),(R u121 Z3048 121)⟩,⟨⟨Z629,(R (R Z5060 u20 20) u84 84),Z629,Z629⟩,⟨(R Z1653 u94 94),(R Z6900 u74 74),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u62 Z2351 62),Z3422⟩,⟨⟨(R u1 Z814 1),Z5227,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,Z7193,Z1808,Z1808⟩,(R u121 Z2547 121),Z3675⟩,⟨⟨(R Z1124 u94 94),Z5512,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1952,Z7713,Z1952,Z1952⟩,(R (R Z2718 u84 84) u120 120),(R (R (R (R Z4754 u12 12) u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4801 u12 12) u76 76),Z35,Z35⟩,⟨(R u71 Z1169 71),Z5566,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,Z7780,Z1977,Z1977⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u7 Z344 7),Z4956,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1490,Z6719,Z1490,Z1490⟩,(R u44 Z2198 44),(R u126 Z3202 126)⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z5107 u20 20) u84 84),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1713,(R Z6993 u28 28),Z1713,Z1713⟩,Z2401,Z3501⟩,⟨⟨(R u90 Z910 90),Z5270,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u44 Z1832 44),Z7267,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2613,Z3780⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z4840 u12 12) u76 76),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u57 Z1248 57),Z5632,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u71 Z2018 71),(R (R u56 Z2899 56) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4983,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 Z1566 63),(R Z6839 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u44 Z2244 44),Z3326⟩,⟨⟨(R u71 Z736 71),(R (R Z5141 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1752,(R Z7051 u74 74),Z1752,Z1752⟩,(R Z2452 u127 127),Z3575⟩,⟨⟨(R Z1044 u5 5),Z5433,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1863,Z7439,Z1863,Z1863⟩,Z2656,Z3862⟩⟩,⟨⟨⟨Z291,(R (R Z4869 u12 12) u76 76),Z291,Z291⟩,⟨Z1358,Z5691,Z1358,Z1358⟩,Z2071,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5006,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6887 u74 74),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R Z2320 u61 61),Z3376⟩,⟨⟨Z788,(R (R Z5178 u20 20) u84 84),Z788,Z788⟩,⟨(R Z1787 u3 3),(R Z7155 u74 74),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R Z2502 u108 108),Z3635⟩,⟨⟨Z1082,Z5466,Z1082,Z1082⟩,⟨(R u117 Z1905 117),Z7637,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u56 Z2678 56),(R (R (R (R Z4733 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4914 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1386,Z5768,Z1386,Z1386⟩,(R u121 Z2121 121),(R Z3069 u127 127)⟩,⟨⟨Z641,(R (R Z5064 u20 20) u84 84),Z641,Z641⟩,⟨(R Z1658 u94 94),Z6911,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u62 Z2360 62),Z3428⟩,⟨⟨(R u65 Z843 65),Z5235,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u67 67),Z7236,(R Z1816 u67 67),(R Z1816 u67 67)⟩,Z2560,Z3691⟩,⟨⟨Z1129,Z5516,Z1129,Z1129⟩,⟨Z1956,(R Z7734 u28 28),Z1956,Z1956⟩,(R u117 Z2757 117),(R (R (R (R Z4758 u12 12) u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z4763 u12 12) u20 20) u76 76) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1141 7),Z5526,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1963,(R Z7743 u28 28),Z1963,Z1963⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4924,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u90 Z1424 90),Z5818,(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2131,Z3115⟩,⟨⟨(R Z650 u69 69),(R (R Z5088 u20 20) u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1689 65),Z6925,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 Z2368 62),Z3446⟩,⟨⟨(R u65 Z853 65),Z5247,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1821,Z7246,Z1821,Z1821⟩,Z2590,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4814 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1177,Z5591,Z1177,Z1177⟩,⟨(R u7 Z1990 7),Z7821,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z365 71),Z4968,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1499 u125 125),(R Z6732 u74 74),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2232,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z707 7),(R (R Z5117 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1735,Z7016,Z1735,Z1735⟩,(R u63 Z2415 63),Z3519⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z5296,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1837,Z7286,Z1837,Z1837⟩,Z2634,Z3826⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4847 u12 12) u76 76),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u121 Z1274 121),Z5665,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2024,(R u57 Z2940 57)⟩,⟨⟨(R Z436 u74 74),Z4992,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1582,Z6848,Z1582,Z1582⟩,(R u44 Z2253 44),Z3339⟩,⟨⟨(R u71 Z746 71),(R (R Z5151 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,(R Z7075 u74 74),Z1757,Z1757⟩,(R u44 Z2461 44),Z3609⟩,⟨⟨Z1054,Z5444,Z1054,Z1054⟩,⟨(R Z1869 u108 108),Z7466,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2661,Z3874⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4884 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1370,Z5710,Z1370,Z1370⟩,(R Z2080 u120 120),(R u57 Z3022 57)⟩,⟨⟨Z599,Z5021,Z599,Z599⟩,⟨Z1639,(R Z6892 u74 74),Z1639,Z1639⟩,Z2336,Z3386⟩,⟨⟨Z804,Z5210,Z804,Z804⟩,⟨Z1792,Z7173,Z1792,Z1792⟩,Z2507,Z3649⟩,⟨⟨Z1106,Z5481,Z1106,Z1106⟩,⟨Z1925,Z7680,Z1925,Z1925⟩,Z2695,(R (R Z4741 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4774 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1148 7),Z5535,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1969,(R Z7754 u28 28),Z1969,Z1969⟩,Z2772⟩,⟨⟨(R u7 Z337 7),Z4930,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1447,Z6329,Z1447,Z1447⟩,(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩,⟨⟨Z654,(R (R Z5094 u20 20) u84 84),Z654,Z654⟩,⟨(R u65 Z1698 65),Z6941,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2384 126),Z3470⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z5252,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1825,Z7258,Z1825,Z1825⟩,Z2602,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4818 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1210,Z5598,Z1210,Z1210⟩,⟨(R u7 Z1996 7),Z7835,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z369 71),Z4972,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u62 Z1515 62),(R Z6737 u74 74),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2236 u108 108),(R u126 Z3306 126)⟩,⟨⟨(R u7 Z716 7),(R (R Z5128 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,Z7030,Z1741,Z1741⟩,Z2432,Z3528⟩,⟨⟨Z961,Z5421,Z961,Z961⟩,⟨Z1848,Z7302,Z1848,Z1848⟩,Z2646,Z3830⟩⟩,⟨⟨⟨Z267,(R (R Z4857 u12 12) u76 76),Z267,Z267⟩,⟨(R u121 Z1280 121),Z5672,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u56 Z2047 56),(R u121 Z2956 121)⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z4996,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1602 u127 127),Z6861,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u44 (R Z2264 u12 12) 44),Z3353⟩,⟨⟨Z754,(R (R Z5160 u20 20) u84 84),Z754,Z754⟩,⟨Z1761,(R Z7126 u74 74),Z1761,Z1761⟩,(R Z2478 u64 64),Z3614⟩,⟨⟨(R u117 Z1067 117),Z5448,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1894 u5 5) u53 53),Z7474,(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,Z2665,Z3878⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4907 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1376,Z5727,Z1376,Z1376⟩,(R u57 Z2086 57),(R u57 Z3032 57)⟩,⟨⟨(R Z621 u5 5),Z5037,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1650,(R Z6896 u74 74),Z1650,Z1650⟩,(R Z2346 u125 125),Z3413⟩,⟨⟨(R Z809 u76 76),Z5217,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1797,Z7185,Z1797,Z1797⟩,(R u121 Z2541 121),Z3665⟩,⟨⟨Z1115,Z5509,Z1115,Z1115⟩,⟨Z1948,Z7702,Z1948,Z1948⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4749 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4778 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1163 71),Z5545,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1974,Z7771,Z1974,Z1974⟩,(R u62 Z2789 62)⟩,⟨⟨(R u7 Z341 7),Z4953,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1470 u61 61),Z6715,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2189,(R u62 Z3193 62)⟩,⟨⟨Z663,(R (R Z5103 u20 20) u84 84),Z663,Z663⟩,⟨(R u65 Z1704 65),Z6987,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2391 126),Z3495⟩,⟨⟨(R u90 Z899 90),Z5261,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u44 Z1829 44),Z7263,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R Z2610 u122 122),Z3775⟩⟩,⟨⟨⟨Z141,(R (R Z4826 u12 12) u76 76),Z141,Z141⟩,⟨(R (R Z1231 u84 84) u120 120),Z5610,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u71 Z2012 71),(R u56 Z2885 56)⟩,⟨⟨(R u1 Z389 1),Z4980,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1554,Z6831,Z1554,Z1554⟩,(R Z2240 u108 108),Z3319⟩,⟨⟨(R u7 Z723 7),(R (R Z5136 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,(R Z7044 u74 74),Z1749,Z1749⟩,Z2449,Z3550⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5429,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1856,Z7375,Z1856,Z1856⟩,Z2651,Z3859⟩⟩,⟨⟨⟨Z287,(R (R Z4863 u12 12) u76 76),Z287,Z287⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5682,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,Z2061,(R u121 Z2963 121)⟩,⟨⟨(R Z519 u3 3),Z5003,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1606,(R Z6884 u74 74),Z1606,Z1606⟩,(R Z2316 u61 61),Z3372⟩,⟨⟨(R Z780 u12 12),(R (R Z5172 u20 20) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1765,(R Z7150 u74 74),Z1765,Z1765⟩,Z2495,Z3619⟩,⟨⟨Z1078,Z5456,Z1078,Z1078⟩,⟨(R u117 Z1900 117),(R Z7588 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u56 Z2671 56),Z3882⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4911 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1381,Z5761,Z1381,Z1381⟩,(R u121 Z2115 121),(R u121 Z3058 121)⟩,⟨⟨Z631,(R (R Z5061 u20 20) u84 84),Z631,Z631⟩,⟨(R Z1654 u94 94),Z6906,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u62 Z2354 62),Z3424⟩,⟨⟨(R u1 Z817 1),Z5228,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1813 u67 67),Z7197,(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u121 Z2548 121),Z3677⟩,⟨⟨(R Z1126 u94 94),Z5513,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1953,Z7715,Z1953,Z1953⟩,(R u117 Z2746 117),(R (R (R (R Z4755 u12 12) u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4803 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1171 71),Z5567,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1981 7),Z7788,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u71 Z361 71),Z4958,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6720,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2207,(R u126 Z3207 126)⟩,⟨⟨(R Z702 u94 94),(R (R Z5108 u20 20) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1723,(R Z6995 u28 28),Z1723,Z1723⟩,Z2402,Z3503⟩,⟨⟨(R Z913 u84 84),Z5275,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u44 Z1833 44),Z7276,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2619,Z3786⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R (R Z4841 u12 12) u76 76),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5653,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u71 Z2019 71),(R (R u56 Z2900 56) u64 64)⟩,⟨⟨(R u65 Z427 65),Z4984,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 Z1569 63),(R Z6840 u28 28),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u44 Z2245 44),Z3327⟩,⟨⟨(R u71 Z739 71),(R (R Z5142 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1753,(R Z7059 u74 74),Z1753,Z1753⟩,(R Z2453 u127 127),Z3579⟩,⟨⟨(R (R Z1046 u5 5) u53 53),Z5434,(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,⟨(R Z1865 u108 108),(R Z7448 u28 28),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2657,Z3864⟩⟩,⟨⟨⟨Z292,(R (R Z4870 u12 12) u76 76),Z292,Z292⟩,⟨(R Z1363 u28 28),Z5693,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2074,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z5007,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z6888 u74 74),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2323,Z3378⟩,⟨⟨Z794,(R (R Z5181 u20 20) u84 84),Z794,Z794⟩,⟨(R Z1788 u3 3),(R Z7156 u74 74),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R Z2503 u108 108),Z3642⟩,⟨⟨Z1087,Z5467,Z1087,Z1087⟩,⟨(R u117 Z1911 117),(R Z7647 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2680,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4915 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1387,Z5772,Z1387,Z1387⟩,(R u121 Z2123 121),Z3071⟩,⟨⟨Z644,(R (R Z5065 u20 20) u84 84),Z644,Z644⟩,⟨Z1659,Z6912,Z1659,Z1659⟩,(R u62 Z2362 62),Z3430⟩,⟨⟨(R u65 Z845 65),Z5237,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u67 67),Z7239,(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2576,Z3696⟩,⟨⟨(R u7 Z1132 7),Z5519,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1957,(R Z7736 u28 28),Z1957,Z1957⟩,(R u117 Z2758 117),(R (R (R (R Z4759 u12 12) u20 20) u76 76) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29444 ok29444)
