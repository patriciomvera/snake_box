import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s37875 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244369) (lf 8781695136252470034526) (lf 90117)) (node (lf 1417379) (lf 94562295316504) (lf 1417379) (lf 1417379)) (node (lf 100344827939107644646129676) (lf 1008906379606097974) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805324288199) (lf 891809492369981488) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 123152819290136) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 1117009263874179136) (lf 14698586323) (lf 14698586323)) (node (lf 1941733) (lf 8560009903114404757516) (lf 1941733) (lf 1941733))) (node (node (lf 14161240211) (lf 981879282806915083) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 8265096193911231774748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354476007636) (lf 8486484175180238897236) (lf 136354476007636) (lf 136354476007636)) (node (lf 1693419988264583256) (lf 8560054946807259938842) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 121506840682651) (lf 136348502523976) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042054213) (lf 8043735273822407524396) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212121) (lf 882782501905924108) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195163) (lf 7969903260431649685546) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 1026920777309929496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898132676) (lf 1008908577555415098) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454243941) (lf 972881982244192318) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 253963) (lf 102263909990424) (lf 253963) (lf 253963)) (node (lf 7583834161) (lf 8412490002516081475612) (lf 7583834161) (lf 7583834161)) (node (lf 121510599237843) (lf 954875276826345544) (lf 121510599237843) (lf 121510599237843)) (node (lf 62129856946257) (lf 936849886958714892) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84022336846697872777953286) (lf 100059853537291) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 102816283967642) (lf 9150611967044938924060) (lf 102816283967642) (lf 102816283967642)) (node (lf 1810525) (lf 9150593986731289870426) (lf 1810525) (lf 1810525)) (node (lf 893021) (lf 6494001599448057430048) (lf 893021) (lf 893021))) (node (node (lf 4228112411) (lf 116557293158484) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172895966150788) (lf 1026915280557473836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397716005191888) (lf 936830095480979476) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3424553) (lf 8560226095687728234544) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 102816082649251) (lf 123151745286168) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448523) (lf 8265123232001670463546) (lf 14027448523) (lf 14027448523)) (node (lf 66528037642313) (lf 972888579313958986) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1695903) (lf 126450682494987) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 7822257242551085383708) (lf 12282388643) (lf 12282388643)) (node (lf 14967054535) (lf 1026943867054456904) (lf 14967054535) (lf 14967054535)) (node (lf 974931) (lf 8781650055176219508748) (lf 974931) (lf 974931))) (node (node (lf 85231410240267290920763402) (lf 1008908580441292858) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015844192430) (lf 837764093523214380) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101305037) (lf 1117019159479058534) (lf 15101305037) (lf 15101305037)) (node (lf 3227907) (lf 999900283084193824) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 1117015861950873696) (lf 1318945) (lf 1318945)) (node (lf 57730333745223) (lf 918834384642506806) (lf 57730333745223) (lf 57730333745223)) (node (lf 1859779) (lf 720660611901685786) (lf 1859779) (lf 1859779)) (node (lf 3473719) (lf 936859785516154954) (lf 3473719) (lf 3473719)))) (node (node (node (lf 79174032212100) (lf 3449251) (lf 79174032212100) (lf 79174032212100)) (node (lf 15906218155) (lf 1026932871938015256) (lf 15906218155) (lf 15906218155)) (node (lf 62128917192777) (lf 125351037042752) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040878283) (lf 6272586616372495335436) (lf 16040878283) (lf 16040878283))) (node (node (lf 14026940553) (lf 1035913685262712860) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503480342) (lf 918820090991411228) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1108007568218308758) (lf 8265123241897275113548) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2023543) (lf 8560036930209727168534) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 125351036977163) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 1116987273641459756) (lf 5033746499) (lf 5033746499)) (node (lf 14967070879) (lf 855780694075883568) (lf 14967070879) (lf 14967070879)) (node (lf 3211535) (lf 828759099599880230) (lf 3211535) (lf 3211535))) (node (node (lf 123156108132496) (lf 136348502524016) (lf 123156108132496) (lf 123156108132496)) (node (lf 14698537163) (lf 7822338321638029361206) (lf 14698537163) (lf 14698537163)) (node (lf 1062977070778040516) (lf 999887087334047776) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3195205) (lf 7969903274725300846660) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3473749) (lf 155659) (lf 155659)) (node (lf 1876141) (lf 981879282806915096) (lf 1876141) (lf 1876141)) (node (lf 130306155323595) (lf 1116992771199991862) (lf 130306155323595) (lf 130306155323595)) (node (lf 127008828350631) (lf 104465953783870) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293049477) (lf 9059893259) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 1117018059967332376) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 119854284357696) (lf 1728707) (lf 1728707)) (node (lf 15906676909) (lf 828755799320117260) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182728842672787832836) (lf 1026915279751708683) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638576050203) (lf 9150539909450900865052) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765570287955625001034) (lf 8486511196778003169364) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 136905775456473) (lf 8191147086930162090010) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88521223348365) (lf 1008918473160097803) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926090784102505085681668) (lf 954857686519414828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345490649) (lf 972854494453497868) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391773) (lf 909828291610361904) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 19865075750) (lf 918836583665713176) (lf 19865075750) (lf 19865075750)) (node (lf 8707854107422429315212) (lf 1116994970222919738) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528037642343) (lf 936856483760046148) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187979) (lf 112159246352408) (lf 1187979) (lf 1187979)) (node (lf 97318457409680) (lf 6863008536317934354460) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510599237829) (lf 112157702848584) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129856716849) (lf 7969849200743446724620) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671546515) (lf 981884780365135883) (lf 10671546515) (lf 10671546515)) (node (lf 4362575917) (lf 6863008545114027376684) (lf 4362575917) (lf 4362575917)) (node (lf 6241869853) (lf 1035947768579670106) (lf 6241869853) (lf 6241869853)) (node (lf 2105581) (lf 828759099197227040) (lf 2105581) (lf 2105581))) (node (node (lf 6375858207) (lf 1008926169741606923) (lf 6375858207) (lf 6375858207)) (node (lf 56630151028807) (lf 1116987273641852972) (lf 56630151028807) (lf 56630151028807)) (node (lf 9445746397715736690848) (lf 1071938084302340116) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3260715) (lf 8781695110963702595632) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 136347495432216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 8412724206189379584058) (lf 13893198023) (lf 13893198023)) (node (lf 136904835916005) (lf 1044949471886901328) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214731789) (lf 136347495104523) (lf 2214731789) (lf 2214731789)) (node (lf 1515699) (lf 8486340029205837201436) (lf 1515699) (lf 1515699)) (node (lf 14564253847) (lf 1035953265466703944) (lf 14564253847) (lf 14564253847)) (node (lf 679987) (lf 7674566191972782178324) (lf 679987) (lf 679987))) (node (node (lf 120407194837147) (lf 102262098051083) (lf 120407194837147) (lf 120407194837147)) (node (lf 860289795624386718) (lf 8264979109117012951084) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832738461) (lf 792710508083281932) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 7969849211738563002400) (lf 3449251) (lf 3449251))) (node (node (lf 35736342732817) (lf 125351842578439) (lf 35736342732817) (lf 35736342732817)) (node (lf 57730333810761) (lf 1026920777310011446) (lf 57730333810761) (lf 57730333810761)) (node (lf 13134604257418583777378) (lf 891797397742075930) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3440955) (lf 1071971072872398928) (lf 3440955) (lf 3440955)))) (node (node (node (lf 106507) (lf 3187075) (lf 106507) (lf 106507)) (node (lf 1062946280693907596) (lf 981901273039798296) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085573325) (lf 954875276826345536) (lf 123709085573325) (lf 123709085573325)) (node (lf 130857723248842) (lf 7453178237092054122508) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1543675923) (lf 1116978477548142603) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 1026906483658915868) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332377) (lf 8412724216084984234060) (lf 53332287332377) (lf 53332287332377)) (node (lf 974951) (lf 8560226081394077073430) (lf 974951) (lf 974951))) (node (node (lf 18143888187405) (lf 136347495432203) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 1008900880974020652) (lf 13624713411) (lf 13624713411)) (node (lf 53332690051153) (lf 114361558278224) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326223) (lf 936849888703545382) (lf 3326223) (lf 3326223))) (node (node (lf 3422871587) (lf 819740897712504856) (lf 3422871587) (lf 3422871587)) (node (lf 44535388921925) (lf 8043735279319965663286) (lf 44535388921925) (lf 44535388921925)) (node (lf 57731273252903) (lf 855775197792813094) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408201) (lf 8781623064364780814404) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 94565516541976) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 981886979388473402) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805189808295) (lf 114361558433872) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7526974222789667537028) (lf 85770966892568) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 6715389547731715719196) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 123152819290176) (lf 1744981) (lf 1744981)) (node (lf 7584211023) (lf 8191120057635816423436) (lf 7584211023) (lf 7584211023))) (node (node (lf 117108525670547) (lf 94567060602924) (lf 117108525670547) (lf 117108525670547)) (node (lf 11584825526706189451290) (lf 981870488190664732) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122610379350171) (lf 1026937270790029396) (lf 122610379350171) (lf 122610379350171)) (node (lf 141303956185273) (lf 7453340374375221149722) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 990879889489084556) (lf 112157702848523) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377247941) (lf 8486484153190006341676) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345490593) (lf 720657313366802452) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522845) (lf 7453340386469849055280) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3457381) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 1026922976333217816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 8412634134196832010298) (lf 5436465223) (lf 5436465223)) (node (lf 8121032807) (lf 1071964472581406788) (lf 8121032807) (lf 8121032807))) (node (node (lf 1695889) (lf 119855827861528) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 7822239228152575868956) (lf 3959873587) (lf 3959873587)) (node (lf 990910679573217476) (lf 1026937269984591944) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13577312605488510992432) (lf 7674755338759085572108) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 18143619768341) (lf 100063074762763) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356244535) (lf 7822239236948668891180) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820749) (lf 1026943867859796064) (lf 6241820749) (lf 6241820749)) (node (lf 7449862207) (lf 8560081971703559094304) (lf 7449862207) (lf 7449862207))) (node (node (lf 14966595743) (lf 119856096477274) (lf 14966595743) (lf 14966595743)) (node (lf 15503777987) (lf 7822257256844736544822) (lf 15503777987) (lf 15503777987)) (node (lf 6778806339) (lf 101165137199126) (lf 6778806339) (lf 6778806339)) (node (lf 3391789) (lf 972881985465417790) (lf 3391789) (lf 3391789)))) (node (node (node (lf 319495) (lf 3506545) (lf 319495) (lf 319495)) (node (lf 11068532865974057410602) (lf 123151745351704) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 16040714439) (lf 1026922977138868282) (lf 16040714439) (lf 16040714439)) (node (lf 136355080093924) (lf 1071975467697684568) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5436088337) (lf 837755296490422283) (lf 5436088337) (lf 5436088337)) (node (lf 12349489300) (lf 918820090991345692) (lf 12349489300) (lf 12349489300)) (node (lf 14161600663) (lf 1117019159478976584) (lf 14161600663) (lf 14161600663)) (node (lf 2023603) (lf 7453340371076686266388) (lf 2023603) (lf 2023603))) (node (node (lf 102815008776339) (lf 4832362507) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738221944865) (lf 94562832351276) (lf 35738221944865) (lf 35738221944865)) (node (lf 6376087631) (lf 909811794976522266) (lf 6376087631) (lf 6376087631)) (node (lf 3383707) (lf 7969876233336327274528) (lf 3383707) (lf 3383707))) (node (node (lf 87046200935750735069642768) (lf 1117018059967332363) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1663051) (lf 918834384642572342) (lf 1663051) (lf 1663051)) (node (lf 128108474425541) (lf 747685508200841248) (lf 128108474425541) (lf 128108474425541)) (node (lf 3350935) (lf 7674728344649111994430) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155211) (lf 3416479) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 116555749425176) (lf 7449485359) (lf 7449485359)) (node (lf 114912791199888) (lf 1035940071326974016) (lf 114912791199888) (lf 114912791199888)) (node (lf 130857051963562) (lf 8559982881516640485388) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10134659219) (lf 837764098019508268) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 7822338307344378200092) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769417) (lf 8486529206778466173004) (lf 66526963769417) (lf 66526963769417)) (node (lf 2040055) (lf 6272640667264605274138) (lf 2040055) (lf 2040055))) (node (node (lf 51129505521677) (lf 123154362794056) (lf 51129505521677) (lf 51129505521677)) (node (lf 14161600707) (lf 1116987273641525292) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 675616919046504460) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162391) (lf 8560199068592405823526) (lf 3162391) (lf 3162391))) (node (node (lf 1400995) (lf 954848888546885656) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 954863184077553718) (lf 42336231399437) (lf 42336231399437)) (node (lf 108203214782563847118798886) (lf 972868788104658982) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195211) (lf 8560289158177139441734) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 100060390408216) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301325) (lf 102262098100282) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076843046387410583718) (lf 130854232850542) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 139275) (lf 100059182202891) (lf 139275) (lf 139275)) (node (lf 4362477613) (lf 7527046286976412385308) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726248130400632852) (lf 1117018059967332416) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503521126143398363182) (lf 8191147079233580695564) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14295474325) (lf 1116987273641295883) (lf 14295474325) (lf 14295474325)) (node (lf 102816351084699) (lf 1008892085954936860) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253867210) (lf 1117009263874408532) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1153058410315186360) (lf 8560226083593100328986) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214846487) (lf 1008922874092453972) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276964839618) (lf 8486511174787770613804) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 141302345441489) (lf 855765302188163092) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211559) (lf 7674728336952530599984) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3424615) (lf 9463472261) (lf 9463472261)) (node (lf 11745468587) (lf 4832362520) (lf 11745468587) (lf 11745468587)) (node (lf 6375989323) (lf 8265096210403906191418) (lf 6375989323) (lf 6375989323)) (node (lf 7584161893) (lf 999907978054975558) (lf 7584161893) (lf 7584161893))) (node (node (lf 1302663) (lf 123151744958475) (lf 1302663) (lf 1302663)) (node (lf 1532083) (lf 819740901605031964) (lf 1532083) (lf 1532083)) (node (lf 990910679573102740) (lf 1008926169741606984) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 974965) (lf 7969930265536739541004) (lf 974965) (lf 974965))) (node (node (lf 1261056276323049494) (lf 102263910105146) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 4228309039) (lf 8486322023603420708908) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 1117015860944175200) (lf 14832853205) (lf 14832853205)) (node (lf 210014103650366) (lf 891813892027105312) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12819095703) (lf 1035951068658057312) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 8486340043499488362550) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369789603) (lf 936831194992607254) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 936856486981271620) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 11068532865974057410572) (lf 136347495497752) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 53331750395977) (lf 112155286896704) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960203) (lf 6272568601973985820684) (lf 16040960203) (lf 16040960203))) (node (node (lf 11879456909) (lf 981870486713761803) (lf 11879456909) (lf 11879456909)) (node (lf 65424633159703) (lf 1026906483658850332) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917878626533526) (lf 8412670172889455689804) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 135255098540210) (lf 828750302432985110) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 8043492070650799079562) (lf 116557561364544) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441187619047604256) (lf 1008900880973955116) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025195679) (lf 909815093511405600) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260685) (lf 8781587015776552484896) (lf 3260685) (lf 3260685))) (node (node (lf 88521290514576) (lf 126453166243942) (lf 88521290514576) (lf 88521290514576)) (node (lf 13893214411) (lf 1026920777310076982) (lf 13893214411) (lf 13893214411)) (node (lf 130307766132933) (lf 882793497022201888) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473729) (lf 7969930293024530235454) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 119854284357656) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1008922871206674496) (lf 1728595) (lf 1728595)) (node (lf 7584194605) (lf 828750301761896460) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403111059) (lf 94567328710700) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 8486421093999130017820) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 9150621000632472748108) (lf 15101272277) (lf 15101272277)) (node (lf 2023607) (lf 7453250302382673575962) (lf 2023607) (lf 2023607))) (node (node (lf 85837127663780156267462668) (lf 7516782599) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 8412634126500250615852) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517664) (lf 765688911594078220) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326231) (lf 936849888971980842) (lf 3326231) (lf 3326231))) (node (node (lf 12013854883) (lf 85769423388696) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114947140) (lf 981884781841825846) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108608643239) (lf 972870987127914538) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457357) (lf 8560262142076933308496) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (node (lf 15369347235) (lf 94562832187416) (lf 15369347235) (lf 15369347235)) (node (lf 100344827939109294114897932) (lf 8486529194683838267446) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108608413863) (lf 936845488643768368) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95118293082253) (lf 3473791) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 1117015860944044056) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 1008926169741606976) (lf 14295916739) (lf 14295916739)) (node (lf 1941709) (lf 8781370831999322030092) (lf 1941709) (lf 1941709))) (node (node (lf 7748434236364146507923) (lf 981879286095626284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 8412670146501176623132) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 981901274516242516) (lf 1794139) (lf 1794139)) (node (lf 1693419988130267224) (lf 8781415875692177211418) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 86322065875085) (lf 954875276826345483) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734143692805) (lf 8265096202707324796972) (lf 46734143692805) (lf 46734143692805)) (node (lf 123710025212113) (lf 891789701160681484) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277083) (lf 7969930282029413957674) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 100063074762776) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8117504253868195217548) (lf 1026922976333332538) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66527500755045) (lf 1044939576282251326) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385035) (lf 4295163915) (lf 385035) (lf 385035)) (node (lf 62126769446929) (lf 8486276978811053899804) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311307530437) (lf 1008918473160097864) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856946225) (lf 1044936278015803404) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10256524826167014998022) (lf 100064618414134) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4362575931) (lf 1035913683719208988) (lf 4362575931) (lf 4362575931)) (node (lf 6510321755) (lf 8486529214475047567450) (lf 6510321755) (lf 6510321755)) (node (lf 892989) (lf 7010510433512864399392) (lf 892989) (lf 892989))) (node (node (lf 6375596059) (lf 116555749425163) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276964839556) (lf 9150611975841031946284) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8302034753247350751392) (lf 972858892500008980) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457321) (lf 8191327243009885143088) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1155205) (lf 3309935) (lf 1155205) (lf 1155205)) (node (lf 11745452195) (lf 125351036977176) (lf 11745452195) (lf 11745452195)) (node (lf 14027448519) (lf 8412697184591615311930) (lf 14027448519) (lf 14027448519)) (node (lf 8121098345) (lf 1044946173352017994) (lf 8121098345) (lf 8121098345))) (node (node (lf 1695919) (lf 9060614168) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 8043618171436002656284) (lf 12282388627) (lf 12282388627)) (node (lf 16577716441) (lf 1035951066443415624) (lf 16577716441) (lf 16577716441)) (node (lf 974899) (lf 7010456383720266088468) (lf 974899) (lf 974899))) (node (node (lf 85232590831888008332066826) (lf 1026922976333217803) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015844192414) (lf 7527109346167288709164) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101304989) (lf 81372988219412) (lf 15101304989) (lf 15101304989)) (node (lf 3252619) (lf 1044936279357980704) (lf 3252619) (lf 3252619))) (node (node (lf 35736342749213) (lf 1117015860944044043) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933703852101) (lf 954863182198341686) (lf 48933703852101) (lf 48933703852101)) (node (lf 1859747) (lf 765696608175472666) (lf 1859747) (lf 1859747)) (node (lf 3522871) (lf 972891881070067792) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9195012228) (lf 3473785) (lf 9195012228) (lf 9195012228)) (node (lf 11879686285) (lf 1035940071326973976) (lf 11879686285) (lf 11879686285)) (node (lf 53331750363153) (lf 126450682888256) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040878251) (lf 6493947545257412608012) (lf 16040878251) (lf 16040878251))) (node (node (lf 11879587985) (lf 1035913683047514123) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091763) (lf 954848888547246108) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 8486484170782192386124) (lf 1777753) (lf 1777753)) (node (lf 991351) (lf 8560081966206000955414) (lf 991351) (lf 991351))) (node (node (lf 18143888236565) (lf 125353654517824) (lf 18143888236565) (lf 18143888236565)) (node (lf 5570617411) (lf 918828887084433452) (lf 5570617411) (lf 5570617411)) (node (lf 1008928926708908190) (lf 936845487368699952) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244303) (lf 7010555472807673069606) (lf 3244303) (lf 3244303))) (node (node (lf 123156108116112) (lf 136347495825419) (lf 123156108116112) (lf 123156108116112)) (node (lf 14698504387) (lf 8043699250522946633782) (lf 14698504387) (lf 14698504387)) (node (lf 1892455) (lf 1044923083607834656) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 7969930296323065118788) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286731) (lf 3490133) (lf 286731) (lf 286731)) (node (lf 15369347205) (lf 1008900880973791256) (lf 15369347205) (lf 15369347205)) (node (lf 114912724082829) (lf 102259413745722) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805726941383) (lf 107764488667204) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112710479093893) (lf 123154362793995) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 126451354222616) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 1117012562409111616) (lf 1728659) (lf 1728659)) (node (lf 15906480301) (lf 7010528436916257636364) (lf 15906480301) (lf 15906480301))) (node (node (lf 83418980732527781374738436) (lf 1026915282369413164) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11584834534455804051498) (lf 8265123215508996046876) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12765570287955625000986) (lf 1008922872280514644) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 136905775456441) (lf 909828290133966874) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506840682637) (lf 1026932871938015243) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111747289283) (lf 9150539918246993887276) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179297) (lf 1044912088491556876) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440925) (lf 936849889374634032) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (node (lf 162734700625958) (lf 954865381221548056) (lf 162734700625958) (lf 162734700625958)) (node (lf 8707854109071898083468) (lf 7822338323837052616762) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129454243913) (lf 972885280779075652) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187975) (lf 112155286503435) (lf 1187975) (lf 1187975)) (node (lf 11879694480) (lf 819740898383806492) (lf 11879694480) (lf 11879694480)) (node (lf 121510599237781) (lf 1117004865827602504) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129722499121) (lf 8191210129628363997196) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282159251) (lf 1008906381149601846) (lf 12282159251) (lf 12282159251)) (node (lf 4362575901) (lf 819749694476828716) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 9150621008329054142554) (lf 6510321749) (lf 6510321749)) (node (lf 2105565) (lf 7010555469509138186272) (lf 2105565) (lf 2105565))) (node (node (lf 10805829787) (lf 1026940568519524363) (lf 10805829787) (lf 10805829787)) (node (lf 12027628456416746422278) (lf 837769590544482358) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9445746396616225063072) (lf 720658412878430230) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3309867) (lf 882809992917844030) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1613957) (lf 3441009) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 112155286896664) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 8486511182484352008250) (lf 14966972619) (lf 14966972619)) (node (lf 136355080093924) (lf 1071971069651173456) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3288473613) (lf 136348770959384) (lf 3288473613) (lf 3288473613)) (node (lf 12416606357) (lf 837755300114546716) (lf 12416606357) (lf 12416606357)) (node (lf 16577667223) (lf 125351842578504) (lf 16577667223) (lf 16577667223)) (node (lf 13651122103079349665842) (lf 7010510426915794632724) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 102814874558611) (lf 1116994970222805003) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356260913) (lf 8412553061706957799468) (lf 35738356260913) (lf 35738356260913)) (node (lf 1826911) (lf 909808496441638932) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 8191210140623480274976) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293661) (lf 125351842578443) (lf 53330676293661) (lf 53330676293661)) (node (lf 12101532535098123534404) (lf 1035927976698970166) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13134604255219359170628) (lf 909811796251590682) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3473723) (lf 999917876880851032) (lf 3473723) (lf 3473723)))) (node (node (node (lf 221195) (lf 3219847) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 1008922871206674456) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 981896874993221696) (lf 123709085556881) (lf 123709085556881)) (node (lf 130857723248810) (lf 7674539165976971395084) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1812111379) (lf 1116978478823964700) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 1035913683047874588) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 8486511192379956658252) (lf 66526426865737) (lf 66526426865737)) (node (lf 974903) (lf 6272613645666841002010) (lf 974903) (lf 974903))) (node (node (lf 33537319477269) (lf 112155286896651) (lf 33537319477269) (lf 33537319477269)) (node (lf 14161584323) (lf 1026915279751938092) (lf 14161584323) (lf 14161584323)) (node (lf 53332690051105) (lf 909831586185822270) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178773) (lf 7969849215037097885734) (lf 3178773) (lf 3178773))) (node (node (lf 6644097059) (lf 837755296490422296) (lf 6644097059) (lf 6644097059)) (node (lf 59928820162635) (lf 8265096208204882935862) (lf 59928820162635) (lf 59928820162635)) (node (lf 61029808136231) (lf 882796795557085222) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424585) (lf 7674755370644922777670) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 1106053) (lf 1106053)) (node (lf 6912598055) (lf 1116987273641295896) (lf 6912598055) (lf 6912598055)) (node (lf 121509793849485) (lf 1008908577555349562) (lf 121509793849485) (lf 121509793849485)) (node (lf 9076870068535266394310) (lf 118759604944984) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7527046280383705464964) (lf 85763786211339) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477615) (lf 6862963500321660567580) (lf 4362477615) (lf 4362477615)) (node (lf 46734814781461) (lf 1117015860944044096) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584210991) (lf 8781415867995595816972) (lf 7584210991) (lf 7584210991))) (node (node (lf 14295408787) (lf 94565516541963) (lf 14295408787) (lf 14295408787)) (node (lf 11584834533905444192282) (lf 9150566931048665137180) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610245066907) (lf 9150611997831264501844) (lf 122610245066907) (lf 122610245066907)) (node (lf 141303956054201) (lf 7674728324857902694426) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 990878240020267148) (lf 1117004865827602443) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289221) (lf 981879284283686956) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890961617) (lf 747678911131074580) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178785) (lf 7674701315354766327856) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409392645) (lf 3506533) (lf 1409392645) (lf 1409392645)) (node (lf 10994466657705893576714) (lf 1035930175722176536) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6376005711) (lf 918836586081779770) (lf 6376005711) (lf 6376005711)) (node (lf 7047274569) (lf 909835985507401798) (lf 7047274569) (lf 7047274569))) (node (node (lf 1302667) (lf 119852807421963) (lf 1302667) (lf 1302667)) (node (lf 3691405347) (lf 8043600157037493141532) (lf 3691405347) (lf 3691405347)) (node (lf 990910679573217428) (lf 1035944469373550664) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13577312605488510795824) (lf 7969903243938975268876) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 48929945346069) (lf 1116992771199516683) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592315) (lf 8043600165833586163756) (lf 4362592315) (lf 4362592315)) (node (lf 6241820701) (lf 9150612004428334268512) (lf 6241820701) (lf 6241820701)) (node (lf 210014640652382) (lf 8781442900588476366880) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10671579287) (lf 1117012562409111563) (lf 10671579287) (lf 10671579287)) (node (lf 15503843527) (lf 8043618185729653817398) (lf 15503843527) (lf 15503843527)) (node (lf 15504023779) (lf 855766401699790870) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 1044939579503476798) (lf 3440941) (lf 3440941)))) (node (node (node (lf 581639) (lf 3539313) (lf 581639) (lf 581639)) (node (lf 11068532859376786292748) (lf 125351037042712) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040845519) (lf 9150611983537613340730) (lf 16040845519) (lf 16040845519)) (node (lf 16644907238) (lf 1044957168468295774) (lf 16644907238) (lf 16644907238))) (node (node (lf 5436219409) (lf 85766202163211) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 954848888547180572) (lf 1499191) (lf 1499191)) (node (lf 16577716423) (lf 136347495825480) (lf 16577716423) (lf 16577716423)) (node (lf 1859795) (lf 8560145015501272629268) (lf 1859795) (lf 1859795))) (node (node (lf 120409073901723) (lf 9328721984) (lf 120409073901723) (lf 120409073901723)) (node (lf 1441187619047702576) (lf 918828887084367916) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12913153249393756454942) (lf 936833392740794394) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178765) (lf 7969885240535582031904) (lf 3178765) (lf 3178765))) (node (node (lf 87046201075363972919787536) (lf 1117018061242564708) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12175202411205714526218) (lf 954863182198407222) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15638241507) (lf 792721504474628128) (lf 15638241507) (lf 15638241507)) (node (lf 3375425) (lf 7969876249829001691198) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1269899) (lf 3441021) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 1117009263874179096) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 112157702848576) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1941613) (lf 8781343810401557757964) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 94562295316491) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 8043699236229295472668) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287234073) (lf 1026932872743518284) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712130743) (lf 6494019610548032061466) (lf 16712130743) (lf 16712130743))) (node (node (lf 85835946946058649289785356) (lf 125353654517832) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15235342531) (lf 7822338316140471222316) (lf 15235342531) (lf 15235342531)) (node (lf 53332555800609) (lf 693631317556019212) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211543) (lf 8560289140584953397286) (lf 3211543) (lf 3211543))) (node (node (lf 1466531) (lf 981870486713761816) (lf 1466531) (lf 1466531)) (node (lf 51132727140421) (lf 8265123229802647207990) (lf 51132727140421) (lf 51132727140421)) (node (lf 108203214755541699262988326) (lf 1044926382142717990) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375437) (lf 8781650087062056714310) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 954863182198259736) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323533) (lf 1116994970222854202) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076870068535266164902) (lf 882809989696618558) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 253969) (lf 102258473893895) (lf 253969) (lf 253969)) (node (lf 7583703085) (lf 7822194192156302082076) (lf 7583703085) (lf 7583703085)) (node (lf 102762974708232082422267924) (lf 126451354222656) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16040911055) (lf 8560081960708442816524) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408773) (lf 837769590141796363) (lf 14295408773) (lf 14295408773)) (node (lf 104466155454634) (lf 9150593952646429409308) (lf 104466155454634) (lf 104466155454634)) (node (lf 999920078253867162) (lf 8412724223781565628506) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1153058410315055288) (lf 8781587012478017601562) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 4228128799) (lf 1026937269984591883) (lf 4228128799) (lf 4228128799)) (node (lf 954875284410613892) (lf 1008900882047959084) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709622460577) (lf 882786899952435220) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227943) (lf 8560172052492199690288) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3457383) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431523) (lf 112155286831128) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 8412670162993851039802) (lf 7449731147) (lf 7449731147)) (node (lf 66527500738633) (lf 1044943974328762438) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433735) (lf 125353386082328) (lf 1433735) (lf 1433735)) (node (lf 1466531) (lf 837755296893321244) (lf 1466531) (lf 1466531)) (node (lf 14967054547) (lf 1026940568519524424) (lf 14967054547) (lf 14967054547)) (node (lf 958547) (lf 8191291194421656813580) (lf 958547) (lf 958547))) (node (node (lf 1261056276323049492) (lf 918836583665713163) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 105015911309487) (lf 819749697698054188) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853197) (lf 1035953266137808996) (lf 14832853197) (lf 14832853197)) (node (lf 17249018081) (lf 909828290536620064) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966579351) (lf 1035951066443415563) (lf 14966579351) (lf 14966579351)) (node (lf 57729259987013) (lf 837769593765707830) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892579) (lf 972859992011636758) (lf 1892579) (lf 1892579)) (node (lf 3359031) (lf 1044942878038360132) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (node (lf 11879686315) (lf 954875276826345496) (lf 11879686315) (lf 11879686315)) (node (lf 62127843418185) (lf 116553870278720) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040960171) (lf 7453160222693544607756) (lf 16040960171) (lf 16040960171))) (node (node (lf 14026940557) (lf 981870490002604060) (lf 14026940557) (lf 14026940557)) (node (lf 11437260579116744491030) (lf 1035913683047809052) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1108007568621060246) (lf 8486457149184428113996) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 991349) (lf 7674566193072293806102) (lf 991349) (lf 991349))) (node (node (lf 8043618172539944263818) (lf 119852807749643) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1441187618913386528) (lf 1026915279751872556) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101321423) (lf 792724801734443046) (lf 15101321423) (lf 15101321423)) (node (lf 3293453) (lf 8191327234213792120864) (lf 3293453) (lf 3293453))) (node (node (lf 1008894837821505680) (lf 1117019160485757030) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 120410282221763) (lf 1035927976699035702) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906709733) (lf 891800696276959264) (lf 15906709733) (lf 15906709733)) (node (lf 3506497) (lf 8191291221909447508030) (lf 3506497) (lf 3506497)))) (node (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 1117012562409111576) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 1026937269984591936) (lf 6107603027) (lf 6107603027)) (node (lf 7315693645) (lf 7010483400919983849484) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013723795) (lf 918828887084204043) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 918820093407363100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885013) (lf 1117004865827897420) (lf 16711885013) (lf 16711885013)) (node (lf 2039929) (lf 7674611231267590848538) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736230924) (lf 9060614216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 55530236715075) (lf 8486421102795223040044) (lf 55530236715075) (lf 55530236715075)) (node (lf 12986944728738600452128) (lf 792710509358350348) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3424537) (lf 1044936280029069354) (lf 3424537) (lf 3424537))) (node (node (lf 15235080355) (lf 1116978477548142616) (lf 15235080355) (lf 15235080355)) (node (lf 100344237589254090412032012) (lf 9150566945342316298294) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 135805726957799) (lf 101166882029616) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490125) (lf 8781623070961850581072) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 286725) (lf 286725)) (node (lf 1876131) (lf 918828887084204056) (lf 1876131) (lf 1876131)) (node (lf 114912724082885) (lf 9150611981338590085174) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407143526599) (lf 972874285662797872) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479126669) (lf 3506559) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 1035953265466703896) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 1026940568519524416) (lf 14295916691) (lf 14295916691)) (node (lf 1941677) (lf 7453232280287582666764) (lf 1941677) (lf 1941677))) (node (node (lf 1220629) (lf 1008900883591462956) (lf 1220629) (lf 1220629)) (node (lf 16644513974) (lf 8486457122796149047324) (lf 16644513974) (lf 16644513974)) (node (lf 52233044189211) (lf 9150566961834990714964) (lf 52233044189211) (lf 52233044189211)) (node (lf 141303956300009) (lf 828759098794573850) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 121506572230805) (lf 981896874993221643) (lf 121506572230805) (lf 121506572230805)) (node (lf 55530236715013) (lf 8412670155297269645356) (lf 55530236715013) (lf 55530236715013)) (node (lf 123710025212065) (lf 909804099670196236) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293467) (lf 8560262121186212380714) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 7046832167) (lf 102258876825624) (lf 7046832167) (lf 7046832167)) (node (lf 8707800064226900869260) (lf 1035930175722291258) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 57731273498697) (lf 891820487486259268) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647179) (lf 9060286488) (lf 647179) (lf 647179)) (node (lf 97318457409680) (lf 774704905331245084) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307530389) (lf 1026932871938015304) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856913489) (lf 7453340366678639755276) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10256632915856673923078) (lf 100064886849590) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4094124077) (lf 9150620974244193681436) (lf 4094124077) (lf 4094124077)) (node (lf 6241869909) (lf 1026940569324912730) (lf 6241869909) (lf 6241869909)) (node (lf 761917) (lf 8560036935707285307424) (lf 761917) (lf 761917))) (node (node (lf 4228112407) (lf 1117009264881107028) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 1035922479812231212) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005191840) (lf 999880490264281108) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522857) (lf 8781623053369664536624) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (node (lf 12550791339) (lf 126450682822680) (lf 12550791339) (lf 12550791339)) (node (lf 14966989007) (lf 981886980865081402) (lf 14966989007) (lf 14966989007)) (node (lf 7584161865) (lf 972891877848842320) (lf 7584161865) (lf 7584161865))) (node (node (lf 7600842271574581133446) (lf 7516389387) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 8264979100320919928860) (lf 12550824099) (lf 12550824099)) (node (lf 14967054487) (lf 123152819290184) (lf 14967054487) (lf 14967054487)) (node (lf 811091) (lf 7674539170375017906196) (lf 811091) (lf 811091))) (node (node (lf 87421711769747) (lf 1026922978950807610) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015844126878) (lf 7822257251347178405932) (lf 105015844126878) (lf 105015844126878)) (node (lf 14832804045) (lf 82472499847190) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 7453340377673756033056) (lf 3260675) (lf 3260675))) (node (node (lf 35736342732825) (lf 1035953265466703883) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729796874309) (lf 981884780365217846) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876069) (lf 101165405634586) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 999913478834339920) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9664798852) (lf 3506553) (lf 9664798852) (lf 9664798852)) (node (lf 15906250925) (lf 112157702848536) (lf 15906250925) (lf 15906250925)) (node (lf 101553310987325458780586000) (lf 7516782656) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040681643) (lf 828747003226963980) (lf 16040681643) (lf 16040681643))) (node (node (lf 14027071633) (lf 85770967580700) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957927) (lf 981870486714122268) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 981896876469731404) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121147495) (lf 936849887629803542) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236557) (lf 126450682822667) (lf 18143888236557) (lf 18143888236557)) (node (lf 6644359235) (lf 954857684640268332) (lf 6644359235) (lf 6644359235)) (node (lf 1843297) (lf 1044931878425788464) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 7674638259462424887334) (lf 3260687) (lf 3260687))) (node (node (lf 1335331) (lf 136348770959472) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 8265060179407863906358) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61029942616135) (lf 792724803009511462) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227975) (lf 8560226106682844512324) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3539285) (lf 286739) (lf 286739)) (node (lf 1876101) (lf 1026915279751708696) (lf 1876101) (lf 1876101)) (node (lf 121509793849541) (lf 918836583665762362) (lf 121509793849541) (lf 121509793849541)) (node (lf 135805726941351) (lf 108864000294982) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552966797) (lf 126452897726475) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 1117019159478976536) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 1026943867054456896) (lf 14698569923) (lf 14698569923)) (node (lf 1957999) (lf 7453250294686092181516) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046451145187346) (lf 1035922481355735084) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11584834534455804051482) (lf 8412697168098940895260) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12765570287955624935450) (lf 9150593983432754987092) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 136905775325369) (lf 936849887898239002) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 720662262378037388) (lf 1035940071326973963) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907840311491) (lf 8265123224305089069100) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345490641) (lf 675621317093015572) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473693) (lf 972878686393663536) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (node (lf 19865075760) (lf 981886979388424216) (lf 19865075760) (lf 19865075760)) (node (lf 1695823) (lf 8043699252721969889338) (lf 1695823) (lf 1695823)) (node (lf 7584161895) (lf 999906878543347780) (lf 7584161895) (lf 7584161895))) (node (node (lf 1302673) (lf 116557292929048) (lf 1302673) (lf 1302673)) (node (lf 11879678096) (lf 819740898920677404) (lf 11879678096) (lf 11879678096)) (node (lf 119311307415701) (lf 981901273039798344) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129454063665) (lf 7969876222341210996748) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282224791) (lf 1008906378532012043) (lf 12282224791) (lf 12282224791)) (node (lf 4094009373) (lf 819749695013699628) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 1117012562409291866) (lf 6510321741) (lf 6510321741)) (node (lf 1941725) (lf 7674638256163890004000) (lf 1941725) (lf 1941725))) (node (node (lf 10805829783) (lf 1035947767908483083) (lf 10805829783) (lf 10805829783)) (node (lf 12027736546106338197510) (lf 837769591081353270) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1859683) (lf 747680010642702358) (lf 1859683) (lf 1859683)) (node (lf 3326251) (lf 891817192172601406) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 116553870278680) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1008908578629353530) (lf 16040714443) (lf 16040714443)) (node (lf 136355080093924) (lf 999917873659625560) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5435957261) (lf 774704900767711243) (lf 5435957261) (lf 5435957261)) (node (lf 1466517) (lf 9150422815860589019164) (lf 1466517) (lf 1466517)) (node (lf 14967005383) (lf 1117018059967332424) (lf 14967005383) (lf 14967005383)) (node (lf 2023651) (lf 8560081965106489327636) (lf 2023651) (lf 2023651))) (node (node (lf 120407060603027) (lf 1116994971498381370) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356260897) (lf 837764096207568940) (lf 35738356260897) (lf 35738356260897)) (node (lf 6510338139) (lf 909809595953266710) (lf 6510338139) (lf 6510338139)) (node (lf 3514795) (lf 8560145022098342395936) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293657) (lf 125353654616164) (lf 53330676293657) (lf 53330676293657)) (node (lf 12101532535098593321030) (lf 100063074844726) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 13134604257418583777348) (lf 936833394015862810) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3506491) (lf 1044953873154637912) (lf 3506491) (lf 3506491)))) (node (node (node (lf 352267) (lf 3375485) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 1026937269984591896) (lf 3288719399) (lf 3288719399)) (node (lf 123159329751244) (lf 1008918473160097856) (lf 123159329751244) (lf 123159329751244)) (node (lf 130857723052202) (lf 7969687071156861091852) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1812127763) (lf 819749693805658123) (lf 1812127763) (lf 1812127763)) (node (lf 135802505339063) (lf 85769423749148) (lf 135802505339063) (lf 135802505339063)) (node (lf 48933972287513) (lf 1008918474234003532) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986798647) (lf 7010483408616565243930) (lf 7986798647) (lf 7986798647))) (node (node (lf 51129505521685) (lf 116557292929096) (lf 51129505521685) (lf 51129505521685)) (node (lf 15235326147) (lf 1035922479140896812) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 1044939575007182910) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195157) (lf 8560145025396877279270) (lf 3195157) (lf 3195157))) (node (node (lf 3422904355) (lf 85766202163224) (lf 3422904355) (lf 3422904355)) (node (lf 44535388921869) (lf 8412670160794827784246) (lf 44535388921869) (lf 44535388921869)) (node (lf 65427854647335) (lf 891803994811842598) (lf 65427854647335) (lf 65427854647335)) (node (lf 3457353) (lf 8191264204709729747014) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 1138821) (lf 1138821)) (node (lf 6912663591) (lf 837769590141796376) (lf 6912663591) (lf 6912663591)) (node (lf 130306155323589) (lf 1026922976333267002) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870068535266394278) (lf 122058139828318) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7527046286980976582794) (lf 94560952975371) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583703087) (lf 774704902110019612) (lf 7583703087) (lf 7583703087)) (node (lf 48933972254741) (lf 1035953265466703936) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449927759) (lf 7453277316283856453644) (lf 7449927759) (lf 7449927759))) (node (node (lf 10537312389) (lf 94567329038380) (lf 10537312389) (lf 10537312389)) (node (lf 105015911276699) (lf 8412724189696705167388) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 1035944470044786772) (lf 122610245001371) (lf 122610245001371)) (node (lf 136904835801273) (lf 7969930273233320935450) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 990879889489035404) (lf 981901273039798283) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907840311429) (lf 9150566939844758159404) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709890961569) (lf 792714907404861460) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211553) (lf 7969849220534656024624) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3539301) (lf 4630618117) (lf 4630618117)) (node (lf 10994520702000933650442) (lf 102262098051096) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449747535) (lf 9150503897146556252218) (lf 7449747535) (lf 7449747535)) (node (lf 66528037642341) (lf 936857583271673926) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433739) (lf 119856096296984) (lf 1433739) (lf 1433739)) (node (lf 3691405331) (lf 8264961085922410414108) (lf 3691405331) (lf 3691405331)) (node (lf 972894631594852500) (lf 116555749425224) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13577312605488242360368) (lf 8191264172823892541452) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 48930482233367) (lf 102258876825607) (lf 48930482233367) (lf 48930482233367)) (node (lf 4362592311) (lf 8264961094718503436332) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 1035951067114553440) (lf 6241755165) (lf 6241755165)) (node (lf 210014640652350) (lf 855785095008075808) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12819095707) (lf 1117012563684425818) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177349128326) (lf 8264979114614571089974) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876195) (lf 882787999464062998) (lf 1876195) (lf 1876195)) (node (lf 3457325) (lf 1071961177267748926) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122439) (lf 3359091) (lf 1122439) (lf 1122439)) (node (lf 90673421238059478307651596) (lf 126450682888216) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 9150620990736868098106) (lf 1712209) (lf 1712209)) (node (lf 16644907236) (lf 1071984263790706792) (lf 16644907236) (lf 16644907236))) (node (node (lf 9731940489) (lf 918820090991050763) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 981870486714056732) (lf 30239992635415) (lf 30239992635415)) (node (lf 14966907031) (lf 8043735291414593568844) (lf 14966907031) (lf 14966907031)) (node (lf 1859763) (lf 8560226080294565445652) (lf 1859763) (lf 1859763))) (node (node (lf 120409073868947) (lf 112155286831115) (lf 120409073868947) (lf 120409073868947)) (node (lf 1441187619047702560) (lf 954857684640202796) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101321435) (lf 792721503199559712) (lf 15101321435) (lf 15101321435)) (node (lf 3195149) (lf 7969930276531855818784) (lf 3195149) (lf 3195149))) (node (node (lf 123705863954589) (lf 126452897808486) (lf 123705863954589) (lf 123705863954589)) (node (lf 12175256455500754599946) (lf 981884780365283382) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676963) (lf 101165808287776) (lf 15906676963) (lf 15906676963)) (node (lf 3408193) (lf 8191237178713918963774) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1400971) (lf 3473789) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 1008926169741606936) (lf 7449468971) (lf 7449468971)) (node (lf 123159329751184) (lf 1117004865827602496) (lf 123159329751184) (lf 123159329751184)) (node (lf 7584194661) (lf 6272613637970259607564) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013707411) (lf 94567060275244) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 8265060165114212745244) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 9150611993433217990732) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023655) (lf 828755800259641370) (lf 2023655) (lf 2023655))) (node (node (lf 85837127663781805736280084) (lf 126450682888203) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161633475) (lf 8043699245025388494892) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 720652915320291340) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227927) (lf 8781650069469870669862) (lf 3227927) (lf 3227927))) (node (node (lf 1859747) (lf 1026906483658555416) (lf 1859747) (lf 1859747)) (node (lf 44535388872717) (lf 8412697182392592056374) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407277777123) (lf 101166479376426) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391821) (lf 7969930299621600002122) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 981884780365135896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793800333) (lf 918836583665827898) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076870067985174806694) (lf 891817188951375934) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647185) (lf 102263641554968) (lf 647185) (lf 647185)) (node (lf 62126769446957) (lf 8043555121041219354652) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726246480931749908) (lf 1117019159478976576) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16040911023) (lf 882806691430170636) (lf 16040911023) (lf 16040911023))) (node (node (lf 954848892909928580) (lf 837769595577647158) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104466155454618) (lf 8486529180390187106332) (lf 104466155454618) (lf 104466155454618)) (node (lf 999920078253801626) (lf 8486511200076538052698) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1121531562716496056) (lf 8560262112390119358490) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6375612447) (lf 1035944471588290644) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878448541828) (lf 9150593961442522431532) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 141302345441441) (lf 891794099207192596) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260711) (lf 7969903263730184568880) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122437) (lf 3506535) (lf 1122437) (lf 1122437)) (node (lf 11611234467) (lf 116553870213144) (lf 11611234467) (lf 11611234467)) (node (lf 6375989319) (lf 954865383100809274) (lf 6375989319) (lf 6375989319)) (node (lf 8121032805) (lf 1071965572093034566) (lf 8121032805) (lf 8121032805))) (node (node (lf 1695879) (lf 125351036649483) (lf 1695879) (lf 1695879)) (node (lf 1466515) (lf 837755297430192156) (lf 1466515) (lf 1466515)) (node (lf 14564352199) (lf 1035947767908483144) (lf 14564352199) (lf 14564352199)) (node (lf 958515) (lf 8560226075896518934540) (lf 958515) (lf 958515))) (node (node (lf 1269787) (lf 954865381221548043) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 9150404810258172526636) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832853149) (lf 9150621013826612281444) (lf 14832853149) (lf 14832853149)) (node (lf 17249009888) (lf 936849888300892192) (lf 17249009888) (lf 17249009888))) (node (node (lf 14966841503) (lf 123154362925152) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852103) (lf 9150422830154240180278) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007363) (lf 1044917586049695766) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 972886383511928902) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79174032212100) (lf 3408249) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292621) (lf 981896874993221656) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 119852807815232) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906660523) (lf 5903651734897633214476) (lf 15906660523) (lf 15906660523))) (node (node (lf 10805715081) (lf 1008892087498440732) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578662) (lf 85769423683612) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108004269683425430) (lf 954875278705459276) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 958565) (lf 8191075027137100775446) (lf 958565) (lf 958565))) (node (node (lf 8043618171440365453450) (lf 119856096297024) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 1035922479140831276) (lf 1597507) (lf 1597507)) (node (lf 15101321375) (lf 1071947978631921702) (lf 15101321375) (lf 15101321375)) (node (lf 3326221) (lf 8781623044573571514400) (lf 3326221) (lf 3326221))) (node (node (lf 123156108132508) (lf 1117019159478976523) (lf 123156108132508) (lf 123156108132508)) (node (lf 13758980291) (lf 100063074910262) (lf 13758980291) (lf 13758980291)) (node (lf 15638241477) (lf 936836692550746144) (lf 15638241477) (lf 15638241477)) (node (lf 3522881) (lf 8191327250706466537534) (lf 3522881) (lf 3522881)))) (node (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 1026943867054456856) (lf 11879702695) (lf 11879702695)) (node (lf 5704933443) (lf 1035944469373550656) (lf 5704933443) (lf 5704933443)) (node (lf 7315693613) (lf 7453205258689818394636) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161207443) (lf 954857684640038923) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 9150503880653881835548) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 8265123246295321624660) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466164312) (lf 7969759136447480545306) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88521223397525) (lf 7516782603) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412161093) (lf 918828889500385324) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738332016672) (lf 101164466110476) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3490073) (lf 7453340383171314171946) (lf 3490073) (lf 3490073))) (node (node (lf 12013887651) (lf 819749693805658136) (lf 12013887651) (lf 12013887651)) (node (lf 100344827885064449117683724) (lf 8412724203990356328502) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131407277777095) (lf 855780695350951984) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539277) (lf 8560289168072744091736) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 548869) (lf 548869)) (node (lf 1417349) (lf 954857684640038936) (lf 1417349) (lf 1417349)) (node (lf 121510062301387) (lf 9150620988537844842550) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407143526567) (lf 1044931879700856880) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552868493) (lf 3539327) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 125351842578456) (lf 16040452267) (lf 16040452267)) (node (lf 1794259) (lf 1035947767908483136) (lf 1794259) (lf 1794259)) (node (lf 15906676941) (lf 6494019602851450667020) (lf 15906676941) (lf 15906676941))) (node (node (lf 46731190542357) (lf 1008900880973791243) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 954848890426392604) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 8412724220483030745172) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303956299961) (lf 7674638252865355120666) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 121506572230797) (lf 1008918473160097799) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042086981) (lf 8486457131592242069548) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 936825697434468364) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375389) (lf 855785096081817648) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3490145) (lf 1597579) (lf 1597579)) (node (lf 162734700625958) (lf 102259413696536) (lf 162734700625958) (lf 162734700625958)) (node (lf 8707854109071898132620) (lf 102262098165818) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7047274597) (lf 909834885995774020) (lf 7047274597) (lf 7047274597))) (node (node (lf 81605370723245044590002182) (lf 9328721944) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879694508) (lf 9150359765465805717532) (lf 11879694508) (lf 11879694508)) (node (lf 117112149942421) (lf 1035940071326974024) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856913457) (lf 7674701295563557027852) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10256632915856606773254) (lf 954863182198259723) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4094124061) (lf 1116978477548830748) (lf 4094124061) (lf 4094124061)) (node (lf 6241869901) (lf 9150612001129799385178) (lf 6241869901) (lf 6241869901)) (node (lf 1711431637323710524) (lf 8191120068630932701216) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 6375596055) (lf 1117009263874179083) (lf 6375596055) (lf 6375596055)) (node (lf 56629748359235) (lf 9150620983040286703660) (lf 56629748359235) (lf 56629748359235)) (node (lf 9445746397716005126304) (lf 1044916486538067988) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195179) (lf 8560289146082511536176) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1220741) (lf 3375473) (lf 1220741) (lf 1220741)) (node (lf 12550758563) (lf 7516717080) (lf 12550758563) (lf 12550758563)) (node (lf 16040730831) (lf 9150566947541339553850) (lf 16040730831) (lf 16040730831)) (node (lf 8121032777) (lf 999913475613114448) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187857) (lf 136348502523928) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 8412553052910864777244) (lf 12550824083) (lf 12550824083)) (node (lf 16577667271) (lf 1117015860944044104) (lf 16577667271) (lf 16577667271)) (node (lf 811059) (lf 7010483405318030360596) (lf 811059) (lf 811059))) (node (node (lf 102815008792731) (lf 1035930175722176523) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015575691422) (lf 8043618180232095678508) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832803997) (lf 96766151008304) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 7674701306558673305632) (lf 3350935) (lf 3350935))) (node (node (lf 53328528777241) (lf 1035953267949748324) (lf 53328528777241) (lf 53328528777241)) (node (lf 57730333745221) (lf 1008906378532094006) (lf 57730333745221) (lf 57730333745221)) (node (lf 107598678076773038304280644) (lf 882790198487318554) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391803) (lf 1044949475108126800) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138699) (lf 3539321) (lf 1138699) (lf 1138699)) (node (lf 15906218125) (lf 1117004865827602456) (lf 15906218125) (lf 15906218125)) (node (lf 101553901350691461298487312) (lf 136347495497792) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 15235375275) (lf 7010456379322219577356) (lf 15235375275) (lf 15235375275))) (node (node (lf 14027202705) (lf 85769423388683) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957911) (lf 1008892084880998428) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769429) (lf 9150566957436944203852) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147447) (lf 8560145016600784257046) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944730714125) (lf 7516717067) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 981879282807144492) (lf 13356277955) (lf 13356277955)) (node (lf 53332690051161) (lf 104465953628222) (lf 53332690051161) (lf 53332690051161)) (node (lf 3293455) (lf 8560081975002093977638) (lf 3293455) (lf 3293455))) (node (node (lf 2886000675) (lf 774704900767711256) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 918834387058524214) (lf 1679437) (lf 1679437)) (node (lf 61029942616103) (lf 101166210940966) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342663) (lf 8191327254005001420868) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3359067) (lf 548883) (lf 548883)) (node (lf 125355869618308) (lf 1035922479140667416) (lf 125355869618308) (lf 125355869618308)) (node (lf 130305886871749) (lf 954865381221597242) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407143297191) (lf 111063023550538) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 6346382602072256233604) (lf 9060614155) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715651750) (lf 136347495825432) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 1035951066443415616) (lf 14698569875) (lf 14698569875)) (node (lf 7584211047) (lf 7969759128750899150860) (lf 7584211047) (lf 7584211047))) (node (node (lf 10537312403) (lf 1035922479140667403) (lf 10537312403) (lf 10537312403)) (node (lf 11584834534455803985946) (lf 8486484144393913319452) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12765561280206010400794) (lf 8486529211176512684116) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 141303956185305) (lf 1044936278955327514) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 990879889489084564) (lf 112159246647372) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125908377182403) (lf 8412697176895033917484) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025113761) (lf 693635715602530324) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490077) (lf 1044936280431722544) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3424613) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1008908577555300376) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 8265060181606887161914) (lf 5436465227) (lf 5436465227)) (node (lf 66527500755017) (lf 1044942874817134660) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433745) (lf 116553869885451) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 7527091322972686172188) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 1008922871206674504) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577312605488510992464) (lf 7453376395475658784780) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 819742003734659206) (lf 1035927976698888203) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 7527091331768779194412) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 8486529217773582450784) (lf 6510321693) (lf 6510321693)) (node (lf 17181802716) (lf 7969786161343779700768) (lf 17181802716) (lf 17181802716))) (node (node (lf 12819112095) (lf 119854284357643) (lf 12819112095) (lf 12819112095)) (node (lf 13893165251) (lf 7527109351664846848054) (lf 13893165251) (lf 13893165251)) (node (lf 6913040483) (lf 792716006916489238) (lf 6913040483) (lf 6913040483)) (node (lf 3375405) (lf 936853188446388286) (lf 3375405) (lf 3375405)))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 11068316686594672508940) (lf 119852807815192) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14966972615) (lf 9150593969139103825978) (lf 14966972615) (lf 14966972615)) (node (lf 15638249700) (lf 1044953869933412440) (lf 15638249700) (lf 15638249700))) (node (node (lf 3288604689) (lf 819740897712504843) (lf 3288604689) (lf 3288604689)) (node (lf 1515669) (lf 85766739329052) (lf 1515669) (lf 1515669)) (node (lf 14967005335) (lf 126451354222664) (lf 14967005335) (lf 14967005335)) (node (lf 2023635) (lf 936849887495585812) (lf 2023635) (lf 2023635))) (node (node (lf 120409073885339) (lf 9060286528) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356162593) (lf 9150422824656682041388) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338079) (lf 765696606900404250) (lf 6510338079) (lf 6510338079)) (node (lf 3547567) (lf 8781505950983259668512) (lf 3547567) (lf 3547567))) (node (node (lf 87045020344130017658339344) (lf 1117018060974129252) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12101532535098593321028) (lf 1116992771199598646) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 130307766132963) (lf 1044919785072951322) (lf 130307766132963) (lf 130307766132963)) (node (lf 3522875) (lf 1071984267011932264) (lf 3522875) (lf 3522875)))) (node (node (node (lf 614411) (lf 3391869) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 1035944469373550616) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322190992) (lf 1026932871938015296) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 129757540335786) (lf 8191048000041778364428) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 3422740499) (lf 837764092583575563) (lf 3422740499) (lf 3422740499)) (node (lf 101717107859607) (lf 1116978477548503068) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865689) (lf 9150593979034708475980) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130791) (lf 7674566195271317061658) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537319477261) (lf 116553870278667) (lf 33537319477261) (lf 33537319477261)) (node (lf 13624729795) (lf 94565516771372) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 666609719791747084) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227925) (lf 8191246172719034187814) (lf 3227925) (lf 3227925))) (node (node (lf 1368227) (lf 85766739034136) (lf 1368227) (lf 1368227)) (node (lf 59928551710789) (lf 8486457137089800208438) (lf 59928551710789) (lf 59928551710789)) (node (lf 108203214782563847118798918) (lf 936839991085629478) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490121) (lf 8781560015069509140550) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 100059853537304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 1035930175722225722) (lf 114912724033677) (lf 114912724033677)) (node (lf 8781695141208057757862) (lf 127555697967208) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7527046286980775231620) (lf 100064618266648) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446959) (lf 774704902646890524) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400632900) (lf 125351842578496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7449927727) (lf 7969786150348663422988) (lf 7449927727) (lf 7449927727))) (node (node (lf 117108525670533) (lf 1116987274648551468) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911211163) (lf 8486511165991677591580) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 9150621005030519259220) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315186392) (lf 8191291202118238208026) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 2214846491) (lf 1008922873824018516) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 8412724198492798189612) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709890896033) (lf 101165002981396) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244321) (lf 8560145030894435418160) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630683653) (lf 3359079) (lf 4630683653) (lf 4630683653)) (node (lf 102816082665643) (lf 1116994970222805016) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 8043735281518988918842) (lf 5302214727) (lf 5302214727)) (node (lf 62129454227529) (lf 972886380290703430) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1695883) (lf 123154362794008) (lf 1695883) (lf 1695883)) (node (lf 1499315) (lf 8412535038512355262492) (lf 1499315) (lf 1499315)) (node (lf 990909030104334484) (lf 1117009263874179144) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13577312604388730732592) (lf 8781559983183671934988) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 48930482233365) (lf 102258876825611) (lf 48930482233365) (lf 48930482233365)) (node (lf 4228341815) (lf 8412535047308448284716) (lf 4228341815) (lf 4228341815)) (node (lf 15101305051) (lf 9150621011627589025888) (lf 15101305051) (lf 15101305051)) (node (lf 210014640521278) (lf 882806692772347936) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14966579355) (lf 1026943867054456843) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 8412553067204515938358) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789635) (lf 891795198718820374) (lf 15369789635) (lf 15369789635)) (node (lf 3506477) (lf 909834889216999492) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1237127) (lf 3391859) (lf 1237127) (lf 1237127)) (node (lf 11068532865973856059404) (lf 7516782616) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 53331750412361) (lf 1116994970223247418) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040960227) (lf 7010429357724455305228) (lf 16040960227) (lf 16040960227))) (node (node (lf 10805715085) (lf 954848888546885643) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 1008892084880932892) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568621060294) (lf 8265096220299510841420) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1728691) (lf 6272586621870053474326) (lf 1728691) (lf 1728691))) (node (node (lf 6862900449933387776138) (lf 116553870213131) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11806208975238779502624) (lf 981879282807078956) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 123710025195727) (lf 101165808132128) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244301) (lf 8560226086891635212320) (lf 3244301) (lf 3244301))) (node (node (lf 123705863938193) (lf 126451354222603) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410416455883) (lf 1008906378532159542) (lf 120410416455883) (lf 120410416455883)) (node (lf 15369789637) (lf 855771899257929760) (lf 15369789637) (lf 15369789637)) (node (lf 3440961) (lf 8560181067388035842110) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1663115) (lf 3506557) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 1026940568519524376) (lf 4228243495) (lf 4228243495)) (node (lf 123159329734800) (lf 981901273039798336) (lf 123159329734800) (lf 123159329734800)) (node (lf 7584194637) (lf 6493974566855176880140) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161191059) (lf 94562832187403) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 8412634117704157593628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426767385) (lf 1035940071998275660) (lf 66526426767385) (lf 66526426767385)) (node (lf 16577781943) (lf 7010528444612839030810) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280076) (lf 126453166161992) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235375299) (lf 8265060173910305767468) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738600517712) (lf 747674513084563468) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277079) (lf 828759099868315690) (lf 3277079) (lf 3277079))) (node (node (lf 11476983971) (lf 1035913683047514136) (lf 11476983971) (lf 11476983971)) (node (lf 51132458639373) (lf 8486484158687564480566) (lf 51132458639373) (lf 51132458639373)) (node (lf 128108608643271) (lf 891806193835098154) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440973) (lf 8191291228506517274698) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335431) (lf 3342687) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 1008906378532012056) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 981886979388538938) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908841) (lf 936853185225162814) (lf 1908841) (lf 1908841))) (node (node (lf 90119) (lf 102258473893899) (lf 90119) (lf 90119)) (node (lf 4362477585) (lf 8264916049926136627228) (lf 4362477585) (lf 4362477585)) (node (lf 102762974726248130400518164) (lf 136347495825472) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 131407076245678) (lf 909828289194442764) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1237015) (lf 100064618348598) (lf 1237015) (lf 1237015)) (node (lf 104466155389082) (lf 1026906484464451612) (lf 104466155389082) (lf 104466155389082)) (node (lf 990912328639266970) (lf 1008926170815397978) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1153058409375531192) (lf 8781650062872800903194) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 2080595991) (lf 1035944469373550603) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276495052932) (lf 8486529189186280128556) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 141302345375905) (lf 909808497716707348) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408169) (lf 7969930285327948841008) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221568645) (lf 3539303) (lf 13221568645) (lf 13221568645)) (node (lf 12550774955) (lf 119852807749656) (lf 12550774955) (lf 12550774955)) (node (lf 7449862223) (lf 9150539925943575281722) (lf 7449862223) (lf 7449862223)) (node (lf 7047258185) (lf 936859782294929482) (lf 7047258185) (lf 7047258185))) (node (node (lf 1433759) (lf 126452897726488) (lf 1433759) (lf 1433759)) (node (lf 12550856883) (lf 7527109337371195686940) (lf 12550856883) (lf 12550856883)) (node (lf 14564352151) (lf 119854284357704) (lf 14564352151) (lf 14564352151)) (node (lf 974947) (lf 8781587004781436207116) (lf 974947) (lf 974947))) (node (node (lf 50031738724379) (lf 981886979388424203) (lf 50031738724379) (lf 50031738724379)) (node (lf 860289795624386718) (lf 837764092986343468) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101305045) (lf 1117018059967430756) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 972878685319921696) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140627843104918) (lf 123152819290123) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874311) (lf 100060390490166) (lf 57729796874311) (lf 57729796874311)) (node (lf 15504007331) (lf 1071939183813967894) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 1044943977549987910) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79174032212100) (lf 3424633) (lf 79174032212100) (lf 79174032212100)) (node (lf 11611234445) (lf 1008918473160097816) (lf 11611234445) (lf 11611234445)) (node (lf 62127843418129) (lf 123151745351744) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906463915) (lf 6125012663782550487052) (lf 15906463915) (lf 15906463915))) (node (node (lf 11879456905) (lf 1008892084880637963) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 1116978477548437532) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568620961942) (lf 9150539935839179931724) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 958549) (lf 8560009908611962896406) (lf 958549) (lf 958549))) (node (node (lf 8043618172539877081226) (lf 123151745286155) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294659) (lf 94565516705836) (lf 4765294659) (lf 4765294659)) (node (lf 14967070927) (lf 101166881873968) (lf 14967070927) (lf 14967070927)) (node (lf 3162383) (lf 8781695102167609573408) (lf 3162383) (lf 3162383))) (node (node (lf 1008894837821505680) (lf 1117019160754192486) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14698520779) (lf 1116992771199664182) (lf 14698520779) (lf 14698520779)) (node (lf 15906676933) (lf 972865489569775648) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 8560262132181328658494) (lf 3547567) (lf 3547567)))) (node (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 1035951066443415576) (lf 12819243183) (lf 12819243183)) (node (lf 1745107) (lf 116555749425216) (lf 1745107) (lf 1745107)) (node (lf 7315497005) (lf 7969714092754625363980) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013756563) (lf 981879282806915079) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 8043735265026314502172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930389) (lf 8412697198885266473044) (lf 136904298930389) (lf 136904298930389)) (node (lf 1693419988264583272) (lf 8191120065332397817882) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88521223397517) (lf 9329049672) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505183301) (lf 9150503889449974857772) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944727638820388896) (lf 855760904141651980) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522841) (lf 8191210146121038413866) (lf 3522841) (lf 3522841))) (node (node (lf 15235113123) (lf 837764092583575576) (lf 15235113123) (lf 15235113123)) (node (lf 100344827939109294114947084) (lf 8486511180285328752694) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407277777063) (lf 882802293115224112) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178833) (lf 8781695132953935151192) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p37875 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ecc1998bc4a2ef03a40988120a2eb03cc0175173835a03128b8c1ef041d45be60c833717991d963159094814f1d94053405d8072015402e516d807a418a030c03d00c145ae01c8060a21b4434040516995520cd455d4065807e01928b3c8530fbe1f741ad51658db60d0a3f8c86b0fe1458e03a827b018945760d0806b22b9458616b891ca2bf02c406182a88fcb21fc3994763814e1d8c42c87e50bd60eb28aec0ed05ae1d0a8adc0b105551da63b480a6a2b312b42805157815a02fc154475f8ebe029a8aac119096d215e43888570d9543a605f80b921d1454e05680bf0555454619b89368f27004405387930e7d1eae40e87aaa29f030c23a47e78fa21f9a886d10d014d1d863b080a68fff029c23287ff0ebd4536401835a84630c24118512f80b244ba8a5c1b5229309fc1a2514780da08c28a2d12b2287089c3d18862a2571b6c895514186520a641ad50ada15a1e8289fc32306660d4a89ec87f0f8f21c43e3513b8eea1e5a89cc8410f5144de144834481bf015406f475b8f5620743ad513581b2098c152511180e2036413191109007217c3eb47478e8e200a899c6ff22631c9c42e887110dd1e8e42787a2a20702b405c91028e031b6c23d84ef0a4a1c023a6c74d101544be13e90e8a25b11dc2bc512b8dc61bfa894c87f102321c440850df85420d4a3e2d1210f8a21f486f50cfa19e409a42fc86110bd1d9e3b380a6a24f0414168480590e2201206fc0df2205449627c84b2a18b0d4c86287c4869306d41a451238c4640da890c2b1066e0c3288fc029002e083a88ec4470189446e2298562a1e3015c0dc90f08f4f08cc05387930f4d446601e80628f3721643cd4123809e048a02ec0d500b91d0e0278742a22f21f43e251158076418a3aac86b0ea9444e43d8736a0771b6c86b887b8e4e40ec43d51118086023a887c86b0f4d44363af88690ea51d1e05387470ed1442e3b180a6a21321643f2510786c20eb2882c03d20ad440e01d805ca20301dc87fc441018943f687e80a6a1f743ec053477590b21dd287ec77510b21d8a87dc76520fe04823a1c0a70ec61d0c3ba81268ee321a43b850f9809e43e2876c8410f051e0643587808f2721ac3b041cf819e073c05390ed0f25056e039815aa1f303b487bc0a70ec61d0c3ba81228f3b03c409747778eee21043ce50f5839e0424879c7950edb21ac3b650f185d604ba877c0d90551057e03980f902bd43b6434875ea1d7016414490e983de0872873c059051207bc10f484d8d621d2e3a5884ca1cb00fc02f502580e6057a1a1c6e320490d061a180bf0681438e06083448f871514258474f8e9e1f0a0fdc4fb0e3507e60fc81fb0db11c0624c880b0e021d363a68864a1c314bc0e38578a1bf1f4c1aa50dd810a10aa86dc6e50c5e1bf286cc13f02e91d4642d875110f6435e3718736a14342843e2474990be1d243eb8352a1ab0a441a950d3856e0b42868c6f306061c6a867c6c10e6d4336413874d21971f6c1aa50c9839a2832863d071005d43163a887d2a1871f4c860c75110f642e285fc2a1174142f60f88043041d42ee23f84fb216942e63758736a16f11fc2a390b5823212ca859c7d30f7721f43dd50b18aee42be4028871104542b63a487d6a1571b6c38050a98a761cba403c861100d203e407887d0f0d429e07f86d88efb1d343be50a5902e20a43e650a390fa203a850c87d10b5427e2a4808503ae064284ec2850491426e2a286870722108284cc4ff0e761c5a84bc6830a760f7c21050958e661abc43d887d108d11de42f8861104911b623680b108ed424e375833505b9424600b802b0735423e0f981f10641018e02a8062a0a30dbc828508d8bee1b62845d08b211a188431a8cf8a11b33ec3118cf6a11733d4679862919e142268448e45077e38da38fc73b0e3d42268418e49078238d2843c73b0ca9421605680b10ac5420e1e483bd1c75420602d86f5076941fe4208776a0fb016c224907b876a18062fb86010db141e605b80bd005d41de33a90758dba1734839c727105e2184439507183e607d436c44d98dea136402d8449076941be3788716a0db1504213506b8d9a1b4c26d50698dde1c72833c2cd0db141962a6857aa0c7037482b506181e2047282fc5410855078e05580b903bd07760f180ad03b94176345872ea0b7163c2228474a0b3195432786ef0db1018602a80df00c1415e02a8060a0ab038c15547ff90d21ffa829c2810d3d414603b844907c9137e26f86cf09b1413e2cf85970e5d41362c685830e5d412e26d84d90dea412a823c07706d2411a825c4432093016c1b383b480bf0154070805ea08f101422083e4a08b12242459040a0871c9c1a9886f10e21f52820c20d040a00ba81fc5490e5d40f62848727101e40ee43e886ca07307dc12450378db61bfc2e4903590ba20b6438882ca067149c33f903184a240be39387b5109e21d2816c68b2057150439750298dae045416850278a46142a812c6ff0e6a408e42d902190fa21ea80fc10102b1407636986cf0c32184c145821ca0371b6c3738700a0334064191832b1595406656e83271831405e63f832917114056195832d16bd404e56e8329154940462418485005d403e33c829d0d6d4036158833120170c8c18550098cee14b41fc5007853a19e41285005842a089a37ec6db0df9400e22d846119dd) (ReplayFast.packedGroup 6 0x427c0c8898d010619fc487525d865e0c7292bd273133e139c0829257020a49bc939899f09ce49e493289ad00de01a42bb854b24ba21743c487c70fbe201424c86c924fe1c8c1ff898d250314ec1ef8518a4ff01ac034806d02f20c44471894724fb14f493a525da4e649744cf527b8f1e21ca93cd265090e26b2939d2730232238c93bc1c7118149d60a7851aa4e749bc37188c109ea15fc23b90aaa4e30464471526f92ea49b623089d6a4d726b4934c54d0a19499e035806f08f2120428789aca4cb01ac037920f08f6498e4099261900e126292fd0ab020a1b8c446806710ba216c402902109321cdc23c832f0a3e0c7407a82c507c600ba92ec4e724b71b8c8555259850a0d1292bc823104a201442f84990d8242aa92ac2a10d6d494e22e92518cee0ffa927c5b5011a1ca411f866f1cc20f741058203029600ba926c3790b8d492e08b84b6a49316e42db802ea42b14bc90a524788aa15da922c4e70932125c08283792487065421581c108aa15fa920c4810a31483e292920ea47f200c1aa523d83ae07540625233a4661bfa91dc29d04a948e687c898ca46f1a0439752358ce61cba919c64112e948be035806f0a4214dc29f922ea46301ac03785470a7a48be4d6920f133d48b61978354a457445c3c35229847e19aa913c3df1359489629d898d2447485c4eb5221902e143a90fc23f0635487611f921b85720c6a90bc06f00d2485a90cc6831319485e22e83fea42b01ac034832b039605da909c85f2155484615883370625483e23d850e86930a1418b8348a41b01c406b80c4a41714ec28f41df81ca077a904c033009e032490388450ee21d4a903c16900f948162dd8668a407150c0ca4eaf9d6e17ac75752018a6e15040ac8017012147fe01c80908abf157c2438518a3fb06cc07c8156a3f71a2c21451f98a26407a2d4c0b10b7646622d1c5a90e56168a8fbc1b3025d04860d282d7024147d624385370aaa14628f9c0f3035605f40ab51f1841e0aec1684081819a00d41fa8080a3731a048dc415b82ae056c0808518a3df166439751ed835e07828c8c0e705513fde2e191909fd73fdc219843d1fd53fde7fb84311fd9182e302860b0db147ae0388192a3d3151c397437186e60dc436c51e7a09e07728f2d0090735478e22183b4a3c311fc25851df81c60a928dad1b50ead477607382aaa3b706ec09751d98d0619ba8ebd0b306a5475600a9056a3a716d42f0517380ae45ca8e8c0bf03b1473e13f9054a39b030c23741df8b1e077a8e5c5450e5d47261a391c7857e0c828e2c27f0555470e34f91c18b7619ba3cac1d100fe1d543ca51bfa0120e7a8dec5310e4d46ee2299198a37316d433751b78b7618628dac775024546ce1fa807ea363151425951af8e2a0c128d6c2c90db146ae2ee91a98e2a19528d3c0af015a0d12133c2670e5d469688b886ca347178c32951a186ce0e6a8cfc02d073941c6838820ea33b15bc0e8913ba276048a8cdc1230ee21daa8ccc28d0d3d465e15c8320a317114482451778fba1c9a8aec1af03b1443633a87f4a20f0a341a250f98d061cba844c687207d41f62ee839ea0f71d5c3b78108a02b0d9c1cf50138e4e1f741aa500986da0dac36c5007851a0d1a43ec48d0a3d21e601d905690ef21cc413857690eb039423748718312462a17fc6f905f10bde17b86d105fd068e0d190f890df01a4886486b80b641ea26cc4d909b521a61b7907c846301b4118486184ee457242cc439220d213e30f9088908b06648bb45cb8dba172a0a0c06b028102060348080846701b4119414380d6050a03ec06900f90f4e03783d28757014c1d543ad80a60eb210bc051042d049e0278126824b013c0924121809e048203fc06900fd210e22e900889371b7c24d449f8dbe127a24ec6df0939126636f8498846b01b411a43d580de0f5237fc6db0dfd1c0e36d8702892f1b7c24b4841a02a404a41cc329200d173636e85cc8b8f1b742e345c98dba1722417c86110711fae43087ea8f7f21843df47a190c21e823bdc8610ef520a6430882e8feb21c443747df90e21fd23d8c8710f611e2643887888e8321643a0476f90b21dba3afc8690ebd1f763ef87dc8f9f1f7c3e747b98fbe1ee23d2c7df0f491e463ef87908eff1f7c3bf48279052209a40bc829102d202e414880a8ff720a43fd47ef90521fba3c7c8290f1d20ee427883a8ff3213c3fc47ed909e1fb2418c84f10611b2e43e86ca906f21f441b47d18fa2211240fc7d1103d207640e88429037210440d473f90d61cfa3f0c86b0fc11c9e43c872690e721dc393486f90de1c9a436c86d0e4d215643a87268e8b21cc39346cb90aa1b2a008c74500211d063a080108e7f1cfc00850bb8a8e42ea0fdc6f103f5427603a909ca0b7039482d43e580ee0f9204bc071012d024e0388092843b016410e422180b2088210fc059043d088e02c8222849301d4124503980ea40e21dac05b076904be02b812e812301c4048408f80e2023a04ac0710129407e039901e82b301cc0ac415780e6055a0aec07302b946560709104a0c700fc8315193835a1e7602b879ca3231704017518f882e11c23dac84f0f69463620d904ea317035c0ec518980ae06b409751878bba0e728c2c59b03b9460e2ca91818b3a1cba8bfc56322fb121c28f51398d0a09a23c1d1390f0545ee0728470a2f3)) (q (ReplayFast.packedGroup 6 0x25d4919899f247226ec272806f1d66263422c846d1fe93ab64ba9233133e48e44dd92af09ca0fec037806d1d5a0df44c68f831f0247ec12e8f9d12ca0a844eb4f8392ea48cc4cf83fb247226ec27292af1d5a0e044e2868124da0df44c680691f0610ac220896508ea03940ca8e7f0396238a7c1c40b00da097c7c14ead92ea48cc4cf92391376139403780691fc23ab44eb84611fc64ad6205846ca55f25d4919899f247226ec29586df121e4abc4e2867d12ca275c194829d08c218dc959c85525631d2c35b52af92ea48e44dd890f0d0216d495892af0bc14ac6034806d0c3e275c230867905361adc12987b110914abe4ba9233133e48e44dd84e500d2012c9578eb3082210149368eb89d6701bc0348eb3082e49b47fa52af92ea48cc4cf9239137613940378069131a0e6c22c83691d663fd4956c0db01254aae022841106d20e6a954c7110e5d48e64ba9233133e0fec1fe89dd0e7648e439752a7901621ca91cc9752466267c1fd806f00d648e490789ad07fa277439d86830aaa47d42d085a5088245ea952d29b10a94a8e298898d0d064a861fe89dd24871cec397523987fa277439d9233133e0fec36f92430a6248e2921c81707fa277439d872f0ce61a144399231a536243a917c381246e271224ec4ed11810fee29083fb137648bc2a085370a86204c4c689ad11c6201c1be847b24d612721fdc52100d601bc03484e52486483c91889ad11c614ec4c6845906fa0fec3fb8807093e49ae08388c0a48714840378069102a1fe492189ad0a76263422c837d07f5490e408882309ca14842a6926d0aed48ce035806f00d2488c4d6892f0a42151429f898d1376116493488150ff24a3c1ff52258a9a148c2bc52238a721204259484387be47d21fec3fd10ba48ca2acc14f232d0ff640887df24462714035806f13ae19d41fe8521245e26ec912926a87fb488c4e289d70c6a19d43ef882d0ab21b8c37d806f00d20ff44dd9243133e11fc25b84b306f2138c42185c70dfa26342d688630d061d2c4ba864b08c21abc34686690822101475e5243a446271431a867510221f7c2ac86e30db601ac037852b09ce483c3fa92170dfa26b494d898d10ca0f7c4878683104e49141bc90972486115447185770afe152c0b592790a314916402882d0b8e1b1424b43fda44627144eb86750fbe15640378069248a26341fe899f24ff14c41c3840087fb1f7c037806908fe12dc1bc83fd249f116c4ba52458ab249144cf912588fe4492922c81100d601bc90789ad07be01bc408806b241e47d44d652238ab248cc42e885b0f621f1c4089021244626ec9178681248a263492792a1135a121c93f52a180d601bc907850f133e11e494b524f8d0248bc927872ea507120425b524f8e4a01ac036896513ae4a0c487924f128e4a7e199830ea49f2234033806b00d201b4927823f11c646e42949226a5071c84392806900da48ea922d23310ba1a044089223137648bc3e38559248a1c9429385350a6226b4471899f09024a0c2598947029e1cbc2ce818ea48b48cc42f86db251e4a743a25223a466217440887df0ab2499c4cf9245131a4a3c2959222a48b491494ed29b0412243a921c08d24854a6e1948964a48b48cc42e88110ab21f7c933899f0a561b6c3fa9245121e4a6633c89d6a48b01bc919885d102201ac2ac87df24ce267c90789ad0a7614ac3408865104e20143e3878900da4a6c471808d253249144a386c906214a6e295806b00d249dc0bb52998a7602340a78192a4ff14ec37185b507be146493f8668a4cf01ac03780692532499c93489ad0a7212dc1bc839112ea263422c83faa5331484291852d135a26342409297872212da94ac6f909c14a4e37c82faa52311fc25a528f8cee275a943c643225549fe346854b0e65497e19a82dea4af1b4c2f0804b06d60e6a497c47f096515662ac872524ae26b492f899f0a66238c93f892f091e1234943885d24b54a1e44680670f8e4a0c4a3814f008e423c017492f8ab2497c4cf853311c6495c4d685210e4a4a1c42e885b0f8e40849418947029e24bc28d854b21ad4a1e92d927fa4be4a1c4cf525fa4ae26b424085590a421b8c08c88e30a6a263492f86ff2156138c258839112ea18ec4e2525f91c621742ac872500d20414035878902e625940e288c0a4af1564294852524fd1566082806b00d21564391925702f2497a92bc78b10be48ce371923313ad15662ac9257251b238c1958964a50f13bc46045598ab226b408286db00d601bc034886d10e6428c3c7920f02f249fa92fc8e324af15644d681050232267c46084ef24c91566243855924ae26ec29b81050dc64a1c946894712ca0cac471814f0232045428d899f1182152c277925ea51b0c8c4b2528b85724a2611f8320a50f1b6c439878f0a6e1b6c035806910da05e488b88e32506251c497814f2076152c28d527f91c649ce08c899e8ab3121c92b89bb0a6e04142ac851913ae19dc93945598dc6152c2ac887f0e6e4a1c93f8946a50f152c371855910fe1cdc19787330d1a0ae418e851506364a1c11f890ea50f19cc33e89c5250b16d4334527387be2632497c32f029e0c7415f892f066a25922acc5570ab21c8c29b806b00d21e243e3817911c64a0c4a3814f24e54a0e035806d061e49fe1998964a4e7223403382b9063a0c8414280c5247a) (q (ReplayFast.packedGroup 6 0xb82933c48724e942d62a184f908fe42d2932c04b237d3ab67568304a49f0ca414e9042a4731ac4919c74b10c53ab61a082b91d5a1bc41a081af03c21cec0ec85430e5e13f4190814f029646241a380c3051a48cc26e86d3091248de338868307c948ce37881e109fa1cec0ec85430e2e48cc2d084cd0db217dc1b983b4a467078439d81d90a8648c6397868308e10b8602d84de85b70b6c36182e08eb709343ad47ad8fa21eb23adc07d0eb6451a917c27f068d489e4138872a43301d414280c4a3c31a0c33550fd88364ab287bc0ff20493fd602790f69fc3012c0174f838b7a354e37b86d8893b112424e4125833243f409249dd865e275e117831a938b13e41cd42ad81b2024a153c2ad015e0a9a4ddc549011a06524d6c68f0c5a1ac24cfd0210e652636560832b181d25d62d785c8906f17c441b882a92cb15e44a3c8271109238e403888091831cec29f872e87fb14fc25843fb890e146a1d1c0f302ad0d5e4a383fb074625943c7806906ae238c035817702f20ff493b89ba87fb0d5c47183fd13ba13fc935899e87f725947c1899f0dbe0fec4a3887287f73e0c4cf83a307fa27741fd872312ca0d5c471806b00d22304935817891830d5c47192770f161dec271835711c62304083813a92cb0d5c47183fd13ba14cc297899f137613fc1d1494786ae4a32487c54324850d5e1d18357135a243c4dd854d09c6148c037806b24d22044411926f0aed243e1fe84fd13b90fee27e89ba86af0ff44ee806b00d214f41ab89d707f61cbc39d89bb12ca243c4e286dd0cea0e8c387898d128e053c7c1899f0a56354c738863712e93e0e1fe89dd09f60e8a4c6c3fd13ba01ac036832306660c3c3e787270a5613ec4cf490f8a7a0fec397896513ae0d5c034806d253a26344878679053a09543d988070b6a0e8c1fe89dd0e7626ec08284e30e1e17841bc84ad1fc2267a4c6d29d07fa277429e83fb0e5e1cec4dd8357020a3fd44a3814f1f0614b4295898d133e023424083910322146c82d842a9feb0ff44ee89650e7626ec035806d06660c3c3e488070b6a0e8c271870f09f617844cf83791fc314ac24f4f83829e0ff44ee853d07f61cbc39d89bb06ae01ac034806d1aa63e0611f8e609d5b06bc446c285068d0fee7c0868507f521f624084b087f70d5c29e888d00ce243c1fd8325128e043c08a814f05720c840f8865f10fa00ba1fdc6dd0ce60d5c341898d1d5a1ee41fd87269d5b243c339806900da095a1fdc53124e50d5e1fe89dd06ae0fec4dd852b133e0ffe27d922287f70d5c29e83fd13ba1cec77c872f133e14c490c435793ae14f4035806d07fe1cbc1fd8965032606540a781c1128e0c8c199830f0f8e1f54150835687ff3ab41ff4ef989fe488a1ffc67300de01a4341898d249e0ffa756c6730ff21a044e286850dba4a9448743fb8a7a0ff44ee806b00da1cec4dd89651d5a243c046898d0cee485c3f9911707f6053c4a38eb986464a7a756c3fd13ba259439d89bb00d201b433c929b053a09543d787b70f72428c3fd87270dba1b7c4e29267133d354e29e818307f701ac037806d07f60f7c341851f0a3a3be43698669050e114c34f43fb93ae1594035806f00d2263433b845d07fe1fec1fd88731aa6354422080db08e50fee918896506464a2c4a343a387fa27744ba8ead020a0fec39d89bb0746267c29584e524f23ae44118805093e0e044e285b50de2419a75cc3fd13ba0fec39d89bb0746267c2958ead020a25d42729265135a275c230927912ca1cac034857f0aee072c2a588e30a3614640c186f11d72135c220849d86de0ed21d1c3fb0e560e8c8f043fb9d5a04144ba806b00de01a424e89bb1f0614841fd899f0a8a151c29c898d11c626b422c9269102a20643fc879107fe1c8c0bc4f8387460ff44ee8f83121e3f844cf84b10d9e1c5c39786890c9d3f8624e89bb1f06243c1d1897509ca1cbc3458689131a11b44e289d706fe116c7f14f8387463e0c8f0899e9f074a6c24e89bb1d5a04144ba9299245e3e0a7c0c68113891ff6378871a893b1ff4487929b09393ace344872e8ffb25d43fe8e7f8d0a1cba24ec9750ffa0e8c75681051cfe27148f0899f0cfa1b749518381254e127424f4e7f92ea48dc3fec53f07f6267a1d1cead07fa27741d187fd121e1a2c759899f095e490c4dd83a31d66267c1c889c50ffa243c1bc8ead12ea01ac034896513ae18dc2308f8120ee14bc471808d118207342798e7f1d7239b40d580e503c13e0619592709d670e8c3fe890f0d163ab408289751f0226ec29584e524ca489c7594f8187f64a823fecead07461ff44cf929925363e027cec40f0e5d3e061bc8975093a25d4756810507f63e0c4dd86df25463e027c1c6df0a5613947c0d2a7093d1ff61fe89dd095e0e447ce89c50dba19f408c88e321f21cec4dd89650a5e49ec90a43a39d5a26341d187fd0a6a49c23fecead131a0e8c94784af06f201bc03484010ffa1e447c0890f0d0a3e0a7c0c10500d601a47c08f9d865a49c27c1c72f07fa277439d89bb12ca48549384f8182f249c21d1c98d1d5a01241bc810512ea01bc034899f073614c41b483a3251e10021d1c06b00de1fdc3f988072146127c90784e5135a47d44dd43998732006c1d14ead9d5a25d4919899f247226ec27280691f024aac4eb84611d7210142364f819d5a) (ReplayFast.packedGroup 6 0x15949bd537d877638a29bdc2cf017a02ac02a8763268311d470850db918e42ac86d87030dc222fc30f863b26814db636986cd09b94d8e00e8013207e04729aec5eb0d3e392a9a7c5af0b8d186e37a935c8c2f186c3668616a68b1514497507d8042004c83e53398bba098c10752978bb21cba4d0c47f0a8a4a5a4c7c6e30e6523961ef8668824b0b5c13b81248ec71ddc3b184f109e6231a447c5150ac51d8e02d846300aa02e4055876303c2376a3b1c77700b6118c02a8e370a02015c6db846126c604c40e38d9d0232239223ec68b011a10aa231c45708c611843bb83bd077e0edc4f0870310ba216c43288052042209c4c789a10a56127c24b85790d8211f43b1813111851d8e447805900ae01540268dad0e6e1ccc0cd82770ec5263e99c8461077e0ef422c898f26c611fc3bb89e10e06219441390e111ca15148aa83910ca94ce63bb83bf077a0edc05c80ab00aa393c9b98e2f22b2369c9b1813103c24dc2998c33321ad400605c801d207e05626c7cdc11b2235bc0b28d8e9b8340046ba81671b8140060b481631ae5247e05c80ab03c24d5a410c8891fe91dde05c80ab00aa40043bb88210e2a247c99c81e126620edc70584ad26ae4d8a998c71526614ce699880550042004c1db907d1c15247e05c80ab03c21ddc410871500aa4d146ea48218eee138c800936d09f64ce448f937b12e24d144b69375104240849a790b8a6f702e405581e126e24dcc0989377059e4de602d80551c1a0efc70b537780b601549bb491f817202ac0f08923123e4dc29bbcda7077e36729bac52b0af14dce02d805700aa36f41df8db6a6e3016c02a8de3077e376a9b7c67d0b994db6800936311494dae02a8e0aa6d3016c02a93679b3a0edc6cd535780aa4d5a9b2c52322254d6601080130bb20e7a3bbc77726b201547265363916e118446153398de60c0c99c4777a00202e4055805b00ae01540f087771b6e36ac1de93448eef400405c80ab00aa07843bb88b70aea4d646f04777817202ac0f080550eee04cc09a82cf1b214d86150835aa6b74d849ae935aa6c322dc452935d09ca22b29afcdaf026636529aec05b00ae11fc26e535ba6b613b42748970a6b7265c279896ca00340041709359817a02e402d80570ac61bc424384dc8eef02e405581e10eee015c02a93379c2604d46d85001a66e40029abc7771b2e015c02a9355826236c23bbc0551ba9049e10b8777024d238681f88e0a6a336e40988da0a66f02f405c856309f63dd499b87150e264cbc9a893538a7643e29a8c02100260e6c02d80551bba392471a8e2907764d1299bc0bd015611d499b500180aa02f405584751c8d3dd605c80ab03c13dbe7f88f731ede17947ba4ff1a0023fc42f38ff2a00317a42f59000a69f0cd44a7534d866a42e49a5c35326931f7444353478a7a053c0c7491f9256073448f534592e222940e6894ea6870b5c7a65341a66a22ea99fcdd1044a374a99ec0bb01560aaa99dc53d0e5d4ce602c8057056e0bf299bc0551c214cd602d8059266716cc30c533180b60154706532f817a02ac23a50ed857e0c723d5c53d03291e161af83b9075500fe01f80628eb341e41da451388a20ed2135c0c101620782118c36907c905062899024800b07e410e40038612093400281410006003413540058f0a43b43d587590462001403e475b811e40fc049426b84d61d6a3b3c04f034e1d9a996c0d702fe023a995c48906ee1b62994c273042d4c9e29d83d70abd4b7e96f8698a64b0734991d23f0e054c860c8920301e6409298fc85d105a171a407c80f02ed4c7623f931b8df21b6298ac67b26294c6601d8062a62f121c28c849d09c14c561bf863b0b8d4c4e0d79218a62319d429584e50c6e4c3e1c09244a61b212435b530b8e5a06440c7804101254c261ef8428a60f1be426b53058a46153428453038d16023413453018cfa0ca414c8258a38301dc03a91c0a5ff20a442552fd8b5a40da751cf7b1d4609347c752fb88b61aba97cc07700e614f428e52f7816e02a423a52f5816a009410e52f38dae0b423fec4fd0ff94bc681087349017202c24b52ef8a92109a976c69f0ce14bae3468734a5d31fd4973c85d0e054b9639387cf22414b8e038807522714b8603880730a8e04640c951258a7e449296fc81d0ecd4b7603b80752371475605491d486871b6c19b8342a2631b6c89892db8c861bfa96cc74510be496a96bc47b09314b5603b80730a724b4e240851e9d8701dc00a8075004a3b0a968c6390b914b3e2fa86d8a59b21543a586ae909b213442a52cb90aa20c42e352c984d24b1e05a80a905554b1616f92c30dfd21ee43d87349ddb21543a586b29d8746e41074e579cae3b0a763c6e72589395e72b8ec702ce39ea761cec31dd94b1616f90ab25871d3c43352c1827e469418652bf88ea109a95ec54d0a154aee03b807322f94ae601180b3025d4ade3a58854a4c349843a252a7a54e125a761cec302d2399a72bc16302ca395a957c28303ee087a952c27d25354a8e0228092a543113c435529f83fa07fc36c529d9022208c2bc529b83de087a94cc53b07f54a3e0da831702ad4a363748734a4f3038c93bc1af01893e762a08f9ca4eb110c238527384f6096c938c1f1049149be0158f8320220472936c67512e949ae31a85cd206a1bfa269c48909a60dcc36c42e180ae)))) (q (q (ReplayFast.packedGroup 6 0x38d41e18e24a337015402d80571b6e04cc6ed81631121267e02a805b00ae36dc09984e3020a22b42a3892e8137015402d80571b6e03a404d8dc9033e466c4cf409b8066015402d80571b6e03a402c8ded017602e400e8159204a0584085876b0ede1dc43ab81210246387404d8199062e01f46ed8df7049609348ef8e00934b138c02d80572446137c2a585550eee265e4cb84f11349267e01981670215230e01080130a7e267a3cac8a908b6230a1b1c1690f29003e05e80ab001e11d41b151818a0238f62a28d9d88fe12da1b1c36300b601546ce8da99c1a382c1db8e109b3b0d8c9c14d8780b60154437cdd91bba0edc6ed475d80b6015416ac1651c4a38d41e28e3a82cb4df471783b71c91003e1b18da9001e02ec05c805b00ae0154026856526fe059416a938b0eba38946ed8db71b3a166c8c081a71c6a21c42198d8300d200d406683f520aa3804136846710de1aa41268e3d0cb637da3aed38b00aa1d746ec859b23024df427e8da51c5d1d7602a875d0b360eec6f187150b324e2c16cc72f0a960b623aec35f076e10f405e80bb017201540269369271237740d388711b0e4154701875d0fce0eb42f1935c8ebb01a413680cb0ed10b560b283631b52016c02a8e0d1c1637541db859b1c2105969bf83631b52003c02d8055033a0b547068e0b087a0edc1af8e110b2638640b2938d1af905963ae80bd01560154026801d00d2032401a876904ee09cc2388e091bea0f9c03f816102ca4a3e9478dc49c33015402d8e0d087a02f405d87e7075a178c2f5869f1c314e362cc872f017a02ac20d8470a70b016c02c86f50c310b566d48363001e152c0e0938b270a1ca42d3868305a94e2e00e80130b2614fc2a1811d26d14e2602b80551b6a4e1e1db8db8a6fb0efc9be538586c636a4397859927070b3c9b4c05526d2368216cc7290e5a0b642d3537780ae01546da83b7077636e49bb8dbca6ff0d8c6d4805b00b201546f68de71bd60edc1dd8def1be64dde2c985990e2a0b6439749c58b32164c39742d9817a02ac16c48598c82230a3a3c5b30bc10d960918553103e1de21b1cda906c64e0c02a802100260e6c25680bd01564ddc6d089c508dd0d8e1b282cf06c50f4e3a587dd0d621c8c1a94363801e0d8c3a3937f07ce10f402c8055009a36846c98da7080a17a46cf885906c21f8c3f883d2a6ff07ac9bf53839b5246ac1b2537f8e8e01549bf474786c601541df8da70bba4e0a233c74708cd4e0e1b18365077e01546d391a91b510d8e1b182cf06c917be34785ee8e9b1d34381538180b6015c36986cd09c14d8e3478335251947be39787130a010d969b183651b5202f40558475082a47ba9bdc59b265d4d8e6d4805526c612b46cb536380aa384483e937886cb36a402a84a90e560d946cb53598dae1b4427053419c1a4b5e1dc8e0aa463072c2bf51a3817602e41a351599c0a089472750ed87820f1c7124da99a86003a24dc05b00aa213c24d83bd1c91350e2a582e08937016c02a884f1c9d105605e80ab08290abe117900c801f126c00782af059e1b2a3a8c75122550d96010801306c9267e2a0839a8d97016c02a85839c1a384c1de8e10855f02f405582af08e1160671d83b91c5d0abe157849b05c216342c190f8898741341704415882a11c224dc2af0936164c2cc80bd015648c224dc00f00aa126c1678e148937003c15786cb133e16042c484c3076e015401080131a86126c7054d4380aa1cbc6a18e2f0e2a369634086549a8712b42f644c38d96015400782af1c22267c2618e48937338fc1f88d868b9f053c87644c38e2a16242c0872f0596130c25d85ce933f01540108013077e0eec7148e47095a0e6c2f6858926c51b2e157800f00b6015401080131c6a38e42c486cb078a126c71246cb80aa016c71c84bb00aa016c71d82af1c721b2c007488b8a4a4b5a365c05500b6383438a85890b02130c39782cb0b9f1b642e786548bdb0084009839f0d0e0e6a24dc4ad06cb0e7c1cd868726c50b6623886870ca90abe1578777001e45641b280bd0156015416c8e0b076e4d0216cc2cf001d0abe16c937b0eee270402a849b0c3626e431782af1c9d126e16c836526f6016402a861f055e37c424d861b1371126e3bb89c10bda17ac37e899f10b50b661b2937b0eee270405e80ab00aa265c27582d91c560edc23a8e4485b301649bd87771382265c27580551be2015c6dd805b06f24cbc427870310ba216c4029021093611e436084dd0df20b6439b4365801e016c02a82cf1c190abe9bd8777055d003e007836380b601546ce42d985ae24aa16ac0bd015611c2007c055001e1ddc37884fd0e76368c38b83b903d6366a007c0551b4a4dec02a800f07820ee46d38d9b03d60abe45b84f7138107ae892907c801f01546d184bb0986003c89285810b0e16249ac400f80aa27049978da126ee10c41df82af03d6468c445800f137107ae05c80ab00aa03440f542af80ae01546c680b9015606640f5c1e11b21003e02a81eb00b2364c02b8d8d1a86013416a800f1b520abc96741eb80aa01646c980bb015609b41558d9483d307ac0f486ca801f442c88483ad001e0d941b1874305b24e0216ac5eb04f2442c88483ad001e0d941b1874305b20b549c0c6fd0d96216a9accda126d24ddc9ac872ea6f701542b2876326f64dfe9978da0a6f7) (q (ReplayFast.packedGroup 6 0x84009839b08aa02e4055858920da152428081db0e2a4dc22c4c02100260e6c2f6842683a703440cc843101d2013489d84670542074a24dc7490e05118e83e93708553489c2bf425d83320aa204ec805092d001e04d800f020a015412e83bd0772001c714809d03d702f405c805b00ae008400984df08c60e6c9118562813b026c12e83b9077a01540038e290936003c08281ea800f003c12e813301360274003446380b6015c26f93450a961ddc4cb84e509d6270204ec05b00ae137c2a5858f08c5001e09983b901d2041402d805700aa137c2a584630b1a44942aa85891bb2066409187730ef21dd43aa87e70f2e027400345898042004c2c48415075240041cd4463916e1ddc27888c68753041402a8dc1031a2242003c3b9017a02ec02c80551bd6001c45f85eb0d3e38c2003c0bd015601542f183ad08e2001c1b083e7085e389c2058d80813b015c02d84df077202e402c80550042004c04e83a9117e186c37a88ad09ba139427586d303a2231c30c816102c619248fc839f1b8d097600780e90136041402a86cb08c6377c0cc825d08620ea421b8e45117e048c720861b0ee638cc45687551c560df401b88a9085e102c6c4425d8d96015400784631bbe01646f8809b04ba0b4c16b91a31c410aa60678ff484bb22240cc805500b237c407480bb015601344228773123e43ec06880c9019e39146c48e050b1238ac1af80370e7e37e412e82a8923f016402a8df104da4cf4702446380aa026c6a18e45076e38ac7ba88c3001e041423146cb80aa026c00780b9015604c46ef86cb1c560edc72289a503c11b2e02a800f0262377c05c80ab0d960782410c6cf0dae0c02365c8c300aa003c08281311bbe118e231892f0bd9118e4cf872e85ef003c02a82f708c61b2c0998e128d97015c02a8db088c7118c02a800f020a0bdc9ab809b26d60edc9bd8e1088c7015417b800f020a4d5c9bd8e1105ee003c082937920fa449448f42f78136003c02b80550026007c6d880e91c3238441db843126f2382c17b81a708c637ec3658033267235f2365c055001e3864708809b076e382c8c787730eda37d49bc907d00aa015c6d880e9020a02e405584910216058489281da8b170084009918688c7015402b8db100b2379c13680d310410bde6fa80550136386470883bf0d96016402b8e150b16118c3bb89c1233624ac17b832f0ea1466e3bb89c100aa015c6d880591bce0b5c3a8518f9bea015404d8e191c220efc365800f00ae36c407480591bce048471c8e150b16118c3bb8751138137d602a8e191c22026c218800f00ae36c407480591bce02ec05c804d1baa222406887631bea1dd409088451c120b4c1a34df580aa015c6d8819900b2379c026801d0f2e442c0e8827704e605840b18e09251e37d270cc05500b2379c04d918f25ae382c709835f23361de499785871c3238528cdc09b00aa463c96b8e1326f6015400780571b6203a46ea81990245463e05e80ab08ea463c1f3800f00aa16246be803300ae36c4074919b1baa06648da842ea337166c4d2518f801e041405e80ab0042004c23791250735162605e80ab231d10760108013083a16228a3c40508e138e60d381229c6700840098405208e488c1cd4ddb8a8e36726c1c29d06520d6a6a1d32f134b163c1704861a3063dd23b1c5650ec51626254839a88af14ec21341e38ec6237204dc05b00aa003c02b8e0d1b6e03a404d8e3703c6376c098819902461dd43cb84570b1238d42c989a5019221824d2c5930aca015402d80571b6e066409881d102d221869c68d828b13159402a805b00ae36dc0cc80e90262048c3ba87970ef2207c05c80ab003a004c06881d102c205a40b18d831b920244047815924021a2c281872f0b1238e4219855288af015402d80571b6e003c70681e31bb60664074813102461dd43cb932f1c6a03443b181d102c205a422b8d828ec715c43b1445780aa016c0558013011e092c22b88611bed115e068805500b6015c6db819901d204c409187750f2e1dcc88780591bda02e400e806d04e6079c7fa914708ae0c1c0e8815702c63722217c169085d2186055801304be023a39fc06d03ce1cfa217c0c900fd078e7ba805b00aa026c71b859b00ae36dc2c58e39034e38d4219859d01d2078c2a180591bda02ec05584f9085e372403589a520aa380406988610e8638741698eac934b015402d80591bda02ec13690551c0110be02a805b1c6a058402c8ded017601340bf8d830e5e01a401980cd0bda38948d990550ea63804136875e83c702e405581d88137015402d80b90156008400984e30136124427284951c4a0e6c21789a503c615040ed49a580aa016c02b8db70266138c05c801d233622dc6e484df0aaa05620f1c5ed03c5267e2c882e0885f026c24880210026016c02a84951c4a0e6c2f680571b6e04cc0748549085e267c0828194933f138c3978d43017202ac02d80551c7216440f0442f8042004c1cd805900b601546f680571b6e4aac20b808d1c6638d4037842f267a380413680d31fea06640cf8ddb265a372204dc05500b6015c6db813309c6041405c801d134a026c6c1899f1b9205640c3892f1159267e02a805b00ae36dc0998105134a026c6c184e30156004c4cf8091011e466c9ae868b03c7016c02b84df0e5e16440f1535d80b6015420c841d23bf) (ReplayFast.packedGroup 6 0x9523c2c2bf05f11e0627f871a8eef4c1c8c947638f6209523aec6270cfa25d23aac0f1002e00ac1cf934507391b2e0f782208d5748dc335462f8d6e48cc38145ed8dae0bf22f2c2b90639025606d80948b17079c9944589931a0c8c1938ad28afb1494299853115e5145e4f889ef09d627ea261ca690a5227c2254c6370c56190469e44938c8618b4668446f9c92420c72744658c8a190c66644639a2e0e1c67c443d8cea1734218d2ff0d6105060808140883b03548ff441583e2083a207c4810a350e8e0db83a2875714a486c43898db240241b2c5bf005d0d7e2fe851285ef040428b902485b306b443841eb8896223a0f4c0f921e1078e34185c107ba19a20edc2b7265505b607882e7025d05ae347873511021efc41782dd0d8e17c20b2c5af24da1a3c41b409d808a023a01ac3c307ea00d4066843106be1e143f191090fc220041c484e908c9026e1af843101021d5c88483aa806f19ec2e3401d8dca16bc98f86fe801f19ec81b4007801e026c003801d00ae01540828dbb077a0ee46dc8db5082a130c0f5401d80ae015400382f7013600746d5937b271236e48d59372803b070400e80070136003c08280bd0156015c02a8021002600dc6b88169013a11bc9c48db90736078c2548194813b003c003805700aa00dc6b881690382007408280bd015601340f184751b7101362a48194806f015400380571a8a007427182f70136003c99793891b720efc9b987630e2a4cf44e08daf009a00dc46e816b02da1c0c4de885d0d561fd2026c58b26e500de02a800700ae00749978db9267a36bc3b1808d120a0a6c4de401d803a001c17b809b138a10549bb401d80ae015400382f701364e246dc93730e2a1b2c04d80072712015c02a8db926e6230c39785dd210d00462a284b6800f0274003800f05ee026c02a8011026200dc00e816508aa166c2cc85870b2601320b2c00f01360bdc003809d002204c400e8d870b2a1674397809b001e0044098809d0eba0bdc00380371b4901366f08dd907760b64207403780aa1c540b2845526f6103c1dd8dd8803b041405e80b9015600dc280847f096e151c2a281db08de361a008c09d000e0bdc04d800f0022007401b8500803b041405c80ab00aa0074009847f096e151c2a2853903b622440ac80911b8100de02a8715265e0592008c007002213f44634011813a216400384e3001e03a404d8105224a22b4381885d100a00441db843103a6159402a88b10aaa38b40d383648023001c27188590e06218c3f6885b001e041489288ad0db62224074809b00b2015402683cf06be00dc1be8493070222a445d86870dc600444e28dee802340840f4801120fe38e40908736875311e424b409d85ee001c8d5809c83a7149423d8496813b074c00382f70136003c04e83a9083a041402a843d08c610546ee91251ee910f605e80ab00aa10f47ba84751bb9118e20e84a90e5d107602a802100260e7c1cd85ed08c610742d9938488c71c4c280843d8b3216746ee441d80b20154207841d0bd237bc9bd8dd0883b267408388e0881f0154724937b1bc50ea600383a909f60bdc00383a90e1a02740e9837909c6016c02b88ad09fa22dc3bb852b0a96138423c8497100a208c2bf43a983a60de400384e30042004c46383a9073e118c85588630fda103c99a841c883f11e4270440f918e0ea400385010bda230c04e81d30dea22fc31789c50e5e16747ab43a9813a074c00384e3001e03a402d80570952128c20788b721b6217443287c7104e15f42bf854b034e38e4392852f0a4613843b9889111621be43c09267112e050c890889c813b074c1bc800709c6003c0828131013a15941d48501118e436c43187ed083e268445d863b079d107e04e800f0262001c27183a921b6219441388630fda231c0e98379115214b42bb854b27024e1420ec8bf0c5e0f3a1d4c09d0aca003c09881c1000e0bdc02d80570042004c38687130eee152c27d84e1073617b424390010e5e10741d4409d801e04c400388b709fa003c09888b703320de400384e301d2026c0108013118e103c1cf88ad02461de440f8463083e42ac21e855310ba149423d809c88c71b843729335117d107e003800f0262231c0e9837909c6026c02d80592156218c42d87ed20421ccc3468617117e17941e7440f8c36003a1b1c733204642aa0e9c00f081e04c43ca800f081e04c43b1888901360efc02c805507ce107c6f98363026209b40e94363813601541df800f02620664068876306c6362c05d91351c0d0d8e0198362883f1774007840f02621d8c45b81050042004c892839e881f001c00782f7020a103c7ba93710e2a14042c589a10ca9103e207809b077e001c17b80551186118c2ce85890eaa362c20f88608eab1c5439786cb8bb219522c4c0070b3a230c04d83bf00aa0084009839d0d9616246c546cb8156004c049868910c116260108013252e0e72231c02100264dc48c380551aea10449b8871508aa195484d8462881f001c00782f7020a162420791251eea4dc438a875508aa426c48f440f800e0bdc2c484a90d96103c42283910e5e1c4c7ba891f8caa4dc2422c6cb1eea1d560098021073a17749b8440f8042004c207873f8d020e72365c00f05ee001c2c4861b820a44922c4d07d0bda008403c858900260e6c20691ef26e216747ce45898bda))) (q (ReplayFast.packedGroup 6 0x50266428329171d4f6640393d8a80f1dec3eb52d38a8e053c96947e98fd20f3a419c8330fde0f3a1fcc45b07f150161458004996f13cc65b54038e961f629fcc2990e4e410c3dc832f27f20942a00c48920814ffe4288576a7fb03940f08473818211ca9fdc32f27f308bc90d53f785422d429e4c6790c521a3c9e453f5820a1c02776c29d06523bb293cc329039a49e439353f38de20c0c38e53f185361ac29f7c4890db14fb622e862f8c860a6c31752138a9a14ac37184e72426204c44092bd21ae04f419785e4909b0a7442653eb8606434a9f4d0a30a1542c685881d2900f204c40381d290a3209c42853e7808a064a9f2c37903a52236190888d063933b62988ceca7c70a6435853e185324d329efc1ef0c311f963fa87e4a55707341ad4cfda55633f29eec54b0a114f6e1be81d2a7b311ec81353d7831e064c06b8092a7ab0064016839a99fb33f4296852319a933f666b852719f94f4e360880c9aa716cc6a953d1994214b465752bd88f64af29e5d3cb27794f3e27384eb09de29429e6c6eb0e694f2e27484ed198d4f2614d93a0a78f0a6c128416b8dd605aa9e2d19320954f069e08c78a7870a641a953c189e2316a9dfc52b0a4a320a9deca8314b2139453952bf80e201dc05480b7257d229600388a4a7774eb418d53b981ca43728aac54708fe45529dbd0f3063a4ed60d7818ea76709ec87753b1863a0c7c03a93aca75f01cc03a831e9e974ebc7ed85751e954ebe2b7856d1e8d3e7e2b88f9e9fb33d247ec85711fb94eb616282c7005d47ae03991eaa75707840c853a988c2403a879c18f0326035c0f0410b821643cc0e853a7a0f202cc2b145b9858a16e436c53a58c921c729a5d34b0e694e8e2dc85b30eb14e8691c912aa73f11fc27d84b0a73b1a3c31486aea737419419a934aa73304f428753978e621aca9cac4f10c824ba29c9c7f50faa0d6a1c4c02f058a0e22800c47f2001265e2978996a00313ec8004d219a42149c2918cee9a4334842968ce6a7232fec19a8c8aa71f1bdc2df86d8a71b349c2918d32a7174e2c690852916354e2e291852f16254dfe36986cf26fd4e262a2808b072610aa9c2c4590aed4e0e56a852315ad4e0615f931ca6ff086430e537d8daa0c6a896d12d21554dee1bc84b6a6f314e424084b124464dde1b4937380920e7296cc6db25b1432e37a86d8a1871e3c8654d75857e0cec18d45738ae62bf42968b1a8ae714d42978cee8acf0cd46ba85730ace430686183549aeb0cd480d8d7510b615ac860536ba6d614b42978af6a6e34dc4636853515ad4dc6296852f15a14dae674853516294da629c84810096011c25b525da1ae04f492e535d866a410a9adc29920854d5e680852719b54ce65f4852317d54cd65c0852317054cbe99785230a522c02997ccfd0a5e2bfa3a4c7490dfd4cb633e87f49017202c41953258a664c9286ec54921b94ca62728381092d4c96292852b16154c8610e8618a63f20a43eb530980960e7a973c47b10194b5e1c39244a5571494298852b19c14a9e37c932aa52f1bc436c51ab82b246ac18f52958a622152947c52b156948b60e0922ca24716bc3729122a50b1bdc17e52798fba4502936c7d70ef604ea1d4c379075149a62439306901b1b7c953477f901a1dfc09d526789d6406a925c1c52281025e0218096a46f1a3483248718a7a21c2913d02f04ad485e03d88730ff61002578d217244e2bc42968b00a44f14bc29a8cd6a42f14c4295853315e9481e0218090a4032c2429a8cdea3ff31a429a8ad2a3f3072c80951f7866a0d528f7c4410b41472606d8090a06b40d438151b5a48a4b9a8d9c32f06a546ae0ac91c8a3470cd45f4519d857e0cf418d519b8dc61ba469e518f863606d40ac5073a0e617223bbc77709bd461e2208474a2eb1bbc30e514d8396071453e513b8dea18724cec99d15b144260608346a1e301dc25884b306d245d286dc5450726492a86cc0071301253e003894e9aeb0cd46ba4285850a426e0da8344a10f00a48125083891200ba83ed14d2155419637583350e6940e635f86fca0031bc426b4f9da14a483a1bbc37706d217826b8cd7111013dd60d980f902b1390607284749c6718d43584e198c9216cc6f047478c921d1a6fcc7151ba937d6374868f0e65378637786129bb311ec9824dd1805e0b1c427c48b0db111be427846e9b83122c09592949b73041c3804db1817e07826d2c57f08ef11dc3814d898666314a6c3c0bb005d35f6025842a9aeb48fc80d4d7190be44aa6a2c68f2519350e0d580c493df1fd442e912a9383072c15449bd8cea1c9a4d2c27b0555267e42e86fc933b071c521496d800e25b24cbc1cb02e9263689e87349257150c990400384de000a48fc4f52649188e0ce919c82cb18840b2401d8c4600722f7c6e90bdd0eae19383aa920b138c9ad48e18a764c2246ec27f24f1231e01992069187148c93448bf8cee485a45dc52320c9222629e88888fc714e43f141eb836e07aa217c033085d11f62a4847c916f188493648b1866a42e2456c1bd200d22a629e9266913b03e48fb41df8362077a44bc681250905060db81408ffb1cec3fe4891836e47e2447c283207122260a7851c90e3053c430c51b0dae0c8242cc453108b0a1c062483788ba15da400c06b00de11e4240850f13511f8e0a7840e8fc307bc10e4795a05e) (q (ReplayFast.packedGroup 6 0x19aa207c539081d55862dd9228aabf1f1c3ea94e0aabb14b43fa555b87a219a241bc52d106d556615882dc86c71a341b155578f8e0c2a896c52b09ce44b2919d2330dfd55560988de2aaa7016402b86d50d9a0bf2aa8c2b106620b72aa7c2bf243d25c60038970aa9b0cbc90e554590fe20b445b537da45208fc9be52298d0a48a24cbc32b132d05963748164a9df04c4a7754a38de255127f4c53d1fd151fe04694a2a65f14f4a3f5325a64a4cba470c68311c1231e06488c6917f14b445f55178a6e545aa49c53d292521f629c887ca4df00b493750fb858a0c6a092c0510249109602790fa834701ac0d14423884a1cb421154ef833253ba996c6dd2659552e2bb89470e6d552636e87f4aa8f149c3a2554589fa1c5aaa1c2a120850e6e024839aa47f48fc37f55418a9a42e29d5c07300e24eaaa9fc07100ee10a2a9ec07300ee147aa6bce2b29ae393aa9dc49d23c61082a9cc12b2a6f1374a7184daaa6b04ac17e54c5a9765312a99c0d5012554c62db838f0bc1000e06580028abf14f42af52e78a4a4b9a6c3c0b51b0d54be0988daeaa5b0d6c401925a8c1b183436c552b8a961692a94c3331429527e0de83448abf527c28f855f036e03129e8d3d10a5614c465155278dee1862088d3ad022106be92c81af036a0642088c547022200baa92c0f7032536c60578db0aa4706ac812552185864092a8fc1af03195476017814b27614fbe37c93eea4bb153492e54d5841a5352a8dc5e5035e2232403c8071bb13e0e15b8f82aa330bc436c55178aaa0fea9aacdd526aa365a9adc67f0a624d6aa8ac38f090612daa89d0210d721cdaa88c6c30e6d213e37a884eaa1f06bc8d381e09fcf01cc03a832099bf3f9c686852d19bd3f9e295853119dd3f4e7f38fd2a10f421c124550d835607829d5c0a901664eaaa78c07729e1542e0de831caa13052c087819296530cd41998b28aa0f0ccc1865505a9764c6aa81cb550a562d62a80c54b07f553fe295852d18d153f605480b5054953ee07181e09fd3043c0a681929fcf3f9c3988fe8a9270534a49531b890e4c6aa7cc27b050219aa239c0ad08e53e7e02585e09e5f3e7c79754f7853208b2a7ac2b905a153ce0da9024a9e30da40174dbb9b76368aa77c0e9024536ee6dd94ed8262377aa75c37507c953a6a0094daa9cf0ca4a655401a98a50029e1c32927855396144821ea9c7113c1da52e98db64ba2a70c32306660d52a6fc2b705fd53761919120a9b70adc98d54d9864a44827eec3db08413e8e1f188969eb73d6c7ee834f1f45535e1dd8e36822304440a593b6a9ab4104a6094d4a9571bdca5d86d8979f52ac5e754d5821e0b42a69c3331759534633f8258a99f0d9c3ac54cd86ce5302a65c299049d53266408333187d531e1df8e0ca98b1be442754c3821e00baa60c2bb057a00baa5dc2c1297552fe06083b48997132c25f86d8a97b121ca4f4ffd9ffe3f7c3988ffca9770b0c01753cb8516087a7c2cf85149a13d46574f8589de139c5284f1d9f0a3f7c1848f1c86c71b8c1b153bd8a5a4ef25e7cc1b066e2f3a9dec4590afd32de9e593bd196e3432a5cc33306461cdc89e830ea96f1be424582c30db152d62a39011005e044425954b38a9635c2a58c08d25dd26361998323131a0c3aa57d3c118ce32042728c92a7834f0427584e718bd402e199900a8317062c39754ad981e0cdc5e154ab866a0ccc5de54a98f7e2202a53c0f501ee1b62a52c1af0689523ea478dfaa94715248fd54a18926333c3188cd2a93f14f428c549d8562526e10a9092a69b0a849a6549981f61372a4bc7151f7152561998d44a923116ca484d639ac64aca495d23d018a020c495525188b64942a49c48f0a35524633b92b2a91f08946f3548d8cee44c26b8cd71131d0d2e1a59164a9171f748d9921aa913522427584ef140552265b284f7140d521e204872ea90b408483253e988f614949f454838dea18528edc4dd23b6135aa40c00711e951fe0a7851e88cf1aa4233547d94f6149c533547b815e02b41a354798c4a3502a3bc6f70c2951d6681852719b951ce1178838a8e318dc35b546f8aaa22a29f4d3e910d951b6a118258a8d74d2439a5469a8d214942938cdea8d334142988ce6a8cb0e04a32546786fe519631f936e88d311ac23480c4a8c714945f954618dea1b641b2c5bd06c9517e9c7802ea8bb053c18e545b871612daa2cc47f096e515e025839d28ab00b410754538d92142a92ec85d10b62044810925d0a1540d681a85c88ac3053c454856111194f8619493e0a8a318e4696544f809641c2a26cc8b06522e52a25c3d10a11502ea058352a8931ec43ea5447891216f48655445890e1b62a21c4891f051d2631a829d0e91510618282d0a87f0e1c1c08ca8a87b0e1c1c08ca2a87720d43d29004a5e34bc44235431860650c240dc33506a5029e053881b0aa550e6194935aa86f022c0265435827a063a419c63f10664dbaa19c4fb125d25964b28736a8630464168542f808e45c2154c45d055150b685781d2a8530a84a14542b853650a631c86b0a84f0ca495554258a564cd2a11c7b91069508614e8794a83f14ac2918d02a83b14ac2918cfea837500c35b5167a2ce1adaa0cc29d201e500c1a95417a5fe1adaa0ac0dd0329504e2669174a8230a84798540f842a17c2a06c1190329502e3ea87b104a1) (ReplayFast.packedGroup 6 0x5466138910aa23b0d9c1af510f81ce447211ad10f046918462dd86d88c1b182430886d88c0f181c306537f889219c2967c2c126fe4e3a07ec2c301fa546288ec2812239003613b800c8f370c8cae342178b76199430a41278a7e12da006c1a5009e0b5c005910b0e861e6c00682168017002400581269fc340247f047ad815e02c434f427584ea08cc3d686989adf44646b745fb8bf64b3ab1bc08303294f3e71583b71c8932de65b8f859f0a4f3c27b84f114d558d68699633808e0472b18ca0d2c5f19fc5304a058cf62812b16c4ef09ea341aae4cc8d09ce31ea6c4cd8919312ede5db8bc9066e30525dbc33506662eda76ed5c9066a0ccc5dc44c7898e12f436c4b2996522cac19b8b3e9db73b6c2b68edcaa532f1c19b8c12a0ff1be426d43a18a9210820cfc04b0741048e0cf907f024517a619585e8a91f0c840da831a9b17165c43a4d779b1635ec1128d76a687523c70b533faa52285a792d33f1bc53b7e76f93431e49498e23d92630a1158ae19983351769364e6ca8da7044a364ab14c21f0601589e0708878a9a70cd4a6956258cfe095a9c9c32b06462af20b8c17126014c86194832b152d238e47181d2a5eb14cc29a8cdaa5db0cccaf952bf88fe432a927c333127127363da8254855314b4154475988ba15fa10ed2dd0eb2273410e51c788f6041c24c50a1a03642848064ec38e4e1f74a7049cd8c8627323acc63d043b08740138023002a00947618758a32f1cac9d54ec3a32e3b0a8dbc5370e5d465e34291c0a2c31a2c81f4fe78da21b543094df78cea4b744e949c78cf2493a48ec33312390cfe05a80b3067d2706297832703964e4a4b1c687257d251603a8073238d087696e821c8bd314bc4e0421da3aa087219fc9d90689087619f89c713b20cfc10e85e90c4e02d40598025128a0d144b18333043e37a248ec3351239372605b80b500ee01d4976433f867e187c6e486ef25ea46da6e4c6ef016a02a4038801500ea009430f83030e321ca41558269041d0cfe19f89d293b301d40399196867f18e44f2421d8c3e276410e80731b9201d46fb86f51fce253419f83091c393f9e05a80251fce1b5415f9320867f02d40598344843b187c377821d0e321ca48e0421d86061bbc05a80250c3e087430c86d5016a009410e8ded00e6372403a8df70166008c190812f067e36dc70e830922c127664e386270c5a27324e3c9c70c722762af6c6870bc156862d995ec95835684562852b1581568629785331871482e015848d2416568428c562395ba351456d56218de21cf2b0fcc790a5e2b4ab0ecb090a562c6ab0dc52f0a562c0ab0cd6190a5214945605619958614cc61b5617ac2e31042978ac2ac2f14a42918ac4a7074e0c297852919055856b09823b27753f76240838b07fa16647ee5613805e05549d856118a5a14d4562560f8b6a00ac11f82c7245246e4190844d02aa0f92ac0c6372b0151ae199946b29c15836a7a80472bed582e196852f0fe938ce33a8e32ac1311348cc560783ee57f2b02c5f32c0a0b6a935c67524d558163a7883eac070e9426b56018dce48faaffc6f7060157f632a9482abf71a14afcc5bb0cd557de11f8247041d503e376940eabeb0cc4af9c323208557c61e89204a93352648ed55ef88b64acaaf6c1f70c3957aea53802eabd3482c1d1c3a30a31525ea4b8fe2933f49144cf42f38db218740fc82f2abcf08ec190519f8032467a179c28905e60872af2c32906a5578e22d86b6abc315141c884b0a98b53140175417a82e1732aefc3df1111556619b86e7258718c4aac92c32255577633d863b2369542e0db950aa9d7121ca755559842a5562aedcb5d1a8a2d7a4c7c54d131d10be0b48033019201f433f842e821703a40cc810aaa6700e4a9955d980864ab2aebd1250a7e13e4aeac0490961574e19b82b10615574637392daab9f102c02092acab9b03cc07b851aab97151c25b4f0180da01ac78055c9982e0cdc5e555c7a01a0cc486255c58a8a12e2ae1c37f006d57062d080e50b4956fe36f85330fe956f68db869eab7756f4add5233a4661adaadec6310c7a190c69d55bbab7634fc3168d3cab77189c31c8d40ab7318fc69f55b79b5e04d470255b5804e0e72ad9c69d048619aaad8d29f049156be0da831702b556b62818158a13b4a7c84e55ab81ce11c2ad4c6790cea2daaad3c0ad018211c2ad2c07b1425567600b959c8e7f00ac00b86830e7d568e158830cab4306dc0ab552faa5e3652acfc06d00d63982acec02b0739566e342890e9fb32c5c4fb81cd15b53d2e39d85aa85073d2c7ec41f783ee0a0c10e55998fc200f40579056ab2f02fc09750f3a1e606b40c740dd81ba07821e9c68f1a8a18b4150888307a6221aacac28122b6414aac9c43f086a15daab1c6812ac556461ef920aab1f0a2c11151ef8aae47bc28c54a38e76528aac6c533020e127aac5cb7d0c8a2d8aac4c11921a51dfe3bf849eab0f112c1f251f7865647daac2c6d70da2136aac1c1192445560622d837f0d5e4bfc01b5431856e50c2abfc68f116e4bfc719557d8dee55ee2dd8614aaf30cbc10882f8aaef20ec441557587c61462ab9c48b09b955c6aa28d44aadf0c9c3fa556d8db60c9c29a89eeaad7012ca78556980ae4ec407c802eaacf1a0c81f50ff835601cc07290feaacb060c0ac41ff849207fc33455638b6a))))) (q (q (q (ReplayFast.packedGroup 6 0xbc2e1931cab6b0054ada56fb8dca18c437f526386665bca3a6c63b0e9a498a86bc54d21ad5be68238668adef11341f255119032205c3e788852a215bd627784f715c5363609a8d8cade70d54401c80322555bc60958102addf2aec2948c10addb538c9b656e78b4a06b4b7356eb8d3a481286bc13f0a52435a860c335218145a68b48333066e2aaab74c47f07f95b9eae081d90b495b962fb9048a09711fc82583fcaa570704a9551f98a5e47e2b71c10306c91b0e199886d2226445c36192e6adc30ccca88d51125cd5b7e617852f157d5b760e694e0adb7072ca704ac1ac3e0ccc5604f339e663cb43538f589e671ab43528f329f6b3ebc7c386a91f69136624384d8ac3f587c299852b15ad5b66b6c8cd7194213cc52d56d9adb2328c2748a4aadb313942768a5ead6f5adc92d56d7839a071456244d989b21462b6aca610cea2992b62c6670db15a165408a47039627e2b3acacf039a2b9a26cc48707f647f426c5673a9c61372171c2e3068106862aa81a12d65575e26291fd07f556ceb42851eab3f0cdc85c4ce188c2116c67053298cf24f8a96bc67b25ad471e29291c6a4c714ac994520b8a4a498a8f7c3db2415068629b91ee8007068400155078a7e5b12854c68b215142f612f90bca8b71514a2d54ed8b7e56ca920c539248150960c49672a83305f4b3a54018d02474a9f6c0692b3d4f3e23f95d682bf06cc0af526f804e49ba9d1c2b72801076e37c81da81370edc04d455f890e157a9c7c32928313bb633c8eeca70b19fc9f6462f8cf218ba98ac13329d94b9e1919506a4a714b492952bd8aca50928efc5b72745438629292bc85830b049c748458cd219bc2288844a18f011c8635039836a4862311c1350c4517b636785ec9c6f38dc9e783bd077238a271bd1df1c6d267e296838709ce267a23bc4f508ee4382412c4f1270a208c412882d10be40e498a43ef90e64b9c40b83ef0a1136961e883a086a30d446d247598a5a1d62b69c4fb02da07ea7ffc7130e223ffab68c6f109f61c5ab67c7bf05b95b36083877eaa971534aa556cb8d1e5a8270cc6ef1c324cccb64c28b0fc14d260e59348ad8f4abc18d489191221372b37c6772cdd4dd60e684e926e9459e33b9166a56322c415092b111055b1627f84b2a47348e437f56c38d1e4592b60c1c529c14b5e29892d6a4c31b7c93049ef8db627bab5fc7dd10355af63518352a7b713ac9ed540f8b5e503ab5dc6790e894b0615892c0aa870cacaa156b986561d129e2d3c507f95ade40194e0a69322c49a491f6ad6b12049b49070a78f19e49e356b3ab8211c42d056b1888e11d2b57c6f509b940be196807b0a6a40bc12c4431853610c2b56c6dd0dbe32c2b55c6f12d5353ac36c56a787be57a4247811d0092010447056a58cde19a4b51c2870d3d5a8697886aea5ff1a3c97f47a780da1e9a9e2c5a1278a1692865c5b3219555de26e80f123b517c63478d452aee17c2b4fc2fb05fa0a240fc569d83ee486c1908289036a0d1a915c13f064e071419883ab2456568ab4dc6d10e351c7e27f871ead330a847c756978906121482056958e1e1cba0ddc13f2b4505b623f892f096201241ce802b06da0d9c26b84dd037604bc0b6931c940f281cb4b9694a16742cc16e569789d2280ab4aca0716c95a4e2978a9aad23121c940568f905e503a503c4e509e6281a975c5ad0d7e4bac335568dac9e1b4cac8475f8ebe1852a1fd43f196a0dfc66e568b8a62444a9c2c52d2709007e00f8013041d563e24083df2bd212daa29c5ff2b1d435e86b887f0f8e2044a29830c95275a2454a832315255a26194832515755a1e196832b16b1533602d94ccad0b055c0ae81b70a315a0e71483ed1c4d474605791d0ad0304540878364acff01248df487788820f921f7c3e907de21dab3ec1910082063ab3dc0470086064a841c0f7210559e622184dea8bf0adc7c1945e87470e8c8be567781e605628e4c041239159d607981ab02b159ce06b8091808202428d6d1ad0e3151e6247848d20814a76291854d253a142a254c4a928f234fa8b3c45b22cd239634188e4a8f317142549478ace300b4124828703c510c631c86790d1e10c43ae546da8da1722b37c45d0d5d59b61c98010acd71cac21554e9856e53a2b34c1c506aa1f7429a8726a64707149914f7b8a6a19dc3a24f0f9f663dec1848f0eaccf0cac1918ac2a4c314cc93056658a662b92930c10724c1548615f9520acc74f2c3354e4d9c9a39443988e209c6f4f3c71b56618d1611c297fc6750c4216bc35792ff0b8d58fe02c963ea66f4cdc6ea565f88fe578290bc32d0cfe485a913c32d0cfe01ec29a9226acbb1a34ab1565b866a4f0ab2cc3790b99595e31d85ccacab0ca499653d7802e043c9eb56538d0a08fc3375651805e170c123964f87be4762b0ed61d0a6614bc686564dac9a00bab21c08b2c865936808838b2b954ee605593b901ca55ac213564b8e561ca421084292c93036c04753e98dbe4fa2a58c68b29611d7e36a86cd05f110ce21981a90ebd49de1469276aacb03ccab25519819e546299fd33f066a0cdc51256478e560652a8fc1b52a3d591634f844d0cdd590e038808b2a3959061ec92a38d064812208c411254558fe0f78fe0ac7b096c15351478882451ab1dc2c91fc158e61048654a2c74cf48b141f983f2087aae3c28b2535) (ReplayFast.packedGroup 6 0x2144b3747c3a19a15fa2f6c23b0a9202342f6836b06ea47ea2f6c0072a3a00bc18b952489eb001c438927d04760b92170d52303290a961c587c282d7001c08a94c2817b001c342876f047e594c33686d5291e443a05dc0e3134902e6b418d80815737ac2f58e2480b719ecaa34059842a18b40b540578d0a19aa01ac5431cfd004e14d9232800f273c2f680070e2a43644a785ed139e001c38a80132b720cbc30f84e30e06219c3ee93c3006a520202ac2a11c6500d62f689cf000e1c54b1c40218a724a0a009c5ed139e001c38a864d00260084104890c8043273c30f894f002627542f6800709c61c544ed870310ce1f7415080bb01560aac452805700aa360c167952e8027273c2f680070e2a19340098021129e273c2f680070e2a193400982a100ae02ec05582ab114a0154167952f04120c1415b80bd00b20cbc180869f2ac608bc01a89171b06512441c4035939e001c370894f0542138c30f907d0e461a3c91c402187a6253a00fc7dd2785004e2f682cf139e187c4a785ed000e1c544f084e30e06219c3ee80bb01560aac452805700aa004c104952f22822442009c8f5129d001e45280b90156015c02a800703c2004cb898dba802725c4452890509ea1bc486c4007a67a007c4528007129e02e4055805b00ae01540108013054a54b40ec854312f60a846d78e010266365417081890b1e16446bd8e030e5e458401a8689073a37faa96c055114a001c4a7805712f60a844b6d5b71ba50a9602a8007129e3814150897a803f22944a780bb0156015c02a82a529020a64adb8dd3003e17b416780b9015625b40ec49818d02243a4b6c543015602ec152805500ae22944a79481053256dc19489cf000e17742ed84b9121e25b44c084ef2a59273eb8d80ab0176273c1528007129e2604a4082992e2a190c4bd571b939e02ac05d82a529465c6a4e7c007139e25ea6bbcf2502d235dab8dc8a5129e02e4055805900aa25c40f081cd1e49273e3428209129e0a8402c8055017602ac15588a50bda02e402b82cf2a5e5c6cb8a8f250c8607840ec890f139d5c6e05d80ab0556001cb8a863912f55c5602a8e06ae270b3c2f656ed8a060f92aa9c555262d267e33d899ea5e70ae4a2e492382324bccae545ed9246554c02b80590bda536a47ac0070532082447a4923800e248c4a780bb017201541a383351c115b9e34696a0adc757dc90d5127a24e222ab4cc5292add5a2647286d3250156e602c8057060a0adcaff54058b5e18842e353e780924f9a8f8c23f25120c7c36a82bf037a401c91443198db20c64ad84fe78daa1b4436b8619280a3f9a619c04b23e130766198c1d08ba309a619c45908c230ca97dc54709714b0e33b92fa8b7316e46e85209a94e129c8634ed586624b0a6a1c0731a853af67ab8ebd24123b52232d5b90c7a11943238ccaab735a24adc8cd2ad1318e423255eb9a4e15346995599889253aa734c06900de39a2a90d52106364092acbc6432d31531614c82a11751521e36e86df1a25480629f84b8a2af404425b5133866e3062888d3ef2989101e2039486a1eb09a439485aa9f071b64172c48f091a00ba01ec3751f0500eeacc803b05ca00f482b80af253602a40f78055288600bc2dd94b6a13b1b4cb71403bab3200f482b80af25360adc86994432b3200f482b80af25361bdc05481ef0b7600ea811c3350656404a7f8d1dd01865c4a7bcc5370e76121c37885551ee75b9c26d4f698e7613f42d04ecf8b6a35a6b7596a490b3594c22692288f5719dc1bf83f88467079c13982328ee31a142e1823d0cd51dbe11f91388ed71b6c899475782aa123c081474180ea2162217cca719b60e04678435d815a030423a424da036408c83241adadda41aa01dc055007657aa0b3cca50a6a2ba2090c48709b503ae90085330a622bf203fcff11ee501f61a093ad1119000e767876b29ea01f48fe8f0d01d601ac86982d125720af40018f8b222249cc8978ea11ef23da40f3805100fe455c097407f80660af402b824b040e53041ae87410eae231c0d6400385a20af403e90d300063ebc0dc812e80070b4415e90d31d9e1daca7a807d23fa3c34090807f1d42059c0018f792b2e49c2090c2d1057a434c03e8207025e02b482b8e1080fb5c5403e407f8ed6010c84e808e80fb3b3c7728f3d0ed653d486982d10dae1b4403e87711d4101f60cc813101d235a401981690192042487a81210ede1d5c3cb807d00fe10bc0e8824b2d1214b412690428ed753d4767816121a65c541688f3d057a1dac77281310ee23a84b8c8033019204847d7477180ba38423b5ce112e2a53d402e819b8f560632090c19b01d2042487a876b069e1dc47c58121225e3da2b8cc18d032a14f4a795717a9ea434c1a05715a2da384284ec0d51c211eae3d5815e849b03a4065803302121dac3b787710eae01f41268f79111e42747b481211f5d06b609781ad1e795c4e0738474ae2308fcab1409d884e0274210570fae1e33d433f8ba2ae1f19f433d8b7eae1b19dc436570b87be4a8a859d0b306a95276117830ea3af0cc48eb949cae130d7c334502789f6597a186c7c710220c343649026a14b429446157078cea2fb23e2c3310f895c16279813aae0753e48ee4bc9979219ec5e0570188ba1ada65ccae70a5232e2861c36729c50eae86183aaadff139c44556fda976)) (q (ReplayFast.packedGroup 6 0xd2c63090d918ca19d456789d90db644ac42e8a9726422d444f795bf2c16148429a852918b6317c62c8c5d26d22f44197921b26a61a0c1238fdd2b5d2f46895885b204245946a29282952f55345e8434b88ca5bf41a5870121de44ac43387dd152e2bb48fb9317838a295a54bd12b10ce1f7419a91650d1a217c36d86750d1e2a5c3929712952f271cb5c8a972ac22baa877cccb15d20cac232833522564594433868d0d1e1f74664881b1bb7558414e8b6a97a344ac42d902122ca3514346956118c5042e098810a8e035bf415c856108ca1c0408c8bd106961b9c6ed90ef18c9376e380811917a20d2c3738ddb197e43be93583792c9a572a6edd12b10b6408419a95411bb642d46624ddb82321b9c93583791bb51c0623296fd17a20d2c37390ef18ba316ca0181050e0228e2877d12b10b640844ec90650d1a43bc65f8cb50a4a2f549d88b6f065227ba877c85b2042419434688670fba4d8c8778cbd2ac22d9c1949682a1df0cd442d902126c619d4832868d10ce1f7442e8811105a2764aa0971305720ca45ea8b6516d22db42a185bb0dea173436c838709122d8c34192a30cd60f441ec8245048e483c91e816b28692f5615c82072512052ca404bd18696318419a96fd17a25cec65d8bd508ca1d425eac54d216a33025e8d6fd05720d2c630833519622f442b08cba97a3332c36d8525138e2dac232916507a61a34ab08cc8924b1cf4ab3434badfa2f745ec90ef177e19d41a58bd5177e2ab4195912b13de218c2909399272614d43a5936917a2249459693290d1a1a3c98b4925924a5cdc345905d22ca3f7419795b697ab2ab41958bdd0cea5c745e9434b97b243bc5ee96fd2b525cec5ea867506961b8c08c89ef0a4e49ac5e883792c9a0042ad4d6fd2b525cee15c8560ae73053c15c92f309ea06f444655a9adfa2f745ec90ef0cea56a41a5c6e3177e0ca45969737069648e2b9bc68d0d1e55845ed430d864e0cdcaa0854d027e0c3443f5735840e00baa95d0132a56444a9e2c47f0a7e4f12b99c4f92dd14f1689284f92789435e19390d6ae630cb499641218aaa0482b97c5410b555cb61f18668ae5714f41fd5729811a15240c85727866e408488b90b90a965c8cad153658a9a4d92b92d0c10f8a152cb91c13d081d4b9609f852925c95c86b2684b293731cf481f4045808a02344dc571f845e4baaad4d5a913dd5c7629989eea5071a34941571b8f8e4484ae9968d827a08bcb4657158b76239465257138542206a98bcbdb2e162f42941cc592e16318a656c549262d2b8e9418cad15c55bf6a69834108ca1954b4bc3051f655a0e14e881aab532f4c2928bd4a7634ec4ad48cca995b14cc2948cacad031a6c34e80c4a9a7534c5df94d3066e302a965c6dd259559a6297876a901f203c287566588fe51829f3c52315c94e66556852f17ad4e4e556852917a92b8657085350a5e328a570cae70a5a2b827e0c4b7090a120c7dbc207040200ba750d3932732302a2fac5f526393a7605880c103b126e62a392230966121417043f187e20fa64dc83ed07d23a724dccfb707ea3a7a05cc0b913720fa41fa8d8487e33a847e083f11f710b861708192808b151c91184b309721214241839d27ce0114170565da55a16aaadcc547011a064c0a591eb040e0804adc56158232486c02681f12c294f9e9f3839c88af115422b5651a6f249027fbc1b909c12d067fb8c0b06522d02879c89d21e5593608c964ca76b06d49da564d8dae5102904d11f02b1001e0039208a2af001c8ab4741800e1d026a1c0071a853e0e0038f8285cb001c172509d800e4272888c007222116e600385b8ac87001cb7e50c7800e431a03ec00700f921160038844ac77001cb4b5039800e40e2a3cc00728f1420e003908286cb001c1b25461800e5182b1cc0072d01517e003945eac2b001cb215101800e44027f0c0071fc1584e003963aaad7001cab55277800e49daadcc0072c9956de0039614a957001ca5555af800e584a924c007249137460038dd0a777001c9dd551d800e54722afc0070abd04460038110a9e3001ca7853a3800e4e8aa82c0072a09535600394d4a9d3001ca7454b5800e52d2a60c007298111a60038468a977001ca5d492b800e24aa9d6c00727590e260038388a1e3001c8785313800e4c4a937c00724dd4866003921891bb001c46e520d800e483291ec007247941060039040a08b001c82240c5800e0312017c007005d40460039010a03b001c80e5575854254b619581c506b554961c38a4aa9870cacb345481921a48a2a01c30529e94c869908acf065a2d429d8c67d0cea2dba9ccc323064e2b3a0adc15b0a394cf60e68a52a1ff001c04689bb08fa51fc87f8192901714c41c3899f0d7e1b044058036a62f0234a3f819307a24e62941c5252cc946ee117866aa21f1ed441886751072172411785ad0cd543be5ee863517bd4366632863518cd4336373876a9fef0c941918b509c67036c2384d95858a2786123831a93b712040a792d313b6197c18f49db800e14dc0a7932f26760f8c2c8967d27612756a7c90ee939f114c8bf497b8d060f7cb27866d0b7646ea4b8d2812bbe1b4c29d83df2c9e56bc28e494f800e0b94aba802e922f001c1ce959102aa5942488c6d9121b001c7fb44f5840e13d2482cd8328064ca247ac22f2cb9229644e931690a3) (q (ReplayFast.packedGroup 6 0x59dabf9d5ed20815e8ebd18b58afe30aec16857ef86560ca44f357edaf66295ab90c54702325c82bf5c2a1227d30cebef8c32afd3071c5ac57e78b664afabf2c9bf242a239abf1c1c516295f8614d8f8eafbf248c970838f29a95056882805d26325052beec38f29815f6e0a593b500f94c8e1959322a1d743ac0fb921aa9e311f4a7894b0986704646198922afb311845bb54998da25262bebc32306522d0abeacb53064a3032674c46119d15cfeb138e16a29b47449064b1986560ca454d4aa986560c8c5544a9186560ca45484b1595ba073458c499d962a45344ce8c8c85771b5c15d475f84fa1d7a1a5c6fb06952f564ec8bd4ab730464adc56d38d9a5cfab53c6fb2df913d697c84f49017139c4054f7989fa3de276ac6e51da9412e27c904a904b18ec412400b8146002aae5d2e12b9512169708484a80b19d4a0251ef8a7647baaf6c5b72bd939a60358e68a90f1b6ca43545b8906516a9dcc085277157a637896d2ab5f14ecb5343518e4a0d42a36c67d28d9485e29a9216824703b409153a38da64e8a9cac6db272938663248e18a3a71a1c8e9558f8a76563a1d1c4870745002e050800aa75f4ebcad755818cf65602abfc53b2bd155a69d79568a77719d4abf45b1a75e4eea1bdc37b0b62171a58acad913ea073458a57d39f763efc1db8fc6afa30ca419189feaf9f5f3c5aa8325181d5f3e194832316895f1ebe3832b064627aabe6c9ed065a2802be5caab065a2caabe4cbab064e2aaabe3c9ed064e2892be2cad7064e304abe1cb55065a2b4abe0d7c115a20cb45a957c186520cac54c57bfaf7e30341938ad0af7f0cac1918abe8c3b1bd436a861d29815ef61c0837f14b55eee36c9009094e0e6abdcc3351f65518623f9125279e044ca3057b7acb2248abdacc010a562fc2bd9c4eb09ee29c230ec3b10c395ec695d848728c14dee167937b0b995336a669460af5f11d421157ad810a0132bd5c5290ed55e76bce85330a4a2acabcecbe90a522ac2bc2c6d728b60aea5fecbed0a562ff2bbfc02b07625e7215dc2bb2e2659b4a605463986e148c61c5339a67214aca315771a83a341abadd163063532b61bc8cac958f5d6c563832b18295d6e191832715b158ee2929770ab970464b1d95ca855b098c1564b178a522fe2582cb050a5614cc58b4b059a1214bc58252f5af0a4bd4bad5755aefe5d52972c32725c95ea6bd48b070a5e342abd4c52b0a662c62bd3ca21066a290abaaccdd0a6a2c1a803c1b5200d5ade0e096b6868f486ca47834682a71bec182415182a6054428e86d72a1505460a9851e82530b1c245812902a2040aba9cc8d0a5631ea57bcaf72ea910ce219975319d15d56baa8b02af0b4bd45824adbaeba5e1456c4aa3af4e2a8c1948adaaf4f0cac1968b5caf4b2ffc2738bee8eaf0b1c3ab57a3864a304abd0d7a117ca14c45f557a18a5a14ac5f0579f80565e7624491daa9331b5ca4c579b82d653041685799837a06e426f5797af2e14bc29a8be4a3ff47fc299853115a14a3e9478beb0a5e2ac22b3c7250acd2bde299853115ed5afeb5f8866a7bf0b4488f9632a03b4f7c80e5797955e14b455a5795af2a2f8429a8ab0af2b14cc2988aaeac3731bc29a8ad8ab6f586cadb8d06af272c7429a8cf0890b151c08c9515096612148205791995214d45765751aea2488abc7c68b23955e36bc68afb0a4e2c42bc6c5350a523392bc5c5b30dea11fc27c93cf2dd20e3c2dc57898b665ddaa63d4c71c215e1e29a852917c5555eaab887eaf0b0cb45ad57838dc61cd2bc0d78106460ca45a6578196be0c9460c577f8a6614c457d528f8a664a3abb1d77b255a06527f3cfe70762530299ac5d72ec54af6298852717012e3695e93350a4a2e32af6c38d2bd95df6a53811caef7010c0238194aef300bc92493eeaa73122ca9c574b871e5d2abbbc3912bd95dd680884b0aee719e433b8b7aaedb31cc33f8b5eae7b1ca4b9e5743ae8633ac2988d0899db33b4685852d19b933b62958cec89275db424957718a623392bb7c5b329d1473605791cc8927191c37d84930c62333abb6d71d0b660874a74574b8b660e5cba5576b8a5214d467157378c3e54c410e85e10da61b34b9b5769aebe5d9e2da94b6acc74abcb3155398df254e2bb2cfd9038a072c53f576389461b62883c1b5220d481e9038268aec303c4820575fa08216dca74575d86520cac550575b8a622be2bacc5230a563402ba1c52b0a5a336a916d22d0b9d557633d955c95272a4cba18327065a2cfababc02d0036083abaac53519b15d4e2988d06aea3120429c83a2ae9f120436c574dabaa00baba5d01129555d2619d833d01895d1e1948b4886c7152c1b1526f803649baba2d42f05a143c6aea90f0ae27046cb89574386562a4a99ed33d19813106292852b18815d060b58194ae7f1b4c30484e0abab5754259573d8e5a16aab9bd0c7096d48b69169346ae3b1bec23252698aaa49a2817c67f205d5c4e089802ead070a6489f564d8a661494586475f8dee09fc140875eac970864a9344338a5a14ac66c42a98cee0aa2137c26f0865517e172945eab7f19e414e92ecab6f586c2998b14ab530cacadf5435891251829c9c54d0fc62d9a941c0f3023943fe80882a4a1df0f74b2550d9865e4baa7eec5bb257d2f461f19652952f117465347018a9243fa1a5c7012dfa) (ReplayFast.packedGroup 6 0x2e92763ca932f0e2a6cc43963b0a6614945884a9b953614cc2948b80962f2c5c55c47838f0619d433e8b4c96975374b46900c8f072d2c33c8c508bd31b9437397a4832f11742f4414385620cc476340ed832e03b40a1878304652a6e54d852515396246626852b1879623e609852b181d62362988c38aeb35d64c45cd1d0a4a3422c3cd41f1a3e149468550ef93b2046cb89868321dd05d60e28174afbb61e40e597dcb0b7071454f4a0d941a616ac33d8670cf219f464b586796be19d45ad562b8cf61c9a5e4cbc92ba6305433d8c0caa5358aca9457518cfe551a9bcd3792ea12c6ec33988b039a2c6ac34c67b0cfa2d4ac03d869300e2d82ba7c90d2e9d601ec349806b1172924c338adeb113319c5ef902315dd51ae4fd852f15050abea70946b0faa1a343e382af2ac54c9e99383df2d492ee6194829d265244fc40d868f1771621e33c829d0fea44fcb0c588586660cd45dd58838a9662063469688b0ff227444681b906392136194884cb0fb14d403d8794b0f7375c09a8db2ab0b56148ff411d895a04728c5c49d231619a2b77c45b271d45e68b4852922f20cd419b96eeb0eb27142c384090a3152b629b94acb0cb2a3c4e38a48b0af61645d4867517455f36be689faa8a7514c6d357efb0ea6192a92d7ef26e12936526952514a5047608e9812afbb19f433a8b9a8caf170c32b577582365dd2506d8570cea28321cbc3972fb95bae2dd96eb24e219ba5d7cbaf066e0cd46064baf975e0ccc5e058798cea19f45525187a30e10a232bc90d0cae01d4c0b43af875e5a9297cd2f905ca146ac3bc68f151961d61928329183561ce5248323146d61c60a7853d091a0f8c28f510981864422c37c489252d61965a7832316c15f5e33b867519495f0ec3297c31a7d41e62e0967130bd195e48686630cae02d483c57d5afae5f52b67c6eb0e6a5b3c440586d8b5e172ac03c32b154d5f0e33a867b19f55e8ec038d050a522c22bc3d7a32f0d52b62aa84d8a00752b419983351761092634191d9049219a2663d003198d2c6658c97c29fbf2a3c546957115113e567ef8f95044a3daab17c67d2c5d61ae36e86df14d961a6196832915bd619e0e381c51925619633b867519e95fbe19a9796af9b2a0c0e58a48af2b1cec38d56d5adaa19dc33d8a86ab0b0cd4bca54e3a9c65612b22c2b9298259c4b2250738dba41ca8e5d7ef2f9943be1c590ef2395618ebb28a44b0c33cac7a786a91e8d591636a985f29814dfe14696449fef11449bf44c3898614cc29289f28daf1b4436b81bd1fed5b2e37496ca9b93372488850798b82605c83c869eb0bf0f748ec585d8dba1b7c6884b79b0ba19e433b867516f16176c2e8ba10cfe33cac2ec67b0cfa2df2c2dd8571421616633c867d1a7d615e33c867d150d61561b884dcb0a712fc17e58518402081cbcd584fa11e420ac26c325234a5362657d43d195d612e1bf838116e561261bf838119ad611e2ad85a2b08b0af4097580f8096603a905c54d2415610e8e09830af5f01c403b80a9016e5ebabf3c2cd2fcd61063299342b07f381470183c31bfd60f6165967eb07719143198d408a271274289866cb0731a144e25837865a534603d94d0b06b414433458338bee131a846c6f5211a55dab32c11b2cc951560259454b04f0d9c84057319c0a08946f854d78a0e390a9b3c68323950f1ec139731078e0f2471450ed8b6a1a044224581a9ae43b42c04db7a6ce36dac18c5bb305535de6bb8d92b05f16ec263861884eb08142d9982a83cf079c13a582d842a27da9b3c86f02624d9ac15c84f286a00bac14c49d0a26225a118c2312d494d9e9b38da0b04f5cc471783c31c915fc6015839e92474b84bf88922ae6338ac72283c51c9d331e6698cab08ba331aaaac5470a920e62a29d5551b79294652b8a4b08ba2942532c5352e61297e5328a8108b6297a9c3c1f728a6558a6dbcdb5270e36dac12c65522e24d0ac04d4c13011608e32a934294cb11642308a64b04307dc9a1581f8a8a10a2c0ed28306414d069a08e12b0371054c0b5819ac8a19aa124c287049111be23796fcb02f19ac336807712196056024977cb02701241cf581184be0c82c07c5dd28ab51541cf411d8056006c08e52f788da4bdcbf9501d9bfe0edc7004445888a1692367c6d30d9e4072c06ce111c2e0f1470554c7a98e385abf8c4ad07165fc2c05c39108d916f636a85bd0b7e6026b8982d0b00f14cc2928b12b00b116467d53ffa7fe1adabfdc2d120c3011c830480d8e5e176c32745c78dbe215441883810b8e1b14406400388da000a6fccde31bf2377ab1dcd030a522c1aa3ad63b28e95daebb58af8af972a6c29a8b72af935f2429a852715395f2654c852916e92b0ebe485350a4e2b0abe4cc2d0a522afabb8d77118d614a4568578795a614a463b564dac9a33fc2948b02a3df0afc8f794baacdf31b41c38c78ab275e1c557852715652cc6598852b16692ad655a852917e52aa655497c895232a44be552c980ea01c4964483782aa0c820e7c45d0cee59bc3ac88370d6e564c138819d039d32b644581d3020a32b2bd1c5332ff55dc629a852715a95d1ebd183232e8d5076bb8941d0a4a346abedd51d2fb600bac01c545072208141069156b0030cc486f57ff8a622ddabfec52d18555fee2928ad4aff314a464357f7aa2a4102bfac321291e)))) (q (q (ReplayFast.packedGroup 6 0x155c6264749847e48744bd89708aaf03bcaac85bb1a69070e24381c28a9f148c559447797f22ae4600854d08ee288a185d12b10ba4cb44f786751675070e47292810d1a52ca077d12b10ba1f1c1a195d3003f1a3411791e0802718f400f86850b8a155c00986e30e9244ac42e885b0f8e408407790370d8e4bac561822f2f7e0c2cb0897a481df44ac43387dd10ba1f1c2e28013003e1d248b2868d0ea210fc2ab87230cea03bc2f195612bf608bc5e496f306a6067406782710d321f440e1854f0ade2abc8508abe838726244c3876881df1c8c89588630f461714009801f0e92070c077854f178231c410a82288a9f072cb7940ef8ea2153c895885b0f76218c3d19165087e2abc46a8af915a2401410a8697123e526c14f80ef05b5070e895885b0f76218c3d185c50026007c3a491650ea210fc2ab898915ea2f946758c6d200a085434b960129360a7c16d81c3038a03be0778ff4803f18f42e280130aae5f0450297a52f2e54949b8912b0ace219c00f8b76940b171450280138c7a004a57dc23f2ac21a741a34013802619ec371912b001e217442d882d20421734561837f2d4d004e00985570cf6448c89588670fba2becbd28a9315460ae47ee4afb8a5a14d49b8952527862a7a009c5570cf62bc4bd280130dc619ec00786ff10ba216c41690210b9a0e1c2c48ac38d0a0ae490f823f21b1155e31e903b0aae1a14371912b0e924dec42e885b10ce45943e390210fba1a3457d91ff224640dcbb592eb2ac208bc5614afba07619d4c578afb18e654bc8fb537b8aae0804103853720761a1437d874922ca1d44346854b2e5a0af4ae69440a3ff1b8c4f790372f7e16b4c654a99870262f23a4c207065e5b8c5d7455796f240ecbe097a50a421b8c895885d105a2a642ab97712f925e34ac983350e91155e2e683792eae1bec2ab84812d6a00849bd908106961954b9f4a99a3fe5ce4baa95850e912816be0867d30d25b7c54c83352c02071450258dd95f2298c6dc8cdaa07718f433d912b10ba20b42e6837f0695004e33d86e32256217441685cd070e2c6481d83f30025632e15c823f2512632ca47802b02b1004ebaa80132e7150d60159434afeb53d4b0682b92fe9636e08582deb1b30f44117866eb1af221c832524dae66493498e58d5838a4d82c5bd8b72249634e33a8c72b1a3124c4f758bf8d1a57eac2fc5bb29555f2e29a97a4a81f1a3ca0752df8a064142805c22f201540ee33d89ee83931b6c81183352086070c0e498bf207609c421f92deaf7b0dfc6594a6194c229b41be8a52949b5ef45265269a3ea12749345739af9614c42998a9893b7276c3f156e384125b8aa07c627281d4be629e92f8a1db4b748765499856e5262a9cc02b2a713b3e3408ece89071704c2f42a589060a921d5c32707551b0e19186c2a86b009ca1a562f93b25ce2407c529101d4ee62a493b8ac2b4b84b0a45ed80ea17b24a7d62f129d3b3e0618ece8e9b139c3a658cf8a9a2dd2c66c29b205d632eb29885907c95e96bd2876ab1931a3c96158c7842257f2b18c3870b99119e1388466ac5f01cc03b851c940b58c4b178a04b18b4b5424094aaa7a714c4275837d27a55a7e095969ea48319e433b8b528aaf155c1f09240888b11142d543f9a5860fe4aadc68d2ab55be633f8ce4a7a71b6c3fa885d27a61bf2aebce9d0ab6168c22396f8a4d31be429b95532bae49a2c23ce9d308d438e06190e28b4f169c25d85aab1871344aff55538a6e554ac5fc6db0dc621ea5f3d8bf17cd63061179562b17f19e433b8b2e82b70f7c472853b2ca65a9422980c102b55fb629a840095872b0cac9409d87be2394b5287ad088e0272bd9d7ed2f6613bc65a58bd89d6074ab6fc67b0cfa2cbab08d6112dbd62ee5cd852b1711126e14c849ab1731a14c21536d8bee4db2c5bc2b7263a170cb8952e3815202d415592e2b1674b7482053cb80ba0184134419fa012067a303c607279547e619591f8a98b531464f94c53165502e194940ab16b19e414d8252b13719e4c4d520985720c84a479208a7af14f40a693d6ae43080410382c91f054cd6296852b16e50ab602182ac890b5f7c24295cb05924cd23e2c3230f8917a62f492e892470c1449197208bd317a43b552c58dce0ac496258b385362d824cfcc0d181e304c4cf8c1497cf2cec33f8be695fb62cc589852715f962ce29a852919cd427636a909cb16319ec66e58af8cf619d45f358ad840e0804c0455158a7e5452c55cd331642072c64c58a9b0ce4e0c3b5581ba23e606ac4dc29b24712dfec4d8b7f0cee2ea2428c8510eb141f6150907c8b8f18dc2e3589fb13e2b7c1938c1ab14f4084a4a484d8cf2213280ed01d1c055f4e11f97f4ae7f5cfcbe954a5a13652940c858a58dbe31ea674c45b19d1628e592853519f161dec3b8a8e896f1b4c2e0839d096d628668984e91a65627e195832315995eee16597bab13b19ac33685c107c9626e33f867919f56266a53802eb12f1874c215895805e420c07884daaa5f0714b6a4a5faa5e374a528ca5f14a1624e1c7971295872b0c8069770a1ff046c87f9712a49b16b49265887921a4442b96d81700ea2434b96802eaeeb044c08d802f20125dd20b2d5712af20592c2dc1cd30b55d3e96a974ea6af4d5c292853119c55e9635f9072ad1b114cb525649ac921082b1dc6750cfa) (q (ReplayFast.packedGroup 6 0x17045e897d2a5e314d4af752e38dba5572077c3330a9a03bc09f9510a53b11ec94e480788fa52c41bc83d1100d4b3637992cd0f031cec3c052cda5aa0adc05b80b30de613ec0fd847f0ac61c7439586d920025b949cf51ffac7208047c1519988aa505a8c3cc910a5631fa763cec7170614cc54f51798b5a4782896c4f309ca28f287dd18708d941b61619534896334dc2968cf883b713ec0fd847f2a721ca439584b12baa590c48681db06ce2abc98344b98c4a1b7433a906c822f0a94a5a8393022e12e21ced1b1073a12d2870c45b282d436697893288b8f19d42e3506d88c2414e34792cca02b4cd4bff8b82885f171421783872f79331e6638d39300a334a7fac5452c92607a7ebc68325020f7c5574fcd87a24762763c52b2d2535f61ec9748939f4efc4e74d7191c242f4b274d35ad02478260bc201162e60225e5c48b2de12f2603a807104d12f0602e910501c303842154bb9847643ea179c6f7056e58d4bfd80f7250a0bec2ff86030bf20bca01ec685007a48125d5c10f29e12ce61c0837f18d12c5e2a2848307160f7412f842895f314c463c4af582ca5d0a55dc68327120aec341838b07ba0e82555c39f302650da491c6830026152437d85c51556248c04692e3157611ac32a9105209e26ec0c8977b01e62434b819303059e608255dd2e329620f74182985092472aec00986fb12452aee1538abb0df617141828655291218f4bf097b2959315240458d7c9577004c37d89230df60c1455d86fb0b8a195431e8fcc95772aac341801315922aec2ce903e95932aac3418ac900252aee37d83051556004c2e2834b0caa446455d94c7301a022c80a4ac98b3240fa55dc6830a9241b4215920307ba604a042c68320da19a48ec80850e812abeb46866895571a0c00986fb13712aa61ee802e95234604ae24a058296605a4e7cc770a4631e2209c4770da6104a4b8c6830a9254fca3f83dd30a124d629e9493129d19362a3811928b117a63d696b08b131a0c993455783c64784123802e8a9f457c829447787be4cba209c54907be2394aef814f02a2273a185d2eb0b91073e432882710c61d2c42e87df117e073a15dcaaf2a39070e158831283531b8c91941638cfa41ca077c13f21c1004e31e86fb0026171420980ef05722bec6b886fb0b7634d4b2740ef882616ec37d80130d0644ac42e885b102240840e181a90e7a0aec397978f0a4211dc0778ff50b125f1457a8327182211ec4bd40efa2562174408880513de03bc33a81630aad0aee0d481c3082616ec00985c51526153c07796170f0627ba0d4d12b10b6408420985bb0df6171418585e9155228142f48aa920321c94391830b0386104c2dd86fb0026171432685650d06470419b8c11126a24dc0d4900328c25ccc1c582ba835344ac42e8811100a0f9c54c847b03521a34398944b254517a618581c32256216c81086e3082616ec00986fb0b8a25c407785e9140b281483245e9983230442f48aba92e30c2c0e1912b10ba1bec20985bb0b8a2a44555864d940a4592185c1c32256219c3ee885d082616ec009868323821b742e28a9320f20c2c077878313de3b1c15d946086172a4c0e1912b10ce1f7442e830b15222aac86f8b168387104c2dd81c3002517a633a85292261104e37d80130d0617a4326873d20ba25c415c921d047e2ad488491990cda09fc209876e92e317a400986fb0c9a1cf482e85212f1e42a437186ff10b6408442e8811100a11dc5648ff5219a19d42ab897102c52b2632680130bd21bec39e90a920ba148423b86e30dfe216c810886310762eac57c4477955211da326c5e90df6004c32682b90e923f5a326c6e30dfe216c810886310762ce4326901917560cac191936315912eae80c8bab2c4635141938c168c9b2ce400988430df60d042e2864d17962be637186ff10c620ec0098bab15f245945dc86750d1e5fe43b54bb99936556460c4bab9dba0cdca078c189673004c42186fb06821b8c37f885d0b8a1934548969715572aa48b4833317912a4636e8bc5179a2eac55586752d3117a637d86e30dfe218c41d801316721cf487c8521061644b400986fb16721cf487c852106164d9c9a986e30b8a62a42f483352fba5802185ca910615153e2a7830a96731bec2e290d91ae22f0437d85c50c9a0d045e58a931782436437186ff10ce1f7442d902110c61d2c1858b1722f22ee46a28b3897970c14bdc4bc1a1b21bec37186ff10ba20b42e2864d0026619c5e58d71178144b6420940f15452f0615386ff10b6408454983410ed645e45e08af91f2e14a414d8c88a1b3210c009503b85763f727facaa906560c8cb3383352a822b127ebd7d3288135c69048d35860a58322f5cfd70bd63db25e5cbcb0eba2caa638cb4b11ca1f3c34698d69803516c24080212cda245a57cc6e70dfe216c8108abb15f2588a5e4cbbb176619d437197aa97832cfcaed8af98b7603ba57ad16915aa55045554abfa0ca620c4584ab5847e0d1a557c2470b611ffe11b80c48673044cb3241a9a256218c3a591651ae21abc9d083390352154406987fe940b1a34b0395fa931f0ac434698c705b9261e346956092f7263caad93048a9f2ad4297854e92e344ac42d87bb20421b8c19b82b101de550416e85bb042a34a20b1c6e3188a2b2c61e854d2dfe43840b1912c88ef27bc33a84768aaf) (ReplayFast.packedGroup 6 0x1c746678ccb0dba404c3e193b108aa201ca5883df197d076e6678ccb195219ec52b871d0dba31940ed94c315d9076e35f8cc514ae31940e68ca90a5a333c665867b08da1c7436e897f24f2404c5b78f61184e0ae485d943f07321bc4a95830330a2076c79b8fb926560cf419d826b241a0fa2a95ca570d7e331485d8cb509d231940e6871d17ba58bc3758cbf253b15344b2527d8d7e33140e5852f199e332c36e934923ee408c2a687d30cf632fc8108abf19511afe63284fd0e761afc8688bdc8d7f1afc576832b0e760b4c52b81c52182152c9e286bf15da0cac38e8a57038a0d543ea8ccf199632d4ad4867b276257bc65446bf8e76559c35f4f6186463192203c54323ea155420385a08d7f150c39d871d199e332c36e8ca90cf6319435f8c27238e0c8c5ee86eb2bd213f465a85312a551afe6328ccf199632a433d85430e761c74af494a309fa51bca1f861f28ea1afc194959b16dd1afe36e952b0d7e4b2a38ec71d17ba0cd4632471d865e3d84613830303b7076c27d81db09c61bcc15f82fb14ae31943fe84c5097e33140e68cb5063a04f494e8cbf24fa5fea0edc6f3057e0bec3c28a5718ca25fca9f871d198a073418e81b303b632d42748f3f03ba09ac2e78563197e15347e541dba70217e40ed4f61866631926f2d3a52d8d333e6f28c652a5e2f74be082b922325a741048b6f054e0a649a18f610c92085466757c1aa5e0d04be097c584120a9abe0cc652a5e2f7419a8de51f0e0a64bb3c20916dd54be6f2897f1ebf0adc102820d1ebe54baa54c6eb05ba52a485c530589d2222a6f2c97f06061bc4bb393050e5237942d98747059208144278fe0aecf0c0c3248de597ba333c10a8c6504121b2c88c8b6f054e0a646f2530586062f743758c65066a1bc452b87172da2528c2718cb5198a073429589650a9a32fc24385b52359471e18187fc8af31a3c37186fb0ca652848e382090696332c2bc85af001e32a28e3c6e318ca1bfc43387dd10ba20b44bf8b6f06521d7414c881b19965da45ee4579856e1b8c34786ff10ba20b44bf86f90af22dbc3ae8ccb2ece5fca2bcca5712fe1a34b5b87510a965a2465f854d198a4c1465a97b30af2471c57656b798ca0cbc199921d184d471e3b881e318ca25fc5ea808d02d6309cb5b804c8af31b8c63286ff10ca209c42e8805238e4c8c0e28533197e1cc4199857910861d2461057bf910e5ef63ee90dea85719f4a1557b98c86626a01ec3030b761bdc8698771007a011cc4c51c5a8f64712bd5cf57192e0a6c5ad579785322e4abcacc67066630a2a82c20b040600ba700d505025d37b67008e3b044a37b2bb2ce232cd737f41128de8a217014c037843722154216394966a9fb3137426f848721093c8e7ec9765038e323a58acb15038e5f8c6484e159e5608947914b97972e072c5ad4dc59c2a141c6e2576d89265e92bb5c1351bc55ce6266886aae6359ec20a568b810a104a04ec53b0d06056c04e537b841a0814c21401f8cf20cb49bd801f2061577e94486d52ca511de363900b25d5054636f968a810b14f434183df08ee577c0a886d3209a0212b03d1b91d9e49c29bdc32d26f5578e32295e2a52b1b7c94a55cfabf622262dd960687ef1b7433f882d0f621fd49b783f704b1218619188548bdb14ec9a3814f24fa218444481912cfa17b4ae74d358b7634d2b7fc6270b5e17cab78d5b52b3a467cb0956e5ac1a49cab58c04304ce083a4bdc85d10b62044810897aa62b1bc438e4dbba94e4104166986e862b0c5487b4dabad625b945004d8d9b76363498a81371b5536366c68d90adcb0a8414c8a10adc75b8c150829b16a95b8e5c4829918fd5b7e50f833514815ac614d8299148d5a7ec3d8e20ad2f09941535693883616aaa05c29928155a368a0936116dd588e15391dd01ce588ab3ad4192a35456e061915aacdb60b44f456659c4236640998db2a0db06548368192acc753ec05f90549b5f364cb249731026636bc1128dacac93393c0998dbcac47030cb3055ef8e7640b2aedc0172fe1573699583e4ab8b0c6c13f8346ab671914319863f1a75564ead385a2ab0b150487c555d940628649f08a38aab709ac720502b8d0e40aaaacca5f28a6364c7928225026236b2aabd675038e071462f553f8de65e52a9cc193035603725becb7d08b2116c5cd4b7dafb22df234fc4470d3d43265ad90c9172d54d6249916493cb37dc4f24ee9a1a6011c1028ee929d154be7749110aa4b49648a48268a17f193c38c4f5f8b661bdc15b8f5f0e5252dc7f087469ebf192438c4f57853242fa799cf331eae3d7c3548f308897112c2b154e5a55e539418d50afa9764442774c6d30b6e1be4a5d969f005d3af675e8ee89117222c912506d835653ea445d0af11153fe637c906c8be31ba42f84ce999d2117465245e98bd23fe2920d2412ed936961bc8da497970b0c5e555118de61cec38c54b389f2597a3c0c6f30f01522634385b501395166aab8734a89718acc645441845e40c2a0bc5b530314f9629d83df2b654efe6b292b2a0a7118482953898b6a239295bc6790c5a1a3c95b537b8cf24ade95b93f0a6e315344a35363939e0a745c649478aee251c6fa5335a7ca50023b2c68f0ec94cb60f79662a0a718ac82953278bc2012c88853078a9a32ea1cac38d072a52ea982d125022611fc9e7891097a3))) (q (ReplayFast.packedGroup 6 0x34f2185ccf9003e350433b80373146332c62a8c9d164a0cacb869021047e1a1413f8cbf0b6a02bca7c920684ff007c64e8037164a0cac6658c551a7a2b0cadd9072832f19dc0cb401f806e2c9400f85331a2e14a469584813146277c9b4827f022624347eb427f854e32745d38d41053a09fc01b8b25003e14cc68b85291a56628c0108cd10ca60e442548ecc84ff00dc592801f0a66345c2948d2b3146332c62a89df020a00841c88c00803f2e9c64e8037164a0cac14c801f19f209fc3ea87b129a109fe64e8299006e2a34592401f974e3504153801f1a7a327414c8037164a0cac6658c5513be045c36f8d5f1a2e0b3cc0141178cf2271c9fd9030803f327414c8037164a171436e902f003e33e201bc1171a6e35043598cf908ba00dc13f8c9d174e0a74194830b1a7a19d436e84628d67045c49245b7a3e221c2231d5bb256500de1858d3d022e277c39e9567006e0de423184b18a8e04647e040379a82045c69b830b2b7634f433a8c9d0542332c62a873d2ace33e4b808847204221244168ac3006d0c2e6a081171a6e332c62a8c9d04122e9c1948679053a0c2cab1868d096233e422e86b32916214a258c681022e26e2185c22f1a8208245d38679193a0ca434081170e7a47a43978d170a421b7c42a87b5107109fe08b8d37199631542588523082634aa11bc2b902966044a844117822e082464e8ccb18aa045c6a082b9041a277c5d38679046e08bc102940b065e0cd4a8e8c070b6e4fba11bc23719f2332c62a81170572277c190814b0ca65fca11bcccb18aa350433c82b9193a08dc117921b06420cbc0a78d2b0a4e50e436f90b51a2d08de6a08679193a502c6658c55022e35044ef832f19a61794695814b046e1b7c68b81192a2a410211bcc9d06520a848194117993a34f436e811719f219ec13f822f046e2e9c1948299281640cc6698d2a84ff34f408b8cf90cf61b746658c55057232744ef921b06420cbc0a7814b1a56149ca1c8ba7040e2f54342890d26fd045e69e8c9d2ace3504add87290cea045c197827f174e4f0ca0587d50fa608bc4169021061509fe6658c550572150c4ef8207011a542411b9303291e080413f8978846f332c11f8c54822f332c62a8d411a7a32744ef92f324361794695822f048e052c0a381171a2e14946b08ba7040e08dc4bc4d618cea0a8436e83292061045e2a189df09f2045a669c32f1996315464e85cf066a301a667c1151755332e6658209193a0ccc1918ccb1a82437c3e990210faa1f1c4168d3d2b7619d42e4868508ed332e5d38c9d2d061f543d887d32042277c6a08839045e332c2da95630d1a4194a748c0699973274b4187d50f62350441c822f0cf20a643ec874b105a0c8c69e95bb28560fdc2e4868d22f233e2662cd612be532fe344823f282d32d60e393049953148caa54c658dba6332613c3910d0e15140899736982f0554bf9401f9a820a6c33c832d1a7a56ec83985ad003d238e471954097bb121c4884a8daa5a2a325b7cab5243e0a345ea4aed979e248c5db4a578f5a441226bc4d709be122c8c4497f85720d1a351c2b92b8917fe2ff95c6806700cc6d3424d8e460934351881a92fb1b4c36a8102914b36f46d685e71b7d18c629d88a5253115fe0e3852f0afd17b6ab1889720a256822c6c6ef2749076e33c93f08393076c66981c909260d2c4bf861f294215e6a00804b0d0208147f39842839331940ed8cd32256219c3ee86310b1a15e40e485ec92f311a4a7841c983922bb42a18209065e07245768333184e0cd45ee82bf063607c418e814b12fe5de4bbd81c12d1917b62bc81db19a644ac43387dd27865d9a2bcc58d03b6334c89588670fba216c810897d12f20d2c2f68c27227e498c998833305260a7c0ce9535087e1da43e886990bc615e22f6c1db19a60724576858d0c62150c89588670fba25fc2f68b6f2d1a4f0c0e0832f2ef65d5c15d45edad6e076c66981c915da0d2c5ea868d2a69163631881db19a644ac42e86e303922bb439187251ec20ca46138b6f0412332c1a58a57182e32d4bd9924506f250fc23e902d011a167c2c685ed2c8e4fd465f4c1785722174416924c8c63076c669912b10ba20b40e48aed198a1cf4318872306522dbcab382091952332c4058cb50e3b151c08c96591b3918c60ed8cd3225621743188cc510ce1f74104968d039a295a318c1db0e7a33140e48aed19964b8cab38ca88393076c6698c6506560724662852f03961c744f78c172de65adc9d841c983b6334c632832b02c225f44bc8ccf23f6187c2498465294218c45ee81c90a665e44bc48cb4a3f7333c0ed8cd318ca0cac0b089ef0a525e444218cbe999f076c6698c6506561c7460b93b12d6e4c5cb794c1783b6334c632912b10ce1f741958209262e5a3238ec1db19a61b8c632832b0c3e124c23294a117ba16d4104833516de0a649a586bf8d1a520c1f4c1f72ac5076e8fd8aed18ca0fa40ed86bf198a1c746678ccb0dba25fc93e91f917ba19cc9d88303040e305a8fdd0bb07d3319452b86bf198a0fa457681c7196a13a4083888b197e076c38e8ccf19961b7493e91f917ba4ec418190d30e9256ba1f4c6f10d7e331465a852b18ca076c2a48ccf12fe0fa47b08329184e2dbc15c8207011a54ac8df91fb06063ee6995985087d31afc6628a5718ca0734274852b03b6) (q (ReplayFast.packedGroup 6 0x1b52366c01d08ee15a4076824b2672104c438445781da1b3423b97b5053a15a499c87210e4a22dc31085af105a51b442480790d060f7c22b86b68d9b11dc57c455788ee2fbc2958bfe88ef15a400e89df0d9a26e423b892530f200744a2856906064fac08a810f121a155c3468f5f139e03b4392941d2c1a50ac90d8853065e5ef223bc6cd30f2273c2b480ed049600742908721060e5a0c19990790faa1f4c41687c7204211dc9d589b906065354968941c93bf148400e8569257625e65608683164a26e23aed31f0eb915a62b4897919be03b414c8cfd003a277cbd084932256219c3ee95e5227e0cbc58249df92f2337c371856901da0a64392881b0fae217c96d8cec92f303b42b4829919fa092c00e85210e421c949eb93ab164a5e844ef835328161f5411787b10f8e096403c855912f2537409e8193054e0d04598c2cf1f0d2c963798303056e434c0238bdc962b1bb419a868f26952c162e7897895eb5ee4ae8868d10ba1ec4c6093c690e30f7cb0346d587be5baa366c68319f910f647a93c688671a34a154151811a238456088e50ee21b543668fe081db00740a8843d086621c466f8cfd01da2bd42e7832f0ea2152c27a4af582a210f443889790ad210cc1998cfd19be00743a891650a961a343b88207126903b64388cfd0a0615a40a88cdf087a10cc00e81610e4a5e8437386ff10ba216c3e387bb0b6e25e419892c5201a5374aa880ed2c0116de0a7823f0b6d21c60a8843d0d1626e400e4567a256498c199885d10ce07043e387dd2e520d4c148813d293a4c0a219c01d0866337c34589b8886710cc10497530c6a461a219c493086633f41048923283910ce2b3863d0865159e2498209124600742098bfd0ace2afc6248af510fd10f60a8843d003a2e3480a841310e2540c1998b050a962c5459898812a692c5694086d318e12c160a8843d0dc600745c69015082621c4a8183330e6e21fc3e38af116962cc2578c4930ea110f65c5852b173905460a8950315e22cc4c5d8725003a10f480a841310e20cc486f87d515eb1f1c5a54af182a210f400e85210de64eac9f58303022a043c5788ee9090e41c2578c2b72f612b060a6848f2b21054621e8521003a054495d8209158258bc57a8af1162a14ac5828c3a962b08245828c4895e32bd4578801d02a2148495d8ac12c5e2c14c484af195ea00740a8852125762b04b1787210c722c541508af0962b0074c478b05811a3fa4345875f040e0804346972c95eb00740a8852125762b0410497b517fa2bd457ccbc30a562f1a57ac01d02a21c84150863915e302341ef88e129620de48cc4ac1811a3fa437982b7060608047f0985107b651fa4efc01d065e0cc497989788ad353fc57c8c6c82a30544219c2090865054667681510de6148495d801d056e0c0c2b48af492f325e4c468c2e92f314acbfe45698de64fac15b804723fd0546676801d0e4a5e84375962f12f215a42a5934d29fe1c843928c6d02a231e22b4d7a1003a33b4b178979068217142b493d108da0e647ed8fd508c261222b4cced2f420074b17897913be5d0c37786eb0a424aec3428e7f0b7615a444187350d1a57ec3348a8d83ee0f8c10b871130a115a631c872110621d2c2e68569309232ba2b4c7210a5614b42b4925518d1277e00e95451a8a0cbc9798979866e0cd4c474963836253ea21ecb8d139e10f44b1832f066a553c99c4963b0f2007467e8209283a023434587210e4a08fc3b7829106a61f543e9882d20424bac2e482090c72507221ec521003a2e3467e868b0e5e0824a0e808d139e1c843928925066610f4a0f852b0a460a8431c90df07a61f644b18d00887b273c5c68925003a33f419985210d161cbc104941d011a1c84392843d1a160a8431c90df07a61f64c4589638e961ac434689632bf510f64e78b8d124a007467e83330a421a2c3978209283a02342928d1f054218e41e98963311662fc21e4963847252949398f870e223e5a21ecb8d139e149468f801d19fa24941998209283a1a2c9819571311616eca7c8291003a33f4104941d23ba18e423e837908792496620946290e32d142958b488ebf1bac39283370e6a5c6c43f401dac3e00749478335264a2bc439297a921be1b963e99021157d0076438801d124a56da00ecaf110e22c14bd487210ebe587424986e50dfe218c3a5939d08aa4c9400e8379212d21c63af961d09265ea457893250e4221c4adb86e324d640dc1bc85ad1ae121c63af961d09265ea457893250a421a1c4b185b310e20a6c763820b23de4c6a492caf1264a16d404e487195e24c9439093a10d1a0f7c90247858e7a4d4a3afd7a9124a587c15087852b6e18e43798af1264a148418188710e323e3c394875f23ba44d41ef8426924b0c0c3c297a92b6e21c417993ea90e32c144928ec72c3e21c456083d2924b10c4582487195e21d2499247858a424c9457889632f521e141ca830310e10e5634386f30e8e16cc1ca944490e35ea4b0f82a1160a1a3c3168fcf2b2a3e3a3c2c52115e21a1c397961f0de619243878711160a0f4c1978ac1057e37943c246b38de60c0c85f44a98dde1c5a231cb152d090c2e791986284ff52ec17f4037a5ba541200fc0370412007a01bc30b003e327401b8b250656332c62a8d3d1a8219d43a48d2b0a52552443f827e8617007c18586dd0412) (ReplayFast.packedGroup 6 0x74e62481d317fe25042f841d3984228bc6098c490c7e313c27b870310ba21940e9877d079e0de41bf8c2f1522041408c96d702750f3e6278c210c7e28bc27b870310c61fb41e78c4d0e7a116c9b38c2e83a728bc27b8c4904b6007498781d318992ffe609830317fe562451781dd2dae301e88c8dd497ff0c0c6108c4904b60e045da91191c152ed63798ba7856e49924a0cbff18922ed46098c4d0cea0a8431c89410d1a2b163589485108d250660386850b762ffc62486ef18262504335866903ee45d430a836f2a520d046108ba706562b1485d985104b61c54517911909da3882603d74717fe2e9c6244bff8c9231341048b49054e304c14c8bb5066a0d047cb8bef8c8a30825d3cbb5189a304c1508ba7189e1b9cb5f92da974f2fbc5d3952906822ff688c8e0897df304c5da8c4d054219d436e8b9c8be3313431c8bb5189608542d795290be12e9e5178c1321762b140ee96d706562fbc5d38c4897df13ecb2f8c21185e313432282a122cd2e9e85d8c4d18260a8431c8ac506562ed49b087d90e9619d435b84550d621a3436e95290682408cc308f4d0a425844153871120b92e16347862927412e0e1998c9e839f05fc8a6416f82de073a59bc2a125d912a632484a88a2f1c9c95987dd08aa0d6c0e08f4a839f14b40e7443b966e5bd428b4439887610e421f8fee88773fb421d8ff2966f27ec57784ed16112c0629a867f0e8929b653395a513f509061208d7494430a94ba642bd857a41024bdc5bb237521a6b4095608bd713ec98a407f80fe1cc42f5420b832259f406d8868819703240658f30840716d4b2982030416583c1f1802e921711ec4bd4783b13a44249be449f842a15a21b1c33321bd0936197921d176d074e33a86790ce61c8c1b1890b141a2de45c284ef0dc64b6c42e8867100a20443ee98671eae41f412690df227e54b48648b37065e1e0c55082b724360c740428147048a04f45c78469241e36940e943638cee19d439183630dc64b6c43387dd18de0a8486f913f065e487461843638cea0d8c37192db10c61e8c3218b8318f50d8e5108a6d0e42496c42e8805102229ac43387dd06c62e9c1bc849f020a2c025d3c499160326ec0e08b0089330b3c4b8436390ba20142a4872106c6041424c849f08f20de4a9e947f07b60ea6167985086c72174402808d0e4223841d4854923d605441b1928094d711ec6564a21934a29ac536925b10c6219c3d187dd14421b8c33a8ba7161a32140e28b00974f19d46dc8ad90c862e0e150822c960319d439193611909288633a925b10ce1f7452186750e460a8412690df227e2884197954f146129b633a872309de1b8c96d8a4310ce0a843ee913f06a655345184a6b8cea1c8c5368b030dc64b6c43387dd31aa31ea4d2d0a90df6210c39e4999892644ac43387dd0e465af4a9a46e5934a1a8a2b3c08904d109962a0924284b731e468586e5170629ac2b383030412341c15b820121a6011c3798999003a2e9c132915b04b6098c5f58323065630e4580831b1aea5e6cba491dd2656402486e83f119ad2fae15086390cea55243cf87d5044e55e486f4bdd8d1a4d2a5a2c7471c32012c8d04a6b9a161b945c18b450dca2e0c00e8c7917d60a8433a86dd2bea30e45358bc784b61a8a535cc79054229ac5a586e51706081c1008999059260c25d3cd0b0542159c5c6c303169744646fd4a6b9a12342c63c86e5170629ac1e9832f0666553c61c4a6b98f22fac68486e51706082468386271a160a84a1d88b68acf29ac6838d0d0ace248c66b867b17d631e419a80130dca2e0c00e863d219a4594191868d17aa30e2535c6e504122e0a2b3cd0d18f21b945c18b4509262e3461c8b4b24c600744f786e5170619ec66b856714d62c025c6cb4b0dca2e0c34284931332007411f954f065e44ac4f7953510ce1a343ee97110cda0d4c68382910cf61dbc66b80871af92d2e3728b8306560c8c5808c3917aa553c346832f2a692d161048d068dcb31e45a28beb169630e4198801d0dca341c36e8b8d28711b9614c8b4517d62d2c61c833106521bac3724b9d803a4d725a5cd0b003a0ca412582a7053a045c88c8d46968b2d1461c8b4b1a160074582c30316092d2e5a58b8d8cf2342a535c1c514d52d2e6868493065200744f74b45865200746858679168a63446864b459a160a74125801d06060a9c6af95be960b0a74194824b054e357c08b4af986520a64560c335269527c6371926a93bf18b468c49cfa2b237c24bed00309d24cfa492ce151e9921c605981b712fa00ba434c41b2cc24ab23bbc7770b451d7e221886a8d9b12f44344569a232379a2abc0e920f513d60ac85e488af29ac0e589f081db58bc2e784f5065e152c578401d8ad21a0c22b80ed0496007439285570826273c19a86eb30f24d8c58a835326965d643ea868d0b761ec4a39866a8aaf15a422b85570d9a115c0768725139e2494a0e83310dd60a64372c79b0dab23d49a546cd88ae1b344e7892506621b54a6e813d08ae15a44e786eb0b8a1a0c076824b003a1484392829926961a34b3d981a8dab273c22b80ed0f8e1f54b2d46cd88ae15a42abc55707be1a0c39283370ebe1a34b44866d0a9608bc85c913d2ba5155e22b856901da623c372965a88ef0cc48628b4a88af15a4076824b003a11dc99c84130d9a2ff422b85570d06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bac1574a5386465c924ccc6772e0105d61958174932f19e491d4657ac5a6282203c5bb0cad0686243873b09fa14dc7bc8407034125ce27e855b2cf23da24b8c2b705f20bec0f78a912ad1222eae597df0bba18423a2c675039118461678477a8661cacb684469841204421edc7c720150b7e249912a83471bcc15b830321a24fac08a8167a2e2614c838411198c204445ec834b066a33340b38cc103464d2485c8ae9110a42ec4138cb126ea294a0d1c1a3057204441a58ccd03922f6419a83d319921bbc0b38cc1260e0a8e243861082cf04441a58ccd17b20cd40e4816715d20a8c65896ad0a66550c33982652fad0a8e0888bd9066a068c0e4897305720f4ca308cc882cf04441a58ccd2176068c15c96ad196204445ec83350dd6068c0e483d319922bec5b589c715f21494298868d2e2a32ea088c167238e044214bc2f30d6504460b381a3057e0724660811106064cf458294f516d6081c1008105052e2ba419593610faa1e244cb813d25110a5e18194f5020a1bcc15f8973217605ac5298cb1265613a44458cbb21064cba0b3c1a3057e072466686db0dc6124c0b386ff19821cf4088886710be4cf423487dd189a360c15096b916d648cc574916119d1068e0e48c2306660c8c0d18297199a124c57889992de627bc2b58cc112e20f6c57442978346308c14b897115d10a5e0d182970e76308c0e483db2b0a5f5a14bc1a318460ccc0e4933d06060a844b881dd1e6a3ca48a991488347308c191833303922f64b7e86eb056211dc55d8c49198242ec00e96ad0e8a1c9caf9901310f6444c3df87cf05460a5c0e6869105be068cad14c4998465bf45ec847718912aee5ec847715d22aec6608c499892528a55dc32306664d248fc81cb260e5c94b564477839219ccbeb847715d2313c66485bb18e232ec1868265198111de0e497d727620c8cacd8cc105424d3423b930692e30ccc0e48abb27625f5c4cc8ccd060650c45da897095770c8c19981c91576333437184930dfe312ebde88669577312c6248aba98970724a18801d18950f6e62483230666313c1ed8cc8989f0ccc600c3d303910f6e2dd83db294633321edc49322ca55b44f7868d194a14a44728cba82230afc6608973003a148c297852d19762ba4652814f09024b4cab3962121b60f6c190929f02212aee181951082cf072415f86e30926059c2348c4d0ed6313c630446989261b8c37f885b20421b6c19791651a8a31843468cc9138e55845b541678392124c37186ff10ce1f7442d9021057e1c940b38469065e45946a28c610d1a33246ed835282cf25cc57481670a6614a46588cbb0df603dc600446992e6517418e8147063632ec29285271962329455d824508d1313e15f8329243e2daa626d21f276131260e4861f18922dac14e913f0fae217c8958ccd0e760a9c62684fd21a1313689f87d320421f543e3832306660c1c5ec83412b46567c662813d0a0a545c65d4c498392195462485210a7e312eb568b3698931a149214c4185221dba61cc6770e961fe441895c306fe16b41fc4c318d724d2a535c805102229aa2f7c5af0cea1a3c43f8881110620b4417874b280a17bc1db86ae985f1bb4347833521b1308631991191be5305e37f885d10c61ec43a5877c9827489cc6c92168f4f120401088e12b1e060cac8455181860f920f6c3230e4e1f3c36192e71d7215440f687a697ff4f5c08c97f68bf70f7c34196eb0a765c2c106964528f217ec60b851e97df514c1758e229693166caad4763857203dc168830513b219542e98205041a444207bc0f7057227643b18201040e08fc944855901e62f440174b0193b261c4a6a4a2f823243ba3b1c0f72632036415c89d90ec64c6406c8655059e50bc9a147638b6a1a0416794790ec64d0c8758d5326591d8e2da82b901ee2764a3c86d90dea194a07bc2cf01ed1d5e9e183290ec61f52176c2a1039103de98c80d9057228bc176969d0eae58cc07b982330820ae486547578eae07c402382b913b26024a1a82b905da5a7498c80d930810bb6517875703e2011c15c89d905da5fec580980885db4c6406c82b905da4a14c2042ed945e1d5c0f8804726320ae44ec94e50dee49bcb8982f32efa16cc1764a2f8eae07c402389d92f3628bc580c1f12632036415c8a9128866102548c2b928865392517c75703e22764023979b26320ae4b4e80d9057250d4c204757808e4c6406c82b92436523c190956501e61d5c517969d068e0a34ab19822945f03644ec975f30491d5e89c80d980c20a9c06c82090b531954176c4651c2d0366153915b22a6018415c89d9060a250451780af01c60364548831b06420cbc17682eb0412195423282cf2d2e514c3ab804d0e9246ac80f86d90b5a16a42dd866d1fbe2c0482f80111f0a14047274b019fbe0de4aed840d0966138c381885d105a172c54396c315091d5e153824b13b20ae48a9915b060a28bc06c8a910412195423280e306360bac1698941059e3af40309453040e0804b4b82ed064202bc52892030eae0564a2f95528eaf00ac3ab83e523866272548c23f054d28beba4975a9283456c8a980e723ba458c6ba48f5a2b656aa070c05d220a00fc07047ed865a2c023cfc6cb093d17c60e98c4d17de17c45a4829b045a1e7c3d287b110a6304c3bec83911ea4ca22f8c20903a50f3e6fd87151c0d) (ReplayFast.packedGroup 6 0x42343274171865219f43d881712a911b3631f86b58fae16c63d0822c896f0a640e6822d215a45021a8c14b0906243434185b1200e19aa0e7c1cf02fe3a721a6c5e5008a223c78e404582de00f4377834c807b1ad4be38723144a1d6402284b70be20d440b788a1146a0a84342803d11061d2c50186b70d6228a422a868d207e078c56487710e265e6a01ec6b52f8e1d641a684b70be205bc450884d0d1a00f450a933f0d9a5504516484d8d6a5f1c5128759069a05bc4509065142a0c0c15b944730a11ad651a8a250eb21ad451886dd069a0d440b788a10cea0a8442685ed26ba212450a86b10d1a00f23acca250d6a28c44ff867d0dba011425b816f2fa20a644288a150eb24d72428d7d10d6a28c425b85f102de0c0c15b8a3517d6007429196b51459213602284b702de1d6627d801c8d6b0d3425b85f10d6a28a42968a3508ba19dc51a816f0c920d4410482a71b562894be893be8d6b0d340b78649114216ccaf697f3057a213a1a6ca33146a011427184b70be20d440b7868f09f61414515801d08c21b7c35a8a290cee214482996cb069a289235ac4b70be21ad42a68a2d090e152c94046b5808a138c25b85f10a0a1ba423087650e42251a022c4b70be20d440b7804513d614bc51281dd2f8e072c3ac8a3505424d843ea87d90bda1d2c35a8a308eb34fcc99f83411e991ad625b85f106a205bc32485051466118434786b48bdb1b7488640458bda01144ff84b70be205bc51293e1142a50c41818a2b1892139428245ed808a27fc25b835102de42ec5128a2b003a28d436f884d0e62271a022c4b70be20d440b78505144a28d415080451456145c1048a308a2f118433a9311261901164458119008912de0b7873b096e2894be380352fa112de2828517146217b451484b70d0a28d46d588a6896f28a41bf867b096e0d440b7890f13d614d442a92cb0ff21d2c2d683f9146917b6341826502dd145e5128505096e05bc39d8351146a0a842f68a2b0eb228a42a0868711363acc4ff867909fa145a44dc16f0a66243c4f547598a6252422f6ca25146a0a8428284b702de0d4427f888b08fe27acaf08a290cee4bc225bc16f0e760d4436e86df146228ac27f847f21a24cfc1a095e11ada359c38583fc86a328d4322850482df28d451b8643096e28c44bc8a2911422864431874b0a0a28d4961944b0d1a28cc2da86f502de53a42f6416f913628dc4bc8a291432141451a88630e9612dc51892c30d1a225c1e8816f0be2512c51984871f46432ca8b80ff316505be33b88630e96116c35b8865104e21743ef852d09e2494c9ca875906a205ba50cd12b146d25e625b8a310b6a1a1c4508209040a53a483c820d005e285415e884f14664cb410a83050ad112de51b8a19225621744168a27096e248c4bc915508fe0de42e585ad29b525e65158a27096e28dc4918a192256217440288a10a0a2a64516884312f112de51b8a19225621744168a29096e27fca338504896f28a433d8a27146e2864895885b2042217441688a10d0a12dc50a8a25060a4cfc1a0906530a25edc34685c1145619a41c383691f5512de51482b7147228ac08c8547040e12dc98e4a398cf620b4b184a27946e2864895885d105a22844f58013056e289c514867b14ca27fc4ba8201040e60c45194a27af8e28dc4f58a190dc6289c3b596690a5217c44218a2c944f19d451a4a198c6a28d2501c2a113311d763ae93c2914f19d431b837f21c114160e4850514b228e432182a1225621744318867105a1e8c3a587dd227e289c07b876329ea0c141138211114e044433a93bb00aa172452a868d0b5a51da453ca390a0a296432186e30412305c50145058a0a280c4538a190de60c0c15b82090222081c100816531722952453c2d3114e289c15c921f065e28e457d83d314a9229e51c82a1064660048eb879b0fa629541179021246e57ea282ca390542092c33c8329054e229c5138b8d1432600419887d50f8e568c09e8a2714722864198955d0682152c66285210a0a0fec5274bc1a08a1b625c6ca390542092c1538303144e0ccc7c38a4ba34e44146fd48a784960a9c51c82a1114e2e3450c48a794720b4c4538bc105a628e457c868d114e0ae419482a10dde16ecb4e965b0c2a1f543ec864902220fdc88786831495229e453861f0c5a18e452a857902212f066178a54951b0cdc9e646cd8d0a4cec37795fb151a48122c4cac3206d108610696e3054e316c3408c7f12b2603c2c4845508c2116c12d8c690a8259145e08421307e1b3480e458998fe2d5433c96e3054e316c32285b50d0206a43248c7d265a16247b2821517860c0c7c545898b6a31fc5aa86792dc6316c32281a90c920834102895918aa31a4b228c6104b61adc423902129d21bc4c37858917863744801954118ed3186340826498ab5b8c5aa82a707ce576462a846c835306a46404c55a32a1a044878ad300f635ea627c4f309da096a1fec73b09fe11fca8383fd0a7e426438d97bb0ba257a2626c4eb236928be1c88a2f002131261538dab1f19308ebb78ee897b30adc18d85e529ea07c49578155008e517a101d2dd04052dae39d9528839f06ac0e74af98dd62be258bc10719692c163458b16932f0ca44cb4ae98b7e592a18ac1b506291a6e34d964082b71a140ad4abb8a8261d225bc5b5096d2a462449854855f)) (q (ReplayFast.packedGroup 6 0x20b433e86e3092605c41258a930ed6026c04885c500fa06a4568938302f64dba0d4c01305be219c3ee885d105a124c04d968326de585cb08817b86f21e9a0b8c1710026124c371809b0cfa4bf49c041718136092c2e286fb13b203d66199155060a515c1c58393223e590a04dc6fb01ea024412585c502e20ca439e817b15ae026c58c8a9315a2484c9a98ad482f703d40b8832927820adc249867d206a16b498d867d092605c419493c10b8a0c9481a85ad0e06092c371817b2e8e5f3c608899f0d06242a0bdc6fb092605c419493c10e062174416873d26de559cb37817b18fe4e14634417b9016484c6354171892605c207ac67d01ea248c0bd8329064a0a6c0d4966f13e106a600981a9181a31a415c92130ac231aa0d4c6350df6117440581a882f718d40b8c01d0cfa27ba07ac01d0cfa092c31e89232f4a0ca480b8c91101631ca066c5490d060e84215808b10e102460b0824b0b8a0cb433e801309265e948919757225614bc00e867d10ba219c41687dd0b9216b406693830122323a066c171228102469b498c480fb01f4009867b09260244066832d2f950336048807d0026124c04d8ad706520a6416f83f710b9026e33d91230026124c15b852d10165db458c8a9306522a8c37182df0dee003cb5a86c524ba2b52048c07d0026124c33d8091153e1b8c296880b001e1dac58c85ad27022a4a048c013092619ec29a976d15265a1c371880b001e2c642d6938080fb0f9c37d8adb26d601f45508b5b172e5eac1f386db06b61f545bc87f480fb19fc1f3936b15b61b6c43987270fea1e3c3ee885d012201ec817807d01360a64ae492d881372b6cb5a86e101361bfc0828493075a05ea04dd4570041024656c965b05be2ada03ec6db205e489c1179209053232146468c1521ae0b7c5db407180924dcc48b83df2afd00de64e84f92e66449403886892cbe0e3c2da80372c1e03d442794ad2bae08c2038c07100ee13e404082a520765ccc0408071080a01dc27c82a5193a210c9e791250b8211fc24e864b2b761ddc2ae967700fa47c41828aed1f6501c6040868b279e44940488071010e026c2ad855d018a30bc6b4409b81025ccc20b84f9193a449423f85a305b23a7420e409181021a2c29f8427209a14fc040868b084e4f3cb9984f90b8211fc82587550d16101c95c866f047a2882040c583193a170423f8081222a464c04884ad196a4ddc26f96af09ba06c40ef86d1013647d4a0c864b111a11ba04dc081193a0772048c081193a5ccc0ee40818b820c142c18091193a170423f8081013612b4ace9373095e32d49bb836d019a0ef43a984f504de5bf227ad1f509e91d4e884947b2f3211c490c922f21e913d63a995a709e91d4e3bb855d09e909be1a08bcf04dd0ef6009965302220d045db826f9f5a38247d883bd2c4e3eba066cc9d0b820eb204dc081193a1704b9983ac8103160c0488c9d0b82355c04d93772e6602040888ae11956004c33d988881034ddcb998e79193a1704125846d01023cf204dc0911cf2160c64e85c104963cec6588f3d07da32ac040c0811e720ef404d8f3f023a3cda040cf3d019a01a465a8f371baa02041e187531e7e21e426484c100c251ec76c8f411e523cd4027826e996b0d9c9b94cb18b06589c6ea4cab8222004c65545838b823274892830503ba0eb4603441d89be609c26d4091993a10742e08cb5284a02448e480ad19761e742c197331961160e2569373266e0d9c2c18504997717041824cb58b820c148928c9d0b8210740ee8cb1875a3752656c0e708da1a2c87d4c9d8232327206ad06320ae03540ca4ca5a6a2377264ec5472866449463cc73d1cfd0eb658d801313390d861b08437075931c6bc78eb32bd1318601686850b8608f43034c55805e4eb4af34c49819e381a554c73d2f1d21c603b8aa88c0f19acb7b866e8b831a1437c847f056e081ca6d8fdd0b8616d42e08c61224a3154624812b179621c40f58607060231c433695f724b131c6146911b02aa426a303d2af0c0e19b2630c47f29b6081c3428c2e98ab11fca6d85c10b6a0adc7ee82070d0a1be462a812b1b820ed428980c12bee4abc92c830098ab11fca6d82070d0a101a624c9112e9e4e9a617c113080d2c6e58d97cc97d7267431c8462971b393cbb58dbc8587122c161860d1ff123c610e807100ea01cc7878ea311e12a5e265929282c716bc313816294cb1bd4bbf4a5994b2189c3168a8694b32a1431c8a8a94ab02bc8a7457f89e611842bf4a3d89d2498251ac39d147a56748cf8a34873b11fc8ed839d09b9224644e889109bd0e7607d839c946b28d4a67439d891600ac00b839d2521293e243901e947b11fc94884dd2186136a51bc5dd24c928d600b801b0ba352fc097439d8db217441ce4a33838e5c12518cc4f198613a46594a2d890e5664ac384de945716ec2fe98349453118454b41ad81e206b4a5346218c4218940e449f7a6be38124f4cb1f05422b624bcc9ed13d227e44bc89f6944f357c8214a2583920a6c9fb4a1981e605f4b194a15856e434c93798ac941718e4a084a03865645dca9649ff88fe55da4f5c463053622824bcc2a123ad251e88f82e0914322844f38a010396282a450d85b2fd22a5244dc6dd3149115e22b8a3c90a30b548d78e36909b00fc98c929089634b8425847598de20b2c181967f08fe) (q (ReplayFast.packedGroup 6 0x230a085c0990002027c05080a300d601bc4af8989137e26a42f886770a4e07b436f8d591a9a042c6a543a183e609bc394808902960cc6203965283e709bc0f58729011202341989493126a0f8420381f32d550cc6046833103d60e4e0af90510de24d6427095cd01820bda198c0830112019c0a3814b10d25204b04921c84df061c73f417dab36243c34184fd121e01ac036817d2a660e4c137865f1b8505f6487817d0a8606548b683308727150c39d817f1e961114719433180de01a4198865f1b090cc6034806d1af109be035806f1b9508ce341890e82fb05f408c890f04661a0c1cc42338bb2528a0bec119121e19cc2a1941502fa08cc0c1824106620a9c137433180d20cc21b6c8a305322252198c6812dc65eac1c08d8084df01bc034806d1d2a197c743424180d201b44a888f712de25ac1948299139a4a52119c90f00d601a4036824102fa150c08a873b09fa09ba0bec543282a243c39d84fd0a860db4198817d0b561024119436d8a860624b49433180d601a46b9426fa84a5972120ce610cbe39a2119c06f00d23612118c4a92f5506a647686eb297105c649b93e11235050e4cb94491b0503d61c389d081db08244e840878e92264c33d820313a101f6011802b315a447a007c00f003e4fac02386f30606251415b807d010e0804a7282fd05f203c40178fe126560dc435987290e5603b439d947f02860c849e5818304d2250407a4143a8fe097c18b819127fa45b407acda907e2329a076c00f003e021c2e086f3056e08049f5830329ca418417e408780fa003c00f93eb008e083c0fa8241082a1acc394981880fb003c00f8303128a308a007c00f035201f2007c493010e050c37186ff10b640840078ac3206e19d467b400f8926050c37180ed056e03d400740ed828603b404382070402124c4a282b70b8244442d6800f31ba338a0a1c0ed010e08240b884930461021e076820902e20b7c43387dd010e2a1458e952d054234ea043c2df10ce1f7442d90210dc61a2c0b88493128a08fc561921d233a35d419795350d1a19b481b83d90e4603141a98087188103b619895b901da124c16f885d10b620b4810814304de0db41198d1486db21744028525153229ac2778504828756e4104824b0df6050c5428d0f0a4a13bc5354331840e082412586fb128a0adc19881430b82343c9098d2f0a86080411b988686630adc24982df10b640840768207128a170416c8ce319b6484c6758543040208dc4868dc885b31b8c561800e80fb01f416c853d0b9e053c197950115e10b6603e86e302e2124c15b82d9173e1be4243931b20e216b40258043001e23845bd42d985be219c3ee82d9150a492c58e42d98dc6124c15b867d206e03d62d6931a80fb01f415b817105be0b6443387dd10ba201442f80f50662283c1b68b8715322db21b6c2df10ca209c42e882d092605c415b8b6d09ee0db45cc963b24990db60e69224866305c416f849310c61e8ca7b40f58db62e7c542829922824f0c194952d03820cbc58e96151a1e34ec29296ba80fb0adc0b882df05b2217c36d807d173e33c4194975080fb0adc0b882df10ba20b424986fb06620db492680f5012201f45bd436da6ae59545bd8a39170d03d64a280f4866319ec33e8b7a85b3219c3ee885d0f622e44691829906524f0c33e832f13ae0942137cd29046719d456185c884632c746789793065627bc33b8d3a82e305c44a282b7041208041038c95222216b41188303003e124c37190370cea326a118c171040e251415b820122221b4ca7286f91ff224420b8c171191e08c48e3801e84632d7424982df10c61e8c64d81df853608b20d4c9452ed105c65ae89450aca05c400f80912ed232520b8c9450606308c9f580470de641c424382b727d6011c20a86f3060645c417e90712412321ca18854d18fa291425f84cf09d23f2a0a1c01f173e03b469141238df6048c0b881a90025048e091867b0122248c0a18b59166a2da4373863b0dfe218c3a58b9b16fa49520a1c123012205c40ef8b2d104a1b8c0a141df8b8a1b9c0a188250695050e2a580130b8a050c9c996a6828714b433d85470c760dfc27884590dfe217443287df104e100c9de807903825032091c091002605c449181df16c62cbc5bb958b0dce1bfc42e885b0f8e1eec09181430a961f8cc6741438122248c0ef8b2f2b161b9c37f885b204222c45a9412389e21b9cac58b5316865f54850955129ba0cc40a18233123e048c3d441df802605c437d81a98a8e31e20b8c923003a05c412d943d03522f9465192670c7613ac42e882d100a125c36285ca8353248c0b8825b287a00742e2867b069618ec62641718b8a0d2c0b883810e9a1b1431d84e70e06217441685ca82e306a449180130122077c6508be104623b540b8423189e2248c5f0901b10ce1f74431874b0c762dcc66d8cdd0cea11840bd86af130e30aa0efc2310c76077a118c5c50695077e33d84f106fe1c0c42e882d2cad06a600e892301221beca5781a903be31a45aa8bc318b61a14373863b2156218c61c8c7e83bf248c0ef8c590c762ce4c6991b483bf1714405863b069506a637d94af003a248c636966f04b6577462f417b864660020b8cb731856026e15c8b6e8123026c33e809102e2124c16f885d105a1c720b8c0910136092c37d83051865024600982df10ba) (ReplayFast.packedGroup 6 0x3cbc354840901be052492c8f488217197c33389d5111e15bc2b880d700ba391206bc70f0e2601749a140a18cce197c0048665013e003406b818702fe4ad439789d5014215c42b78ffb0e263f22050c0a10812037c0a492591e9d035e04f86f100120034333866500d2028c75f85711d0606ac6d882f70631028e04f80090882199c332847508da0d7405788e5210d02867ac8f330ada1c3c7ae409f813e199404f800900d601a432f8667014239bc78f80bd256a3c5c4ea8f090d52028a050c09f0012223c05080d704f6464206bc0d7256a01ac0348e5f1ce2089473140d780d601a406b92b51cba042c736856f0179042e03580690e2a399206bc4411c81028604f86670cbe00240358069014239ac78d80bd0146275478386a71e32042c77780d70312062c2088ec50e1e4bec7898f15092a281c14e8956821701ac2b78f150e2a3c3205ec0090019028604f86670012003405080a3ae561022050c57108ba028c05089550a9a0296472895a814723ec472854d12010286034806d0285027e04f806d00d63c0c9f68009256a0a9c77d8ef30d52244c14c8966813f01ac0368eff27da00242268661013e4ad477d872927da019c035806d001a27542b8856d1de63bac77e80d70e1e49dc7808ef70d5a037a04fd3ed001201ac036865903163bac0068571256a3bea006c06b00d201b44af85f1120e3ae43e587b5132e26fa004c141013e042c734806900de01b47468009001a3a948d39038801b01bc0858069013e00340a28eb6801b05340a080a30012027c0858e6902be02f403780691d6a441c75286f121760034270848b204a548c2398e7d1d6215c4050400d80de01a4734815f1cb601b474696a30132029403780690bc6183c0068e84829b01bc0858069013e028c0048e6902be02f40368e8d0a920824345842728fe06bc752814d1d6e0a1c34f86ef0bc601bc0348e5b0132029485d800d1d0a183c9ac9264829b027c0378069021600240368e8d0a9206bc7528145817a06520a0c0a30012027c08580bd00d201bc0368e8d018639a40609025020243dc84d8ea50282198c94b414180de01a40f6410b817a0024051810b01860304226834502820f641c9410b817a0024051809f021605149f6814d036e4c0c8a98190836f0e4c9f64191a04a00ac079905513760f920a6c2812271051604f93ed001205148a59138828b027c05e81f282171bc400480a30cca042c92c814121ee0bdcb624141817a027c03580691cde0644739410b8cca027c0338771021615240f1814102d6064a0a0c1e30ee2027c03381ab028a0134023802e821702f400480a32b9a0e4c05e8009013e01ac0348e6f1ce61cc473382e31cc902f604f806b00d202f405681b70362063443c8d72817b028c004809f08961bc4734902521ee050401486d90ac601a403780c308a6113c2dd814d06ad0026051809f021602f40f4844b001107a6035806900da02b406081471cc25ca498985e48013027c035806900da00247c041918e62399a004c10b2ace027c0b08099001201a40368191062e4c0c7488e8929f607a43898e751cb2188c74741919772052c04f810b0d06064456494f0832302f42a48405195a1dba05ec68300ce02f4977410b8322042c051809f243a547c11f93ed062a097cae6876f0de648ba12fd3eb221107ce034806d1d263a443988e8a83db3adc0cac7311d69064604f806f00d201b411f8e8c829b3abc10f8e848217027c034806d047e0b3c74440a38b6e028c04f868b00de01a41ef88e125de43946c240df81be259a051d0bb0a7a027c035806900da07b40ca80a3032239840d78e6701be105c734806b00d211741f088751cd5037e1998948814701bc051809f00d205240368e8d24b23a9406f8e7d23e605340854195803a01ac03689890be2096c4df867706463ae436f91a481bf07b41a781c1013e028c29e819500de01a474a80df1b0907b64b3840712bd053628a806700d201bc036809f1d1a08e42af853d029258dc06e8d84821752f4051c3e30a7a027c342814d00ce028c11e9734814709a41d4906c814301ac037806d12be26a42f8825b1f3a3ae204fc10b011a092c04c809f0142028c035806f00da07cc12f83a107e2257c4c489a90be219dc2938eb903da1f3435d922087e301ac037806900da0ef43f983f08743042c945425f80d601bc4df8967135e1024461854d102e22144588931057e4a220f9c10b03e614f4207825f12ce01ac03685b712923ae43e6882721760e841fd425f811a01ac036841d04be3bea20ec46108ba25aa20bc3331275103e95a917c880f019c035806d12aa24dc45f87f3222e09bc908892084df4fac0878b2483e7042c044808d131226fc33b85b70a7a07cc4af806700d601b42f883231d720ccc3e78887292a0d5c1f185bb04de4be4172854b2956567c496426f8d0a01ac036823d29da353c77b949f0e4e103c00e41f392be019c035806f1aa2147c28e848f090212342a5801d18aa1b0c2f8410b84de1ca40f9810b029205340418089080e19a4337823d0e8224d21d0c9a30a964dd4462410b83e605fc0c1808d04960584035806f00d201b41d0815f02160ef43f9840907e3494c4aa893b07e22612204c06b00de01b44b38949135e0fc68528eb8877b01ac0369117077a256c75c893e877b428c1d6c06b00de)))) (q (q (ReplayFast.packedGroup 6 0x26cc05e88150ff2000406f89930a4e01bc03489e30cee10041bc84b1041203d44d340df81ba000404989690412274406f89b3017a204c40a88290e96278c33a88b72852042e4c3835681bf0234033814f213e5ca473493ed03aa0f5c3ff40dd800225a4033806f00d2252c05087cd102e02f44d9833301ba264c04683df02a23a948838e6881bb00044b480930142445c1918037134e1b7c298970d13c502f6049800100d601bc9078037134d02864b4809f80d601b475c40938002027c48c80931266270c4b4806700d601b446481cd014226cc051894b2abe3ae2051c53d056e053c2ac8207046e08ec1728c55254e4cba050c001138625a4464809f123201ac03788c30a9a20444118c9d26ea269a01cc32900d201b401c409f800225a419489c300d201b4464829925561f543d88099932e278a049c00112d2270c0368335001626cc049891905324f843cd854b1152252a049c00112d20cd400589b305a601acb17894b0f8a0734464400182fa000201ec29d162900e633c9420801b0cd4005c06b00de230c894954080130cd44944001801a0004034806d0572002437993eb060604544b8833d00160c84ab28e8880171bcc18193eb022a25c4035806f062e00e47854009a1761bc4000809f007a052c0a382b9001a002c004806700de01a404c809302fe36c40f0826b01ba25fc07282471fc20334ae68d8481270ae4168814b30fe019c05080a3030e010c48680bd06364764a3d8092817b0ae412390bd1fc21a049549400814701bc034806d1cb639f47468131062e226419a8ea481430ae4168814b00ce4cac82080a1009a21dcae69051033e02c4882885116f20902050c14b05724cac8208043217a0aec1a891092b990266000809f007a052c15c806700d235bc021890d01424cac04c802e814301a46b7805d00de367a04fc001007a052c0a382b9001a019c037806900da0454ab286f11222027c74682472105027e08a82b902962434995816b01330aec123910906a25aaa01ec0010572002403385e506422234a3d8247007a043c08a816b121a61ba01ed3b52a3e1cb439580430eb50036000806704de5cea005c00100160034b9d895a801b002c490895f000201ac03780690a460ae445188c30a9a205440b88110ff2221441190bb2172255c19784e9063a36542bb93d9029611541bc80cd12aa494c4b3400b92be000403786f30606002c4ad94f52862228c082895709d2482a005c2bf00ce01ac03780690a7a51740a7833d06763c2c732832107c2483412386672cfa3e0a000c00106060004005806b00de01a474f80df1e150006005800900de01a40368341001a0004477891b066a3df47528949053a4ecc7c840018012002c006834100d601bc034806d1d720ccc3e587cf1e223df47528d6b0f6a221c0c1817f1da23d14000959f013e00f2000c06b00da3ae43e6881700de152c000892d118652f449440018a9601ac0368eb90f9e221c3e688170f961ed43e487bf0666058403786eb20ca1a340008907118652f4480400185620c8c04c800100d201b44cb80a1003a15ac24898da81431c9c339867d03fe3b3c4e5400d80d601bc479893712be2484192833722421f343e78817110e230c85c895b0a9652f2005c00900d600342a5800b014223cc49b8921064a448489e959e8143002c006854b001201ac034806d007a05c475c94b90f961bac3da809f932e24c201ec06b00da06a4477400b801600340f580398de6019c035806927d6043c18182b71cca4cac82090bc801700340f5806b00da002c01c83031de900e649b806b00da0d0449083371ded002e00681eb001201ac03680bd001623bc01c834112360cd477b403980d601b4379803d039a0a6477589631de5002e2a5806b00da52e419986e90dd63bdc1a081bd068a0a2477a8ef105d6002c76b400d8012003403680390142027c0348e9102fe3c9c0518937039a227a051c06d014200e404f80691d22060c05193eb0682248419b8f7e81470024050809f00d201b401c8e9102fe3c9c08583330145042e48388f3039a2252050c00900d601b4050890711e623bc75c87c70faa5b7444a40a180d201b405085f1126e153449f8949132e1edc3fd88bf07be24ea050c009001a02842a6806b00da0c9418787cb0ff2028c4ad896707be22fc4aa40a380d601b4192830f0f8e1f54b4140a18072027c06b80a10146037e0c193ea8143035c05080a281af0cd48a840a392420ccc48d40a180d201b41818e888073027c0048665111e199c01c80a3001a028406b948306ae12747b740d78cbe061c397866713aa05fc142870f0e0a1c4414180df24e202bc05f824308220bdc36c80ff21ee03342038f5b1e8215d47e240a18012199401c80a3013e0a140348eab1d823aec06f86a9054e3a6201cc009013e00e41ae82f70cce199405088e521ee4a5a050c2f70cce47343788318807300e4050865f0012027c1538009001a0a1403480d7021615c40a082f702861aa43528e771d360604b4a414380d2037c3788e7b1b6256c20a0c069029206ac20486a91ced042e03480d70ada3a5c75486a901bd035e03487311d4d00e605086670cbe002404f8187256a1cbc00689d5021605fc0c1888f0072035c0a0403980ce15b47648f2d06da04cc6ee8edb007254cc07c815f036659c470041419eaa) (q (ReplayFast.packedGroup 6 0x21404387b70ff6209c004896112a215fc049895f12aa13fc1c892008013008400580870f72214c3d98829001223cc33c832d0c7203742e4942b18ca14a42d6868d014a2552000c0210072255c005800911e60cb4042800100ce01ac034809912be13fc4b380870f6e1e3c0bc85290a6a256c4aa887d0902488caf082a500e10266010800b001223cc196806b00d214bc0bc878d0f6a259c043c02100160024479832d00d201b433c829b04a900e601089510042002c00488f3065a01ac03488a3020e14cc0bc87870f160004042806f2146483c4ad8f7912be1dec519402180420024005832b010a01ac0348895038a00e447691f70faa1e2490a817702e6241c2948533020a240477c88fc807300240108085060600e43fe89068073002401082b7010a0c0c379889500160714195800100ce01ac037806900da159490a81dd0f0e1e3c79d8e792146445c3ed932b11863ae41aa890111de0cbc5ec804304fd0086005832b00d601a40368299004200e412a872102ee1e3c3ed91408043008400581c511320a64034806d118a0cd433c875680731ed43ec91408043002c1958009010a0004033806b00d201b43798021053a265c15387b50fb20d4c1978303056e3c1417d82f923fa2f647ba402180160cac042800100d201b414c824f0f6e1e3c8e397e4801700044698009119a01a403682990016233c19a80870e421d5a005c0210002234c00488cd0532002c46b86df010a01bc036830311ce0a9c01c8f891eee007432f924280430004469800b11ae1b7c00488cd0a420082043c00111a60024466800b11ae1b7c010c03911cd002e00088e70002002c46f88d30012233414c832900d201b44cb87b50fb24aac449400b8002234c00488cd05320214034806d0e7614fc27f90d1119e0cd491a875680130024010808500d601bc005808712be26a429480a104b602643c587870f7e428c286850f1002152c36086c90de213ec2e084db125a047c92f40998012021c010800b135214a44af832b00d601a404c8176814326a44af832b00d601bc034847b101e02660e288b8810f08240058021010e26ac010895b06561a14042873b1cfe099429f898501da2652043c0850e76002c004806b00de01a404c80870656028473f853f133611ec40781c511790286195852900d601a407680f50f2205dc73f81c50a7e22ba043c06b00de01a44b080870cf6483c1c380df1029026604c852900d601a419580a110321e440bb81c50d0a021413288aa814301ac037920f0d0a021439d8e7f04ca14fc4c14087810a1cec05089568017000400488df01fe205c005808681ff021439d802100022364035806f241e235c050c53f18e1021e00088cf0d0a002446f88d3004202143e688850142419411f868d04ca1e0a006d1093139002e010800111b2003440b800a801b01ac037920f0b82235a005c7cd00150026010800100d601bc00488d311b2230c0068819119e1f3c005c0a100420214000808680130084042800100120c9c195893712b60ae490e97d3065e4fac0058920801314bc010806b00de01a4004895b118620643c88177038e228a004c021010a0004035806f242a072c3c3878f21460ef43ed88c30012021e10483032fe9002600483548043021400080670042021c469852f12ce050429d874907be24dc19386f1090e0e8c8be928127ca0ffc07f854b0052005c4ab86d930621b7c2da835712c21a3c37486750fc905060438967004200044698955117e19dc3fb87f30ff220a48109117028224dc1018ac325a225820a0c52f00d601b419383110d7a2152076c06f00d219ec1c3929501bf1fe4bf64087804201ac0368087065614bc90a87870f22445c75c80df01da264407a89490406272a07ac6dd2c5503b606f806b00da008404392150f0e445c75c87491291037e035806d0042021c90a8787222e3ae4810878d0ff21e44297832b010a0004033806f00d2494c06e80df0e922afc4a1891b0b6a0e540ad40df9276080c4c540dd8dba26f2043c021000201bc03480870e92235447392530fe6408415c921d065e02146a283570de20a8a043c0210002234405087c70faa53840e6889280431a14042802101ba257a010c685010a00040438749040603744c489b70cf6237c19585350dba01ac037806910aa1c9c3fc8791080205e41bc8387020a008412d40878d0a021404380dd0be1021e043806b00da3ae43e387d52fd5037639d91b6810f1a140428087236e26fa05ec06b00da252475c896681430004035806d11a23ae44694099810a2554af7895e812701bc034853524a1021e39d89be810b00044748093010a14bc29a89c31086264a042c96913c60004474832b00d601a403680871232265c3db878f0109021e04989e312d20004474832b017a0264043894b01421f1c3ea8362817b1b74076409992d20004474832b24f625a400088e9065601ac034808481270004474896900d601a44d98529065602144f1896900d601bc034806d0f1a1e1c3da90a3132e483c48c89a7075a00dc4e1408582ee07144644001800202144d980990f5e428c037806b241e269c85a8092810b02643da87d90f5e445c0008969017a2464194809300d601b475c894b13c60a7433c808513264a544d391b313b5026600080bd123225a4034806d013102f606e85b70002) (ReplayFast.packedGroup 6 0x443428a49001a011454789b9166e19dc533406f8b8200dc1a0830503ba2c6c79a401180de29cc36f8a4914260034022833330ca00440378a7300d214944218a7a80df0044524800d008a284cb4187d5066600e44fd806f15121b7433e875d2d32502c00f8a7b045e16ecb27406f8022151401c88cb0d0e0e44106820522ae3fd4089887080232924006804514265a0c3ee87d505320cccc398a670cfe0044544806d14e600e44fd8a6d0a6a55bc3ab86b90da901b636f91bc8023299c524800d008a284cb4187d50b8a5954008853114e501ae194816280232a2401c89fb0022284a034d46b00720072006c06b00da1a0c0348a8914262a3c14d86390cea1b7415c8a490652003408b883510a614849b79429201e1cbc1bc868d08aa4214021981a80db01a45448a13151e0a6c36e8a67205e27ec01c8a73149214c4036406b80d20ae490f8685065e080410398431fbd01a6034868105724dec547806b003e61dc14d862d0d62211c810928d065e486c11788490f6220e4524406d8652045a035ca8f0cf201a61048a1280cf29ac4038823248d00e6547803914ce019c544850514920a844534067951e00e453386770a8e232cae582090a0a17745098bff298a0a9c322845b14920ca4a3e93be80730464465978528b61a0c1688305316e26e2010c65501b23e9a008ca6718ca2a3a006c67d06520a643ee87b92d060d4c12889dd0089002e62480cb1d010026028822a80030004005885d05be0004004800b10ba008400896fb06ae16ec006887f0faa4194b2d868d2452244a010c93100230004005885d250d0036005885d00020034895801100d601b400480010dc6263400587d5227e1a9c498401180da002400086e3001621743de95510f360894895400d80162174000912b001a1a04010400d801621fc004891b20ca1a3442e80012256004400680218c7a250a006c61f0b6a225cab18f9f06ee07c40064011801621740008009123644ac43f90650faa2344195881b0d4e2522006c00b10ba000480d84e30df6019ca5a893d09de05ba005c009000201ac03687c7001600340088eb9017a574448d400d801a00460058070801b000400682b900162bec042400d80161ec400092870041002e005800d0f620082005c011001a002c3ef87b10012000437d806f00d201b44cb873d120e4d9c92988fa8023003400588670fba1ec485a801080430024034806d29ce244a008c00900d201b400888412996244a008c00900d201b44cb88cd2aea2252006c0110016080401094f50b820032010c2b900ce04645e897128023002c3e387890012000437d806700d601a401c8209010e008431e8201040e40440088105023223440b7832b012500463e38087105a00040338099160a248c008985f06f261b41ab409980021bec0404093838a05ca043c00900d601b404c40398f620024034806d0042539c47740218f8e021a006c1530001002e00680210072002c104899a810f027c004400b8002002401c800d1306248c42d902100421f1c035806d0dc63ae415b893d243e08fc197800b134500e642d9021001a008440887c700d601bc9078039010e024c4d580090002019c035806d0402081c31e8eb9124624fcaa782bf047e0cbc9448483005e052c45988d909de4c8a049c9a50001021e3e38009000201ac03686e31d7224ec11f921d065e002c4c8403984120086408806700d601bc01085b50072483c04388fb120214ec9c4964f050e49c4b4585fb2911021e3d8800900d201b4a7340398f620024034806d29ce23f2010c7b1001201a40108039260223f201cc0210f620024034930100de01ac408920f0f8e002403688fb12023ae4477968b1226233433a95a880431ec4004806900da24244cb89ca801b216c810800d010e024c3d88039121201bc0358811241e1ec401c890107ce1f1c004806d1d7223bc01088cd2b5219dc489402180ce008204cceb91285024e037806b1022021c90787c701260024000806700d601b41048207049a26acbc18eb90d1a250ca40823f057220da049c06b0f8e0024000806d04121b8c75c8943047e553c197800b1395021e3d8899b0072082447e4039801201a403683292c4900361f3885b20421f7c3e387b100120004034806d0cf600e40438013124e4034832893d0d1a003447e832904ad0036342823f26fa16dc00640878002124c3ef80390cf6219c3ee87c70012019c035806d1d7224f415f8087012627bc29a88d730e2053c9168321048e05aa049c00906520cac47e85b711ad021e00084930cf6216c810885f00121b6c4ca954706520b6447e4085adf60d5a038c2df000100e603780690cf649fa010d3d730e24102005c7351a8a1a34afd835680130004034806d12ce002400588f30cf20a6c16f885d0f62094a005c00912ce0004010885b2042002caa7832f2a6a3514085400b801624da010c00105be0022005c0010012124c4b3806700d601bc03682b70412258437182df0cea21743e3881100160c443928201040e448c81b83570b5a1b1437b850f1f06256a005c9670012000410489610cea1b8c24986c7206d00264b3800100d601b449086e725b621743e3800911e608244b08013013624dc06b81c28013000449086e712ce4b6c42e87b100d201b4c5a40018042259c0008105004200e44ab88a30016))) (q (ReplayFast.packedGroup 6 0x4b3425185bd0db1008e05b864f00460c0c2f58bb480470adc05b8021018a0bc401140c5a1a602dc327803f2b66008406282ef1c2d031607b80b70c9e00fc01080c503720bac8a49342818b0adc16782fe816f175c05b802101fa0bc410292dd2c2502de01f85dd004202dc00d8e16816f00541819511298e4bdc07893ea81232c6c4508091133901c66c3821e80431be415b80710bae1b640388021067e4e8a010c02100e2175c15b8301253602d4a744071856e008e932804b004611fc8384041851a1a7a011c2b70b824992010c04b056e008c8df8023004200542e0804b0606083c32a8ae8804b012c01295b5041e1a2c96440238bae00542ee95270436184c2ef802300ea01dc05b91c28047175ca744021856e008437b928505f60cfc10c86f7056e58fc0118c232bb5008eba5807c80430adc94982b721ce1be417e401b892660ea00ac0410042005437c82b70046006c19f8fe0803700541b382b70df2006c010804100e20ed4011830105f6182495f961325ba4992011c01b0df20adc01180718186438c1d9962880470d9ca5b801700460adc1da85b32bb61704047404180821344a6d4041802a0084095804106ce0ed42d986f9174e16cc36985c1289d010637c82b7016e3f82010c01503ea00a4012801906ce1be415b891100420ed47ee93a3073d008601280b10182112487688450d06467a00dc01b0b8600841238ff680371be400d94b70e7e005c1b385bb0b6a57dc2894021805200644ec8367056e0ed4160821908fe134494293d5073e0c0c3b197f28037276415b8fe0802b00541b9801b004e00b415b9110802b4464020807100420ba415b801501620ed425e98330c1655f200ac071060603143b18021067e0314ba48451089e10b403882eb05d2005418182d30766039c00788a50c6603dc6f980011ca6369c72a81a701d209e43a180d101a6378c8e78e0681cf37bc22883b3001e392c2f38e48818b010401090e3076a0adc073404180e20054020802105d61be415b80c501b74a8426d40c580e200540208021067e0c0c24590410ca9008637c82b70042132425e8301018a0ed406181f8804300540388303008200841d98652804300841da4041a2320f1a00ac2b723c6010401080c5002a086c07d95fe818b0adc26484c70c1257fa010c2b70c02180cc61401581b6110c23a802123c6036c221804101ea042c37c82b70e521cb400a80c5025a1574aff812120d616943078d430bca49c43554015804a005410791d308e100868f180db088600848e080c4804301c48f180db0886010407a810b056e02cc09695ff04321824307860d296e4afcc159327099a0b3c0218021037e03fc8f3402186060adc98d91951a86363400684930282480c0ae8dab00423ea43988f96828332dc7fe410b88860adcb308bc9018a04b4aff82190c12081cc1540f581ea02d48ee40f5854e01048f180db056e03d4a6d84d12bfe086c15540f5a3c60adc2df86092bfe04acb9a404181b6110c19f974900e2478c15b804101ea042c0da8141011e00a42df931b29e50506b309524821701c406d804108860cfcba4810b059e2f2cb8c81930b2e543a085c0f500e2036c0208443067e5d2417591e3232a0adc8ae82cf1796427401784c704022a4c08540f580e2036c15b84430082478c175833f2e9203d407f915d232a0b3c1038a9301ce042a08bc32f06062fbc00684c325d1042e175832f06064a446c78d8d087600344f389ed0926126a07fc1152cf606342a48d8a81eb005c00c833f036a53cc0ab853d090e5d0482d950f0b3641fa020c04108860cfcba4910723c649d420592a2811f60ac2d9820e80830cfc8f182b7011e03d4020983081eb023c19f8bcb008600ba047c443067e5d2400c927508320b3c047918d2a1d023e100818f011d036e05491e3056e036c01480173061036e07a807101525d7c16791e306060adc07d80db01cf16ec26340db81ce039406d91952522363400684930caa35dc727843b240632da07dc4d10b76536a07ac0a923c601c415b82190c061824a5b982b257e4c6c26382ef05d2039406d80ad232a0c0c16782071b1a003424980f5204a06346c7843b069903d607280db015a17940ac9437240611b2038c0f501f61be48f18071067e0b0c15b82190c12183401792bf205258d207dc6f923c601c419f82c3056e4a1426890c72e2d03d688c80f480e30adc949807105f103d6c0680f50c9e0ed405b8c2281eb603415b86010c06134494240efabf2007a076d6e52435037e36e86df17d9035e27f96e88197032c0e381c51905032e51f81cb14e902f6bcb8c88814b18b40ed40a185360a845ab409f8b6a12741d798288133127444b4093879e3812043c21505a61b2c61040118cf2072cb0580108093357c79487f503ba30cc00e400786de01dc2028087009232d48ef8006810f10141cd408585ce03ec8c4407189a21832037c261082901a60e6825a8073052c5e540118faa360a006c00d008a2924c398333007201a45398a8f21be1f740088a7b108601ba008c00d008a29241999873151e437c3ea806914e6004429285ed04122a22037ca670cee01b2034c039006e004201cc011001a0114524833300d200e4037406994e62a0c524800d008a01a44fd80ef14f61b7c19991f900222a3c39e86772152299a034c6df00d2) (q (ReplayFast.packedGroup 6 0x320407a8c7d0b7631fc31a8bc30dce1bfc42d87bb2042248c63482d9181e400c4c7834281eb31fc31a8bc30dce1bfc431883b281d0006000846681cf0004a8c40a78002029a06cc0010f250316000825c816f0004092409180021d9a03ec001084901d6000876880e300043b0403f80021d0a013cc1d0be1008654d93c32f0d006e010830300fa006a010c0910036005405b90d3022a043c2ff81ef004201d4013803f2bf601c2010c091056e02dc0f790d3021e0454010801b22225d7c2fc8650816f1be404880210036434c05b82090b82194410385f92ef902de8698091002a0adc01f80b7008e07bc04790e6816f005401f90d301220adc949812b008e5d7c8b8403f80e601d44ec833f1272254c47c94fd053200fa048c2b70df20be419f8ff90042006cbaf86548043006c15b86f300420b4410480470402024417e82f901e20cfc01794470c9d02460108201056e0b44023801b0122276405b94e48123008400d8201056e0b44023820901221ca496480b70c9d0246010809101660adc16880470402006c05f929b016f17e488840918de60adc048913705f50246379871b00420adc104801b05ea2a5c2fc864e80430a9c00a802100360b4c048830729ea011c20a820f22e207942b4864f144a178c7bb858b04e608d43cc4091802a289452580210de60adcba282f8807f3c147bb83091f0d008600a82a7144a308c4ec833f12a6493c7c3401b802a072400d863902220824102820d043a0adc0108303011e5282010c0150392006c31c8111043a308a00dc015039200fc15080210122082408886752246006c28282df2742219c34687dd2a5a44fc5759561157900fe0108015039200fc048d119002a024200dc0152232006c048c2a7144a381a00dc021002a006c0e4803f856e08041038209022219d489198b918c5006e01086fb2232006c00a81c9054200fc8698f8f0046011c08780f7258e456c8a982012292537c952827d28be24aa01fc0210df6446400d8543059e00fc153969722a6098c06c8201040e1cbc9018193229216742c8905504fa0244410907e812324d40af403f802a072415091191c0d008600a81c9004200fc04882a118cd02460109119007e0054703911922a60364bca91491c4500fe00a82b70de60c0ca8893eb0e32008c023810f232e08048418910804300fc00a802115dd00fe00a81c90a0a05840108c6705420cac0e286b506b5008618195110041009633a86dd0542280a011c2a7144a3e3a010c015060614140ee95571e85006e00d8e4f216e32da00dc5010df211fc2e09155090a513a00ac023059e4464048803f0046008400a82b7003600944e282d5235208242d982a7203a36ac062872f0b3a02da062c595016f132c6db402580460c0c3408655002a008401f911900361a0439687290ce6008c18180910df2138c16a8ae90b0e166cb1196b1016e480c2238465004a549cade86d30b5a02bc1468287024e11c4b30921b1576031454990352c9a4ba2012c30304220bbca29800d0d0a1c0c6d59142803700840118303007e024437c9119002a0adc00d820d040a194c16a8587138a37042ea975f27de132c19f80710601006e01f80212e66008c181801b01221be488c84e3002a0adc32882d5138a166c2c9867301ce03d400c81ef03e207d4012931b0996480c90483011526045a07ac023007e024488c8021002a0c0c32882d50b26166c073820f2ef62714b118673018a1a0c04884e300460c0c01f801b0e06217441680212e6603d4007897515b62bdc97440f580460c0c01f80212e66006c04884e324d22a4c38192e910b64bd4bc39619314e5d52073c023012200fc88c8021002a0c0c328983905a90316a6284651c0d02de30b861305de5b4a048d1190046008400a8581060601f615b86550ca6083410285db308500fe01183030042005401f9119059e38dc2c084550122077405b807d1636195410488a10c5e118a05bd291196d024601f8021002a008c88c8e37060611b42c086550bb626e203ec021002a377c7a88f53232a0edc7aa403f80460c0c0108015056e14042e0931d0a0245540ee9119059e460423682d510de174c04840238042005488c8da92682008c5a48dd4804b16644e2826721f9008e011807d004644643fe85a88047434c01180470042005488c93411b520adc37c8025007e11b4bd78fb928fd00fe37c82b702cd009661197af08d9008e0118021002a44646d48025007e08248c889eb1bf500fe01290d30042005488c8da9133a18fcb9f91dd1bf611b44f5864f2f5e28541794025a23201f42d480252bde00fa03ed119004200546d493410d02271201fc015004244646d490d3268216642d486f32a220ff414b4025a2320adc01240238042005488c93411b5202bc061802314aa2714b3084710042005488c93411b52166415b902b004b4f7c3c085a88047030c0578021002a44646d48475018602bc010801522324d046d489c52cc211c4010801522324d046d485992112068c2d440218042005401186f7004a00fc17785dd266500fe2d986f7056e354c86982b720120824253981529aa17744ec833f29fa23c2012c023002a00fc01283030ca9009602586f7056e402451b85f500fa4b3c012802e807f008c05b8015007e00842328e1705de16eca9340b78dee0adc1818bb520d2) (ReplayFast.packedGroup 6 0xd543e9902120ca1a34afc85bb0046048485d8a2503ee007482194830c925ab2013c505039a0124375833500461c94194802726422d0485d973b16ca2d9c274929c804f02940138ea1024f0ae457d40278412044402483230a0a073419a8121022a072496482a10c720d643ec87d30e964084a1486b72a821a3404d802702a2307a024c049024e0cac1918aad01362eb2093cbd70a0a073409381c9024205345e986df0fea1f549b0414d8a0a049c02481c902922ab410480250221052685d8022824f012400e8c9d2731012615381c9165a0a741948bd70242029408a80230a0a0734a1387d50fb201243a581270c3e19240ed81110d1a443a093c023024e00749cc811908ed049e19480230fea1b7c3088bd2824304840e486750cf204441048b2c82431c8c05280230dde0cd4375814d276219245128bdd01f9029605281110e8a027c5ed8cc3014a04446318121024e0cd436e91f9193a2baa093c3350dba1bac04f802316da0ca433e91f926ca2bac0938cbc8243007404f8bdb18c60cd405281110dba330c375811716da1d148fc812115d60c8c612962f0a0a32f40e68a31253904861769042822f1b7433e9438814b008c04f89770de20294395811709f611fc497939f2baa0e3c0d692490291045e04f8bdb18c60cd40e4801d19661b7c4e38116814b008c0e4809f17b6330c6318335014a409cb688a290c3e4e3c08bc20916d9029604f8c630392141404f8cb30dbe00745ed833500461bc43758cc3022a073451889650a96153465e933b0c622bac0cb8ca6813f072404f801b014a045c02c8bbe822f027c60080a580360cbc90e94d2813f045c2f18115004604840b881c902e60ca414e86e90d1e2b0495b80a50dbe027c42390210e66152c800801b17a505ce0e4812107a60cd400d8b2c82e3045c088812100d6006c596833500b207220afc68f27c504865a881c90d1e006c5128bbf0c5a048208bc15f05a6045c0e48059065e0cd4a69921b047e2d420b7ccb90a5e4f9a0b1c52f1579045e08b815f8a420454011801b0e5e1cec00e90bb2731045e10a81c90d1e029414d862d022d04560e480230e521a0408a864f20de044431c84fb29461a1434182a7144a0e642368f9b1f4210bc657845d08622d8a08ac68102be0ae400d80230dde058c08a86d30bee05ac38a987f09b905ae4ec82b929ea16f4b1c804700de607208ac68102c6008c377815f05721b6400d969d0e5a1a1434182a7144a059c38a94470a0a61fc516816f0bca045432d921a822b121c4ec82b90ce244ec1228247076660ac0b580ad203e505408a89f682d7350c0b5416f803651ec756816ba20a25b20b3c01b057253d4b0694a712fe5d5c02380c30d3a5ec4355416380461bbc0af801b05725a74394982f0e2d057e3428a25054e006ca69834102bb44646fe415798b2117462f40898bc6193a041c0830112553c15f9749251221640a5890c8047008c0ab872302ba2d0415c815f0d02083410281c9144a2e140b183293086318a0b1c1570e46057c0e4802302ba28945c28b4105720814106868130862db20afc01b0696008a0aec01b02ba082404d96fc82bb055c011801b2642004c23441578046055c00d834a82b710f40ed41578046006c104815716a22efc3738af50391055e01181c90c8644ac62586430412006c3718335182e2cb2011c1c918ce006c5ef82a10dd60cd402c801f02b62bbc1958ac121be1a343ea85bb0f8e008cab1822f201a30a40ab922928162dc2011c01b17be0724633833500b2007c150815b15de0cac2dd86eb15821a3432a84652dfa48a4182802282b7006c633815b06520c8c5b8809b1851056e00d8bdf0392319c19a8059003e1bac1508ac10d1a16ec0ad96fd05725a74afe415b8392319c00d8bdf066a437c3ea87c70dd60a84560868d00b2007c3409563045e403461482b902b3091c106984282af07240a6867916e105360e4867508d1052636c95770ba2538a0a2c44722f5050e88c94c6828309ac8b9412d91061d2ca14412b8c8a4ea2093c4fb2b05049638887131c9d03d600d80f481ff19d489140f598fe316c07f8c7d01ea32040928c7b0b5e049c39d868f2b0231a42a0905d08622d52093c127024a31ec07f8c7d178631fc02c84312006026c5aa412798b631fc12d8461003a049463d867501fe31f431596cb09720cbc801921d1631049663f80ff18fa1a3c1048b5518b618ac5e1829b0243076c10a811790961e8411540f5822e1bec10480f4822f03fc63e8c7f27922d5207fcc7f022e31ec62d80ff19022f0c3738923167249aa08bc20901fe32045e186e718fe316c32086ff10c61d2c2dd8b5508420a6c0ed91450d1a043e108948281ff316c63f810f04b6118407f8c7b0c6e19d408b96e328e216c4425411781fe31ec087825b17861bac62d8c7f08c218dc33a8121022e11b41cc8b391fca44b4a4b412181fe31ec087825b17861bac62d8c7f08c218dc33a8c770a9a42543469561200644b465441178e925c2c80196e6821f1cec07f810f0d0a566c08b869d236e2b4c63f8c7b0cea226c5e18c7725ca303c15c8ab4822f03fc63d810f2b362b4c63f867511362f0cab08c0f03424b9463b410f81fe31ec39d8c7f18b65b8c453958518d1042e32494a281ff19244ac857881fb16cc1f4861481f70c147c740f598f6))))) (q (q (q (ReplayFast.packedGroup 6 0x4c008814d271652ccbd1414d802214843439243204e0072008c2a70046004c007801116ae32246458645014219e40a680f50dbe4adc9598c8708c2042c641414dacbe44641e74011854e006c009801102a253140a683051abd054634382a7004605440ab8b9317020f4c1c887471721055e0ab90271a05055e14c8645138e0f4c6b28d5f0c921c54b2f8d0082a3006c81391a280231a1c00d80130dbe05340a8833517f22acc599801104ca2fca0a8c01300361b7c0a6800f02a22e4c59980a107a61bac5608b910d1a192437780fc82a3004c00d86df029a271c4d88bf90b6a2be434681e3057a1bc45e0414d972a34b49c889c682935be45c94091845e19cc34695f88027024400d8012812305243718023003619040488bf5178a082460b8b328123024410480a10046190437192db10c61e8c1164149803605240488bf48293006c011800f041203fe644979717f2191c401881a801f0524007832b190a03fc0a6800f0656322a07fc01305be124c007832b065a055c3918b5700ab216c81086e30b11003e56a814d16260524586801305be218c3a5815706522a74588805501fe1a34ab0800e829b05340a881570572058c1818afa82c70524bfa8156829b0534587832b190d05360a68ad502c62acc19a83d31621058e0a4814d161a055c15c83030de60594588414d82ae0ae40a4832b029a32140b183030de605946444163978a487419780591911055eb338157064e30420abd66715a905261048149041205320a8c149029b0cb41958b5682932a741948ad481cf041c68940cfa43a08fca3d91c5240d02460a482d300260244067961b192e039c64b8c6f0dce52320a4c0cf05a6004c048961b18de2b1c373948d192d049e2e18029048e0b14847964f231d033e169801301222b6464b80cf158e039e56d82b9049a2bec0938c94819f0b4c34186e7019e03d42998c970df6190c8989867049a4594093868d192a2224afc40cf992e0b4c34186fb0a8a008c3208655060a038470b4091ae3a039c19a82d300261b9c37f91650ea2216c433868d0f761f7404883532eba2b1c1959561163902464f48271087e0cd419591f7033a033c02890df0d3101463e8881d00ea024402882da81cf05341698013066a049c2f186e70df656ec4e48b1f0dfe45943a882150656216c34a923f0f7606740e280e729360b6c3ba8148829b0b4c0098335024e178c37386fb2b762c7c37f832b2d7d052615a8e38824f18a4b61411583ee57e2088c3c30045043e11c94f92271019e2748066814b0c8c761409f803644645e783411c11009e04786528047043c01180271ef2045437884fd11822b8ca51850504ca044475080a5024e027c2dd8a2b29321b6204fc10f0036027c6318cb3184a2bac5ed81072455049e00d81110682049c011802709fa0454132873b0e5e528c28286d3091244640a68a2d2e1205220a6c0230916009c27e801b099e4624ac9812e82935a7c2c284de8223006c01186f1004e13f4087811504ca528c15c811130fe1b4c2448a2d0cd20d7c26f8891115a1792093c01b00461bc401384fd021e045413294a3065e534c2f282b9022261fc44886d3091228b4b8441118036008c378802709fa528c15c86d930fe136c9b68a912ce502960118027021e3de404f8cbd18ba2b9405281c50222015c0e4410f804e04544878022814b009c0858022804f006c01340678a9a019a013c027004602943778c5f021e2b3c0a48111029a049c0e4867502a20ae428281dd30fe555c603871526da4afc36c80f508f228f20a8c1490222009c62f810f159e14bc09380a5029a072433a86dd177e1bac01186ef0a0a0774aab82b92d3a61fc31c8edf065e21ec346957a824f02940a6810f024e4c820a6c027177e043c5678c5f1816534c7508149022214bc0e481150cea03742f686390f9e21fc839971f2ba505260138c5f021e2b3c5df8953014a008c08a86490b663e7c0a48c0b061a31742438fe72195052608a8023014a19242d98f9f004e254c104820502430ae4047410f804e052400e80f5004e2efc62f810f29a60d0409080a5041204440138bbf0dd6254c62f8115039219d431c814d18ba550443f88111bb20f44902868d2d421154a588156829b008c1048111039218e42dd86ef022a4cec24386d92e4261447d983b10e1e5262090cc0b0dbe1bac5a88b41039219e4889984d26ca152c09e972b18b9043e013895318be008c052811505721414274810f022219242d98f9f04e9043e01380230392317c33a86392e76026c62e8a25054e15349ff81570a9250540494057a6c201263ee80dc804f009c02b8ae70656012437583350242029408a81c90542437c56087d50d1a1f1cad485bb2bf2096c11795d30be20ae495f40578392009c02480570242043c19a943916d22cdc04d85f0821f052400e405780461b7436f81111116096a013c049066a04840118505039a009c0a680572176007480982092d59015e0a680490a0a073405280270242072419a83550fa64084832868d0faa1f1c2dd956100ae08bc08795d302c505360248505039a0cd4052802706aa1f4c8108121039241943468115029a16ec902810f02de0f7c570410f866a0d543e9902120ca1a343eb87bf0faa008c80985ed0d7a04448498649021d05360528115009214140e68335004e) (q (ReplayFast.packedGroup 6 0x44fc33a92390d26216c8109233086a15944918bb3185a0cd4458845f06b2067405341398036573c643410f80321b8c37f885d105a248c0878b5718d6519c011410f80321b8c37f885d1246043c5998be306520fda087c01902461b8c33a92390d261bfc43387dd10b6408491984350aca0cd445895e506b2067447f80d181a2029a077c01b003232145fa95d110ce1f7406e9409103503765fa80192ba2219c3ee8c8501ba05ec62140dd8136003a065c10f2479009e2da86810c0e49c42a89606804344ac42e87c706860084ae940198032003c0138d21216a51a2013c0cb172a03bc6238325004e349c00c8ce70cf61b7469694510536037483a92b30f720fd412c40ef81960064013800f01de193468240ef804e349c0658b950032339c33d86dd0a62322ca2693f880730d94b1c80388197032caa680cb0402081c15c80271a4e34b4ab898b9003d032e065801f0402081c07782b7317103be5fd80271a4e006467381391a0a0e1c33d813b105603ba09dcc47066e0ac437582070402032c00f89b520421eec39a82dd0d1a084430e98b88273327400740cb801e3274623801919ce009c693867b0c4e25d441886dd28d221846454027841234b45ca801919ce008c22d801b19164e44322938e803334b400c8d27019650040138763188d009e00c8d2704120c1c83c80cb280226d415e820d040a009a065c0191a4e003c011838d136a535400a8304803319d400c882d004618dcb2c80230c6e00644168675001e032c2e640efa8a21732065c38122aa341200cd451109219d4007801901961a2c23e84550d5e022c11c84990e01032e5ca8019109219d42e2800f0a92076c14d86b708aa1a0c04590f9217a421200cc019188e0de4077822f01962e54192936f28464f1a065c0ef045e21240658019188e19d400794b10cce08f409c868f003e003ca5883dd011a0de42a489b5009655ac2e6882b222e04ec5fd82b1066e0c4c09e8bab032504ee37b985f294e04040c9413981de003c11e8849019652c433383dd0032311c43f89b5151a2fec02590ae81df212433a800f01de2e54046868b04d20a4404586b081df2124341808b2855032e1bc867508aa411c35792ff0d1a4a8c00f408b8d1a1a3c077401981961ca400788490cea152409c8019002e2b24bbd808b2cf6012c22a93b9028e10a435791010d1a1a3c12280ee8273032c394800f109217144da8139172a105424193ad0642052c21998168273032c3948675136a003c046823f0ede120c14893ad0d624a243468a048197559c00740bd88b6008a054c3810045025609e817480431a344bd4013866a0f4c692400f8026006c0078b1319160c1400681c52232027c6ea82b92cea53d2008c67b20e9003e054801b004600440078b0d17ea321453b8cff038a13b4083813b280e47da007c0a9017a006c011800f0042130c51f8a69143a0cd408b8a090d0a02542728a752bde297433d9295187229e204ac021001e02a453484c30046171c53c40218152008c008802115aa5e1c07a838109da041cac6877f1012032c418946516ae57bc1cc84fd223238aa010c0230152006c0108ab32f3a2fa40e2838109da5b32010c0a900460cd404a81cd038a2c2c57f873b09da04e4290857d20ba2a6c01082990d9904e600785c71621025619a8023015202f400790c106aa152c3ea87d7105a20143bd87eb012a2bfc1c084ed25ae51941e5813915e62a741d2811f2bde0074378841f092d0256007833506aa1f643a590c10a9602a405e802302ae13b4627814d0a4202547b495ef08aa340c8078a9a82af003c19a90c10a9602a40ab8521003a02547b4873b09fa46542358e2122ba16920abc0a9001e0cd41aa87d70ef604ec083814d804a340a05ec01b00460044007863f161a2fd46428a7719fe0cd40e284ed020e49b41aa40a980460044054863f0c8a3492054c0a9054e02845a580bd002202a405082a709f621340a881dd029a032c6e9415189f65ccc3ac9124829b2a7456a8b0b096e27ca05ec0a9054e0534050c0a101790536703931908ed052653b8a3f1b56287450486cd2cb502a600d80230022003c0548a77147e27cc50e86dd0c7e0cd453c8675054247e49788a752bde2972054c0a90022052410e80232b6617ac23b82cb0671052688c80a9002205240a694a303b9053600d814d09f641bc39585eb0e0e11dc23f939f0eaa27fc0b6811b0f3a0e2ca6694be829b13ec5c6414980360cfc4ec91d512ba247471140a98036187c0a480a901660cfc4ec92b923aa257446d88b503b224740e2987b1bf1052600881490e521cb434595e8829305240a684ab2d2905361008149059e0b340fd872b0e0a5dd20a4c0110292081c100901109f612cc25a872b029a1c2cb78414dad360b420a4c207040240440a484fb2361052687f870f2f1d00461048010812b15f466a853515fd00460098011012a2bf4bc6814d2ee10256008801b0046004c0a48095172a4e446458ce70c8a5bba0a4c2a7172633945888bf919125e5c0a4807b066a055ca1c409580220a9c011800f014205345ab924115aa31ac322807b08b64bc46b180951a9105360508011054e006c011800f0c8a05340a8833515662ccc5f18be700f64bc40abc0971a91054686f83d30fb21d2cbb995e319c505360118649021611b46708fa08023) (ReplayFast.packedGroup 6 0x1bec02a820925ba054c05080710dc61bfc42e8805010e2c643b186ff10ce1f7480196e306a5021e37d8209041a5914050802309d602442fd808680e3054c02a92dd04121bec01186e301ea13ac37e885d100a01c404e80a1a9aa41e43b195ec813b0834b2280f5040a023c048c5b5013a194c99a8008810f449c00440718dc6008c02a80f509d61bf4431874b10ba20143ef87b102a6082437d8023054e49040388b5318e60a6c0ad8f8f0ec65f52038c6810b6a08249ed853106fa4f4c00483f910822c04bc040638cea62c202ac6fb060a44642d4403d9c2e384c1e08e0c80331a04b648114801f27849d740098012018c643803d00362f140078055270e127a007c00f00321c5402ac00900c6321c00d8bc5010e008a007c023001200f46448a3f00aa320c2798461001e01c488c8e45211211b2038c023001200646448063190e18ac51f8055190613cc230800f0e561a3c03894151c2501c638885e91ffd018e0118009147e015464184f3003200f464480630952163488c86450249018e01e8681003200f4007801b0012257451f805500463224641846100c613ec8448b4480c716cc32486ef0e521cac3898f9f0e8e36ec06a90f31c22556c9aa4055803213f4004800f007a006439d8c890046018c2a185a10a96015422d908918d5018e00c873b001e150c01e801b08aa01542a580630b4a570437884d7211249d2031c4fd0031015600c803d02160024643802300120064644801b178a1bb400787650cf2566c5ab403d801232240118009003200f4007845b08c231ac1198c82807b00246448009190a008c07780f5070228fc276803d0d0a20cc5ab403d804613b400480190c6e0e04007890f19064c443f440159b52008a009c5ef1be9002600c800f2176002400a801b00262e3c14c8023001e006467f803d0a86528c153861f282a05242768092807b002400a801b17ea004c5c7965b0fb21d2c0118d1b02563492009c009002a03bc6928019001e566c004801519fe1b7c150801b17ea1bac009801d00aa0c8c59b879b01222b0200ac013003600641048649002a240c2bc4015801e006444580150036004c32486ef15f21a3407e401580360064009810b17e62fe41048b330cf22fa400e86df24f22872009c01b0026005401e8209166500f600d801500322fe45fb868f0c5a2874009800f120a07344c08bf2802b004c00a803d04122e4201ec01900260054694800f0652596c3ec86810e96243c01e812b0045005619a80190026006c007821507a629e400a8b9301420a9c57c868d0d9616d4340866b1ec6243ca3d91092626347c0e68f20802b0824009c01b00122fd40098d228013006c0318015001e002404d8bb280c7002400d8bf90dba002400d8b330cfa0ca400a8bb327f20ae414c800f0c72018c197831d2436052c11788390f661ee441488530b9a1adc1bc83f308aa091c0668be280c7002400d8b3305324f0c3668022802b006400783330646005403194310606034415380a10ffa00745134063801200541998307001e1b742e28341166619f414c968328721f5429087b126020a9c03c8b31128d00560118009002a2874004801500c62fcc183801906820c8c199800f039a13cca7087d525c62f8c2a4868b01c2458470487131c41018e00c959b001d004614e833500e1002600483290022028403180d100320cd436e800f26ba01c485d947480e30ca41a987d70f4218e4a7b4009801e018c008801917262dd431c80232176612c95e800880c7003c2a4801101a2006436e8683121e40fc0508063065242ec5ce40638032018c346801101420b4c2e28b930d1e2e4437785bb2bf2481411781f70f36085c5a3871102cd018e00880d115f201c45c94011801e0b4c04d80c9001e006416983350022339407f8d1f0682003c011863f22c2008c00c820700c629e427981251c1103fe2a4873b20b9032600c800f2b36032433a86dd001e03bc1508b3700e21a345ea80230c6e171461b851703a503be00c90bb001d0326007801921760064064800e80230064007801121760326acd801c8023003c00c90bb0cf6003c16986dd00222cdc0648387013630da064c0dd0012008a038c12d20c90026150867b066a1bac22d95e32d424ac4424884b10a61a4c348882d0fbe1e843ee837b0f56100c004835907aa067406487f100e1004606e800f05a6340c1c380110646026c62240dd8c7e008a068c67d0cea2e4a01ecd1d007a347a053c4f300450156007809b1885006600c80a700aa4b7400d864301a22f14ae8885d10c61ec43d1874b041202845ab820d040a089c0ad8215064a321c0908c1081a3029c00c864300aa006c895885d10c61ec43a580d104121df459940d1814e0a8400c86432256219c3ee88630f46002442d90210dc60cd483288b110360d6434886930e460674919857101a1029e02a801b003232241048b93065203fc0114055803600640078055191234945fc863d0dce1bfc42e885b10ce1f1c81087bb0fba4194458965b087e2e4c04d8c451daa40340f3955080ab006c05380a101ba029c0508019003618d433a86e30dfe218c41d82a1178a503c09c868d0686015460840a7803203bc31a8019003603bc371867524721a340878b850272006433a800f0dc648e43468bd50032048c37186ff10c61e8c00488670fba))) (q (ReplayFast.packedGroup 6 0x46403680091a261494a438ba30532314c6c498572be501ee0b0806d001200340e2809d012e01ec6298d890142039c1d54097801a0274036816101aa314c15c81c52fa6025a04ec06d1a6657ac9a4809c814301b40048c531b12186c1d5409782c201ec103820129ea34fc15c89d319320c14195936122221f4c2dd902101fa351400f407f803603dca01407b80fe03dc5d18d3f05366164590832d00124824294822f082a01ec818804b1c7a521a03dcba31a7e0a6cc2c8b21065a33d404b807b30fa0a9c6a4407f993201b603f8b2101c201b405180a100fe2c8406687d52b52344c9b4803717460a6400d8305082a25fc35191d11e51033603f8b2106564d8469f40a3824601fcc558d33164202848fc81dd010e355a036cc5301462e8c048806d1a65028e629807f164201b469998ab2db61f5405195a901a2344a051cc5300da1cf485497c280ff326403f806713a601fc0518c53193201b603680ee8147028cb17407f819a14f403f8c53029e5cc42ac40cd9932033469f82a12d163264629806d227d033664c80671a662e8c209809118a50286c2b87492f85020eb27800880ff326403f8d3317460c1c6c48083216a521c4e38d3e810734cc67a85270a62002468984f92b0501fe0488ba280cf34cc066806719ea327400e94871a2600e4629812b1a66538405287d50fb62044413807f001257ac23d850907d622ea03fcc9d0df2121c5448d131a66274c9ba854b29260adc103891080cf327401c8c531a6601fc54494e100ce1f543e980090f8e40840504039825600e40918d3313a6043c0418d33021e00e4091812119ea5c3c29680cd025b0d5480995130fa50486699810f0072048c341968b00124e3409083550faa1f4c40890210e721cdc34686c1233657c42844121819a34ca041c2bf0b6e4a240418009027a1dbc09090d4825700e46998c050256314c087812c825700e4699812b001214f4243812d0a96146c09e807f0f8904b606690c0825734cc01c854d00fe4302094d347001100e65448329174632741918c53040e0ae4699810f0e4a048c4e981cd0cae2594375919b180a00e4100911082470cd404e41218faa1f4c4089021219d00d601a814b13a608fc2418fb6806b0484394803502421ca4a37800919ea149cbe18d3f1932051c0a5813d022a150c5d189c7053a0ca419787f50faa212419a8d83180a070415f86f92a4219749c086d91a26169c9f48455272d0486a3780091932048c090832f066a0c7415f8c04824734fc64c8cf528de002429397c3022a04f40a58147216a344c23d81230a16483c1e8812917460ca44e3829d065e0cd43988c051dda54841f6822f0f2904a60a5823f0662594c33685670b765652091cc9919ea002429389d3102e21cc1948ba30572081c04d8c61310d048669f8c9919ea149c08a89c71746140c8f8823f2bbe4a2418f9051057e0b1c36b812f26b1045685a9486821f15942a588a92bd503fe23d852b07dd019e2b2801d1a262c5c0338b2081fb0cbc19a954f180903be89f82a11a7d01b669f832313a61f4c3ee9021292a007c2dd91f507be0f8c67a97c300da344c2409727180a4f3ca5540d5801232641998b21006e344c06a83ab01c3071454440d5820e2a22068ca530b823012066c1cd1511032664c813d29ba027600d8c048123326419983290496159414c93c30faa1f4c810809119ea0274c2c89c10fea2c8400e8087186502862439591250204f42a596e0813b326419986b9290e1cdc23f854b250257aa048c7d320421f543e387dd19320ccc19485650cfe14b403687f51a261ae435e873725ce152cb9195ea810f006c182407f839a0032038c4a73025017e15c94f51432546a028c2a100a101566c68daa80a3506c86f403d9b8e141c71340279c6e008a00cc01b0031008629d80088033015401e8019004e1774ae5820d25ba081480882090df6194c028805f0dc61bfc42f807116562a5401087631525008610482050d021b6c7bd802116a628bc59f40718dc61bfc43187a303bd017e02a803d0032009c37d865300a20a8411687a510ce44aa028c5e304121774ae586e30dfe218c42d88670f4640843dd87dd00be08b41498299053e2cec5528335116241948fb843f0d320674028405f8dc61bfc42f82091082083496e820520221a0436d8b5f179a2b7401087ed183228bc6394027807a006402a8205041a1a042da92dd04121bec36d94012eee54c41bc989320821b8c37f885d10b61f1c810805f00e231cc5af8c1315ba151c9eb97db004d01c61029401072e1a04a989041054e624c038829901f501c6a0086810b6a2cec45890650a961a34ab1822f03ee520c806918b174a2d3403f81290692223202fc055007a006437d82090dc61bfc153805f060a565a02fc8630e960a9c2da97770046017c5a9944b25861afc5ae405f853603ea01ec64700450066038815300aa1bec050803d0032194a01ec20d0d02008ca009119010e46844e2803c8033015400c80a102a60814106868125ba008c2ee8091013a017c4e29340813b015496e820d040a006404885dd02a6027401140a180aa01c40a98205041a4b7437d802308da021c9c385dd0ca6024404ed1191b51024634085fd312d021e01194012342050a038c05504124b7437186ff10ba20140a982a7010e01c4b718f8e80e3) (q (ReplayFast.packedGroup 6 0x3423f82cd022a0e3c25682cf0236001c09e80f903da07cc7de90cb305104f610e9760822b01cc00d973308da05f408a411b8bba0b3c1014115860a07740c88f3c81f33b947e181351c22445479e40f181f203c4257872d0036011c08985e125724922089d7e700e6194a07cc0730956151c29f82cf2232077407c40ff80520b1484781f1291e56b2060d48f2b5a0c82059c1b1038101de71f85071c8d01ce03984fb00361bc408a89ff08fe01dc1b380c1209101de03980ff273e1cac32796d080e713ec00d86f1022a27fc23f8a65076601cc9cf872b03f65b44165886a80e713ec00d86f1022a27fc1d9847f0226046c07f84af299a01cc03b80b32572136c8bf909902a21ff208ac6f109f6006ca19847725224d1439681ab073a045488e92df2409045627d9345252211dc07f86f1003628d207fc4fb01fe11dc2ee929081ff1bc427d801b08fe046c08989ff23be419a060c0c10f3a54da009c549002605dc1048178802706b42a485430a8e064c08a813d002603d40a380ff029904f608a81930a8606b403f85470a92043c2f880e701ff1b7c10d80fe80270ccc08a8193035a151c00986df0d72028cbdf87368027148488980130a4221b481091130d82089a08ac1930a8606b403f85470a9214842a6814d027a17c412d83330dbe08ac39387dd21be0452115c6770229064e03f8543035a08ac2a6807f0a8608ac0b885470a9206b41168153021e039c1048035070e064c006422d80fe05c41168233841200d2116c5490646051c2a380f500fe150c11581ad0a420e1c00684e9216211740a4422b829a0c8c2f8419389d2064a113c5210e5a40f439c868d2be1087e26684bb004d00260d68008843713a40064219838602f435b402da21251ec0169313261501bebbd806e842f00bc12398170cde1134b764193a85a4dd207cd3370019023634589b901ee065404685490d1600341038201041e07548b69525209e460c66794f1032603e4b32420f93760b3c04f420b81fa19e407b402b80562982102ce5329ae373a003c01b040a187c1828006840b602c232400789f2001a03cd47b221211d2003d0e51c264394101821d0e3e003429f81e91c1a110c1b39049210244949e7847f040a4cdc26a80f1312a001c16080791c1e22746e2420588fe4f3c892858f0b3e4f1416098948407446470b4023879a008a0ffc3a7004507e61db802283e70efc01141ed8792008a0f4c3c10045079e319802283cb0f1401141e3870a008a0f0c3bb0045077e1c1802283b713b401141d988c2008a0e9c3b90045072627280228387191401141c18a06158a0dfc5032049002628d8008837b147400441b78a3e00220dac3df001106ce2888008835f1554004415582aa00220a7c14f001106b629e8008835714e400441878a6e00220b5c4870011058e2699738828336c40a0415f86ea28b2000c0d30001056e96e857882af0c8c8eb405b8dba016a0a1c5b302d501c61b58070800310d400040eb8e5a082a020caab073100ae2e28a4c80271ba400f400f81d6056c0098843001214a40ab84f9054a40ec00740138026003c37a80eb02b65ccc23f93cf09f244940c392d523ea0f8c2dd94a707124de2009c0eb02b65ccc27c800f07220e3c0c394ad25aa5e2a007c0eb02b614840af818725aa120489284f9279e545c8fa8555005643c400984d9093a4eb41238777001e0104ab14013803e00d42d7815f030e03ac0ad81430d1e008cac0801282bf03ac0118163003e056ca5997331086057c01a4175803603420afc379001214a409c813b0e4218949a7882d1092057c0664013a11600d400f80230026152c27c965082c7056c01b80ea828704ec29a814281d7056c075884302e9056e0b1878502b506a636f8c03173e32546788329066a4d6a0d3c37f0045068e22c8022834300940064197aa5a003201cc1c50019006600c8038806b006401a408b8032022a04fc019013d003600c800c832b00645c1419180322c6a0c5c01913bd007e00c801e831300644f2418780322bf20c1c019313d05fe00c980682fb0064663417980322dfa0bbc0192f8505d600c97a282e70064c2b417180325fba0b7c019298903ae00c80ea82db00645e74167803237da0b2c0192991058e00c938a82b700642b94157803223aa0a9c0191835053600c8c928293006464f4147803231d20a1c01919f504f600c8cee82770064593413980322a9a095c0191715048e00c8ba8824300645b04115803234e2087c019186903f600c8b4e81ef006462b40ef80322ef2073c019187d038600c894c81ab006459e40d180323022066c01915bd032e00c8acc8193006458440a380323462050c019070e082401a402d862e0a12015c02d0056253a04ecb3b05422caa04bc6850b7608e4a7c869d051d0246a60802f05a24d0c0799103111901eeb48800880f31464004406d86fa008a033cfeb086e10e201ac035193100e6169879f003d00d6033807b164200e403682b9006a4a22036c067007201ec590806d0012274c6298d89064634fc86f83d30d0a1f543ee801f0f8e16ec85a81150192344c29287272f860234b94869b0195019e03d8b2100ce00e603d8b21174601e469980910072314a03cc09717460a64194807b164201b42a1807f18a65a0c3ea98570f62447c12c807905c1025e07b807b1642) (ReplayFast.packedGroup 6 0x3c9401a80372396510445040358e561ca4b2393b72ef642f41a88216805b556c1ae847508da5eb400f40298022006c87585bb2905002e00382b9002a1bc41b889d9002e41041678fb70022528c88c801b30fe43ac1da80c3085a4424135915f068e55646d590bd14b23d9c7cb8ee31e4a002c05b4017800e005416780112946000c00e86f122320ae400d987f21d6122c08181550296077400b80b1089e44241d986e509b65564792976509c60c2c23196df03b24dc200bc0070de200a415c837113b2005c6e885bb0769008600d8bc6802b001c008801b21d60ae44ec94f5008e1bc498a8371098e12f486381f501e622348a980908023001c15c80110e2a53d402387090072276400d9119004200d401686d90c0216f40a18015250627141ae888c806b001c010864900221c5415c94f50e1200e402f870f003643ac4ec96390db201c4397806f12fe486c14684c722e9008600380110e2a53d438789d9004200d44068071808e0614c274035800e004415c87090db2174c327402180220084327402d8da61294bbe4021800e0ae438a94f5008e1c2438785db0ba61cbc36c84a12ef9004615c801b30fe004200fca4f1119004600382b900e21c2c54880030e2244644ec8a3700221cb400f802706be00b4369848b2082193c0b58021076640fcb7686688043001c03882b90e1644640018a370022007c013802d1522276424590410c9e0d7c396802102be4812010c00713b20ae4038870b15220b3c88c8003146e004400f8027005a122c7db82a72082193c29080210a8207746c6803730d6283402a91cb045e01cc01a402d9522036a00fc0070e5a0ae4038870b15221c4400d801f005a150403c835d0bca2244527875e805b11b4ad3904d111a293c26d401f800e243c81f846c8023001c03882cf05721c2c548871113b21cbc2ed864f26da213c36c8fb70022007c4b9802d2ace45ecbb1402d800e05ac15c884f0e5e006c87580372b0a196ca0996b2803f1a0c2364011800e276415c80710e162a44388872f0bb6193c9b6884f1f6e1b640018a372232087c7b4800700e2000c00e82b90e162a4488c8a37004e0d7c2ed864f26da1b640b5884f2d2e19cc167871113b200b401b80ff03ba08bc00f8d8d1ba600448e58073a0622282016d119043e000c00d956702be19c401690bd01725b64726407180fe01cc00394f500e20ae44ec864f20b21bbc2de8a3680e701fc03982b929ea011c88c89d900be4cdc7098dfb1c16074c7068dab0402193c2fb982a80ff446410485dd054e017c99b8dab1bf501ce00d91c501d9017e003801b00be42ec06b81dc807312b451b4035a232374c6ea800722320ae400d987f13b21c54167801f0402015200fc0070e2a0b3c9b6982b040e0152009d1051e4900460ee86dd133a3552003c003000d003e14580c3017e02bc16486cb0b7634d437a96a90ce1001e0038011001e004c051814902761b7c03f803901ed004e008800f000e004c07a82a100fe039c0398b37227e1a3435e94870faa0f6cab140138022003c00386df0026033459b807f0195004e009807f0022060c003800f003e00440078209006a18e40549076803f1b7c0a9812102de4adc00f85bb0dbe21b485187270f7260dc8188083028e08bc23d813f1f9a143a041c7270f7260dc8188147045e020a009c0072b52004a039c0f500220324195800f000e039c0b282a118622cda009c7d50542065a008c01b000e01cc050807f01ce03dc07786df02da0a84009817101fa410c9cd80110a4a14c43468035021e06d444b4013800e01cc050807f01de03dc0b68059003e0a841a080e101ce004c04f8e7f0d0a1cf40468ac50d1a0254107810e814301cc03f8152813f18e411940958d0a48141a0816d060a61441b480a11f5502360eb81d5209e5a0418295f901763ed2043c683036a16ec951866f0d1a08bca2c4073860e0c1404f403980720292003c00702f2001c1048176801b0724471400780e6001c39080a302e6052403f808d001a03dc09d8107038a0654b6083ab0faa00840b581b5036e1e2404a4073810e001c03f80c1041219cc03940c180fe03dc09d813f029201fc07b820902465a0c3ea87c729b205d2039c5b5036a01ec8dc8249155e07f40394087841201fc83c8189010d022e2a5854d00f5001e00380c102f201fc83c8675006a059c043c08729a9001e060816f0cf204843398723003603549cd808b045e1e6c003820a818319d411940819c2e07cc708407382d6432a035d84530fd006695b829b1ab6153c6ae4007800e007c4ec800f00e6048c0a4806b006a16d4a7480d1060a0062039c00702fe05bc00f82b913b2020436f80730cf205cc0bc81210b6a08340938b1522220352040c007003e000c064812b031603d43478039120901ce0b7801f001e05fc42a874b1359001e15c80070b66432c427816b006e0ae43408158800f05cc0019487006a0ae437a85bb109e1b640b58037045e003c0bf816f000e01cc09c81a1024101ce007817f206100de15c80c0800f048c9fc8148800701cc001803501ba001c0018073003619540b782a701f5001e0018073010200dc554400380e6006c1828073000e44944d0817d0005001e03980f10036001c343839102265e24af6953b01f20c147df8fbb1c2e07e4b138fc681f3309c003c11900e6)))) (q (q (ReplayFast.packedGroup 6 0x6c26b4005802e00a4002859b230a01e4ab393fc8053025405681dd014215240d68181006245b4aaa802d25be00a2050c01b0141017602e91152a7102860568db10fc2005c002800b0182025403c80810b7643e439786150c321964260916d0732038c0e780a081db006c04d40e98592005a05fc1ad1cfd02861a080a10173386c70f81e51c45028621180b9175d025600d815a800b006c002820714ca001404080a1012a07742dd8201232e5304c1540058006006c04080a1012a02fc7208a55088e110c0028616817f006c04080be81af015406b8a80817f02848b682a7012a36c406a800b01d2381405f8f9703da3e4a074c2a71b5601543f089ce81cf17f40a2802c816727e486f89ec806309ac059402d802e009c03d802d0061038e01481bc80d706e4035834081c307640d18c72813b0a6c04e40db812a169206bc1d9039229c206ad47b23d9034608090a680fb03a416b807c817f25f405f40cd813e005a018ce2900623922064c34101923f8c7e880cba0060724a9440c98682387c063d00301522eda049c0f5015201b463740078126001a060c4fb000d02fe5b58006817757bc00340b7a35a001a058d59b000d02be7a58006815b528c00340a7921e001a051d243000d028638b8006813f1c4400340958e76001a048c70d000d0236385800681071bc400340818dde001a03fc649000d01ee38a800680f31c4c00340778462001a039d70717e100460088b0680c70044581405f80222ac202bc017059e017c004d119001601c400d85650012018c70f933f00ae391470182251bde1f841458db11c96329439884c51c8d018e03880628013002c038800900c7387c00d897c8013002c038801b0aca007403992b900c6387c801807700123d5203bc01b267e15940e3916921e606b42a4854d216201b45d7406381c60502004c0710016006c25f8063098a22748018da11c8e041c2a6800922d101ce00580710aca006c70f933f2cc63292031c01b00c501c600d801e80df006c8754069ac7a1a8a033c2cf002d017e00d800b003e446402f95291c3d017e00391190036007c00594a30c3e017c031d33f1c3d017e02b8e1f03b6400a02bc007002e392438a8e4480ab076c053825a8097076c71040258cee086200ac007007a365c38a8da28023004400e8529008d00460088015004a006c5f6403f825a1ce4350857a804b344407a832b066a437c3ec874b0faa1f1c9a6802504b6011c00581bb1875009607a82a1011633640e18998802b006c00380f506564464005801f2006009415090df0faa204400a810b0d0216d401f97031bf900fe003804709fa446437898472d4a0f4424e94992f3e009c36c96ed081a11e49ee8f68802b096c00a81dd03b23d1c7f88f2a804b03d45f88c3d14e207141574011800e00fc12d801106061b7407a832b009619d4150935d004a286a025c03f04b6001c00883030e761b7407a8bf114e20714811958500c5011e00384fd0de21cec0c3816b035e3dca01fc00701ea072c36e832b002e0c0c0238bf12182408c2a5854d007d011e07a81cb0656015a01fc07b00c500f60e18da6807344646d940378386392201ac1c301ba2a1a002c007044600143698de08063078471a402d805a07940f98e24805b38bc0fc8e3a80530814014802d00ee3732016c1e5007900a672381e51c59005e00d801f002e2ff200fc00b0681005e00d9119003e082400582a71652005c6fd401f800e002c5db8003200602a400895290392446406e8e171c26382c3878399003e4584c07401fa67e54a48b4811d03ba071c0838d908033386c70e81d31c41005e14d829922dd00463fe800680170084003801722320ae400d90bb0016004487589d9268637b400c8df3000e1bc40f081e91be200b46f54019800e004400b9119003643ac9a182cf1b26528c378800b1bda0ae4c3f90bb13b2006400f8f252ab200a411281e103d238146ff802d8e2649942ef90090096559c2eb92570b7100a600381611b7a03a40cc94ef0ee61dd43b68c490f2e043408481d10062077c0e48e2f024a559c8f2401f8572006ca86951a8033001c00880172232006c8759343059e364ca5186f1057261fc85d800b13b202b405880c728f63f6444697650e26052c0a782772ace070427086cf091253ac8208fb70f5a11b403380191b7a069407482d7007d00660f380dd0352343a00bc0070de2001c15c80170022528c88c801b30fe002c875801909c2542c44681eb003e008601082a6803f07747928d931bda118c0e18c49003e36f4a7787790eea1f9c721836104260664885401f9dc23d9c7b8819929de0a543ba910a8033001c15c8017002253d4a5181dd0c22007488c801b30fe002c87589d90d9e122c244816b003e3edc8208037015a454c85e80131aee5564231830b114259b48e5868f0031005e003800b0022006c87582cf0e321cec98c8e0d26863fc4040401581ea01a422b400b800e0ae400a86f106e20044a5180030036276416780171f6e4104a2a800b076600a430584bd20de00b401a951b039e401c842800700220a9ca51800322320ae400d987f21d636bc4e797651b562944b6c97a7034e3e6201ac00713b20ae400a86f106e20b3c00b8fb70022002c82080290c1612f4153906f02d61814a518003003a446400d987f21d6363402a8a0d30d6) (q (ReplayFast.packedGroup 6 0x54a400490f303b244640e1803d020a00dcb248b4928a500260018013007a04142a4805b08da002201cc0ad2232017400d8039257201aa02ec013007a007c083966300da017456e406b80365d940fb800f801e1f8201cc03d0072388c03a96632cd5017e00d806a8027004c150805d00be01d40388073000a006c8b68e070c5a002c76e4075800a006c3654073a2da5d9202fc01300ba007c36f801b007a0414039800b0682017c00182a10036446452f889d031e150c2a4952901962ebc0e682a91e620ca403a8b2880e7004c150805d007a007c083801b00160d048b4815c80bb01cc02e801b007a0a9c10491c5003e041c010806122d202b46eb8beb1c45017601e8105054e26ec0308021055a01b40cd807528a5004e00d8013001601dc02e806d00e702b4b31406d803600f408282a7068226ec03082ad033600e202ec01b00ee0d0402e805f80be018e88c976480bf000c00d803d020a00ec87480ad007243cc0978549212201a201ccdd7026200e202ec01b00ee0d0400291190d965d92009c03d003e041c00d8ab9066a004c037802100b9004e0018013007a007c083801b15721b7c565901902ae1e6c9cd8b23045e1a34056801d26ba19ccafc4013807a007c083801b15720cd4375829100be2b2c80c82b1015a118c00982112165017e037805d815a004e00d81dd08c62494a3d8012803f000c07a805d05420044001805d003e082407a801b05422fc4688833501da0d0488c80dd1c45017600180ad00be03d412d81cd003a007c104801b00ba01cc06f80a501362ec202ec003015a017c07a825b039a00f4082801f0402006c19a83590fa64084aa081ad00c601b4002805d01aa0884bb2406d82520d047954063820a4714836916b2cc6375a02fc00301ea096c0e6801f0412006c0ee805f0022018c31c8a0b066a47147a6401f80060a9cb7180030036002c00f9119200637f2034c46d017100f6036803d003601bc342823f0d464f2c03c403d80d201b400d8083223208240018341038600f47118017018e38ba03ac01b0c7208245db406980ea006c037911900d201e60338d9280eb006c03c406d80f6006c1538003015a015488c801f001601b403a829b165101ee00d800b00f3007c88c807500ef62148b7407580ce3662036c1c3000d019606881be80b7038463680bd1921015e014804a809f000c00e40018d1a178c027800101320222018c00317e1000600d85e3009e1b2c018802900021a3c88c800b003e000cbcf80570bba2f345dd83330031015e98480ab018e0062029c00301e9013e02780010d1e079c00d800b003e44645dd83331c45013e000868f00362f32000c68f0002000c07a911905a6007c00581e7148e44cc011c1db1c4600a4710400180020ca419a829906a61f5c3d081e72009000634780010046002cbc040238d1e1a34000821500060c8c195833505a6178c3b880530442002c1a08c3d004613a47b580290412013c3108c5080a727e45ea804480472b2c05885f08003008c3138001009f085419a82d30bc61b2c0388f6c8047000402782d30d1e1ba42f1868d174208543658a87066a0b4c033805300460d046288f6b1d960ac409b90b280a71a14543833505a6138c013872f015a148469881cd12ca1f0c859854d01160ac40d680cf1839013e19a82d30d1e178c346804f004e015c1048915112e1a042da83772082122c05b404f8d96558ca0082092c7a284402781db00062e22027cf95139e51ec0324001866a0b4c10a8001003e44649c38de880031a3434780010dd20854014833505a6178c5d08a870ee208840018d1100460d046288f6b02ae0ac427490b31a62071405889e880471a1415c987f047e2ad45ea93cb00ce47446c640018b5e187c19a86e9042a000402780532c0900060368215066a01e416d86dd0b5e01dc15a82150c3e0cd434a86970dd201ec2f9883f107a20ec41787dd0fde220c1a9835511620a7c0ce80c500ea04d40e6881f0aa6016c000802280f7047c014861f074a137c2a588b111021e8411440798dba16bc0368077056a0acc10a861f066a1a5434b86e90f7a1f043a787bf105a20ec44387d72dfe22c41a98355053e06740ff80d903c6172a03bc6e910ae1ef4a4d406d806200a419a86e908f21b2410a949b29521f042a5883b2c065bfa00bd83d002d003e007801680af024400b4031811a005a016c2cb002d00a603d8016804f01e400b40058006005c0168029000a45b403f807b0732009c30180311bd6015c0368dfe80af00c4002916d005201fc016839904da38a406980671b36015c0388e1a80af005c002916d00fe00b41cc8029006238a40738e31086a015c03d80270e6238b410f8601010a36d40d2813300f9015e00b8031000a01ec8b6807f005a0e647154031802e001403d916d005201fc0168399004e180c01880571c0a01b61539055258e456c46e809680af00a40888056805b00b40ee85410d06028a016c017000a027cab340298006005c072800520b601ec040802d24ea00a2018c093054250fc679806d1a2100b601684431c8202ec00282a722da01fc01880770036002c00f80c71bf901de018800522da0a9c072802d0bfa37fc8a392a28063005c002905b005a17f403f809f00f601dcb7180a928aa006c00f8dab03b63f4a016c017000a416c03d80810053) (ReplayFast.packedGroup 5 0x1f6c41387d320420024002807f0032008433987210cea283400f80350176022c4ce803e8043002c00780450646000c15080110dbe0024014861f20860144290804f08aa02ba00fc00f000619d450680bb14f900660078071223200ac0198e1a8023002c00780450006006c029802105420c8c0bd83d30dd61e6c9a587d9005e08bc346874b0b7647840128026801f01c488c8003001200a40258e2100a601541508dfd054e02ec47a8e1f0222386c1048032800701c400591190036000c029800900ee015c52340038046003c00280710016446400d800900ee187c014807f009200cc00c83b30bee000c0168011203200ec023801f008a288cb6a92c113f1000e01980090052006c005807700e24464236805d00063882016c0090052020c0058543014e5cf406d95a701d601940d74023801e0014038800b2232006c0048077005201fc5328049004600dc01a854900825e04339801907663884018804301b6106c0b1802d009900c602780551b56410a011c01b0016003c03b800900fe187c0089019003e2a1c0228a2313f20ac43758533022e284404380bb061a2a0200fc0712232008a007c01f00c2006c0f3800f0061018600f80710016446400d800903ce01dc014804b001e288a02fce2f005238aa00fc01f0036002c76e80712232002402b8a8a803b007405f40038006035a02ac00300a9005e001801680bb000c064405b8006031a008c003002100ae001802a8083000c020404980066172021c01d2e5d00f600e90888077000cbaa40398006400a01bc01d22c100d600e903e8067000c1cc402f800629ba013c00314b500860018a1a803f000c68a400783b6001a00ec0cd0011004e3278008800f001caca80611ca1001e7d28a57000d003e0008215066a4194b6788810d8e5a3a004c0030012006c009889d00be179499f800f22325d9403382a72f8a098c056801d2cc6063472b97c713f202cc02489f4801f004c00d81f72572003a009c0130076004c00d80e900ce43a436587e103de020405680b50186007c0218021288e60ac01796d30c1242740e095730366009c13340218086006c3f080b503de1b2c074808e803f006c009800900de4cfc1a0801f004236ac6fe40218006006c004806f267e0d0400f86cb015a020407481f704d20824345819f00d1007e00d912e8027002400d8013003e008499f401f8026018400997c500364714004801f14b2388a00fc06700260a9c125801b238a002400282631afe007c7698ee71e9a00cc46381690aad007e00997c5001200d2009c00b0012006c99f834100c50026038800b007a007c083801b020a00e403b9169015a))) (q (ReplayFast.packedGroup 3 0x10400a810722d1003600180090016006c00780450022006450b8059148a01fc52180a9003e0c94be38a01003a02c40068a40803f006400780030036285c004861f00220164522807f148602a433a86df0016011400f8a3b0a6241d200fc01b142e1bac1588683010e00d497289ec8033002c007804500060a8419190df0fb21d2c0128019003e0f4c531401f8006002400c864f0016003c02283230542004436f801b007a25e429989c7003e008405d8a0f162a27f2010c00b008a0c8c00182a1003629fc58a8a1e803f004429980030016003c022832321be1f6c41381c903b248c200cc0030016003c022832321be) (q (ReplayFast.packedGroup 1 0x24014861f223201fc76e93871be20854000800704120272002d11900060024014801b0016003499f803903b6187c041800500fe299402d805f002e) (ReplayFast.packedGroup 0 0x800500250006001801b0016003499f803903b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37875 : (runProg 6 (evenMask 217) (s37875,get4 s37875 0) p37875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h28 h63 h64 h76 h82 h84 h90 h94 h96 h100 h107 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37875 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,Z7852,(R u1 Z4 1)⟩,⟨(R u90 (R u82 Z895 82) 90),(R (R Z4771 u76 76) u96 96),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1949,(R Z5491 u120 120),Z1949,Z1949⟩,⟨Z2647,(R Z6832 u4 4),Z2647,Z2647⟩⟩,⟨⟨Z270,Z3883,Z270,Z270⟩,⟨(R u71 Z1165 71),(R (R Z4886 u76 76) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),(R Z5615 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6944,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4223,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,Z5014,Z1393,Z1393⟩,⟨(R (R Z2294 u76 76) u100 100),Z5763,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7341,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z682,(R Z4506 u100 100),Z682,Z682⟩,⟨Z1726,Z5269,Z1726,Z1726⟩,⟨Z2481,(R Z6723 u4 4),Z2481,Z2481⟩,⟨Z3443,Z7674,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R Z4807 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1971,(R Z5525 u100 100),Z1971,Z1971⟩,⟨Z2667,(R Z6852 u4 4),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z308 7),(R Z3996 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u20 Z1200 20),Z4931,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2163,(R Z5653 u100 100),Z2163,Z2163⟩,⟨Z2881,(R Z6996 u28 28),Z2881,Z2881⟩⟩,⟨⟨Z514,(R Z4319 u96 96),Z514,Z514⟩,⟨(R (R Z1498 u94 94) u125 125),Z5045,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2348,Z5821,Z2348,Z2348⟩,⟨(R u62 Z3191 62),Z7412,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4578 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1763,(R Z5300 u120 120),Z1763,Z1763⟩,⟨Z2501,(R Z6743 u4 4),Z2501,Z2501⟩,⟨Z3510,Z7725,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1060,(R (R Z4831 u76 76) u96 96),Z1060,Z1060⟩,⟨(R u71 Z2007 71),Z5559,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2683,(R Z6870 u4 4),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z331 71),(R Z4031 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z4969,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2220 107),(R Z5687 u100 100),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u57 Z2940 57),Z7035,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z620,Z4396,Z620,Z620⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5223 u100 100),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u126 Z2388 126),(R Z5866 u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3321,(R Z7450 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z758,Z4666,Z758,Z758⟩,⟨Z1826,(R Z5432 u96 96),Z1826,Z1826⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6764 u4 4),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3577,(R Z7754 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3861,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u82 Z1109 82),(R Z4853 u76 76),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2047,(R (R Z5592 u96 96) u100 100),Z2047,Z2047⟩,⟨(R u117 Z2757 117),Z6920,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z367 71),Z4102,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1366 u28 28),(R Z4991 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2241 107),Z5725,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3018,Z7225,Z3018,Z3018⟩⟩,⟨⟨Z652,(R Z4447 u96 96),Z652,Z652⟩,⟨(R u1 Z1672 1),(R Z5245 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2440 107),Z6497,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3384,(R Z7578 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4722 u120 120),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u117 Z1911 117),Z5454,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2607 u122 122),(R Z6790 u4 4),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3633,Z7804,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3712,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z4776 u76 76),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1953,(R Z5506 u120 120),Z1953,Z1953⟩,⟨Z2655,(R (R Z6839 u4 4) u28 28),Z2655,Z2655⟩⟩,⟨⟨Z290,(R Z3895 u76 76),Z290,Z290⟩,⟨(R u71 Z1172 71),(R Z4892 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5629 u96 96) u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z2816 126),(R Z6972 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z461 u26 26),Z4231,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1461,Z5019,Z1461,Z1461⟩,⟨(R Z2316 u61 61),Z5769,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3105,Z7350,Z3105,Z3105⟩⟩,⟨⟨Z689,Z4527,Z689,Z689⟩,⟨Z1734,(R Z5274 u120 120),Z1734,Z1734⟩,⟨Z2486,(R Z6727 u4 4),Z2486,Z2486⟩,⟨Z3452,(R Z7691 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u20 (R (R Z994 u4 4) u18 18) 20) u28 28),(R Z4815 u76 76),(R (R u20 (R (R Z994 u4 4) u18 18) 20) u28 28),(R (R u20 (R (R Z994 u4 4) u18 18) 20) u28 28)⟩,⟨Z1975,(R Z5530 u100 100),Z1975,Z1975⟩,⟨Z2671,(R Z6858 u4 4),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z318 71),(R Z4006 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4952,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2173,(R (R Z5660 u100 100) u120 120),Z2173,Z2173⟩,⟨Z2888,Z7005,Z2888,Z2888⟩⟩,⟨⟨(R u107 Z532 107),Z4339,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u62 Z1515 62),Z5208,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2358 62),(R Z5829 u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3201 126),(R Z7434 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4623,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1771,(R Z5310 u120 120),Z1771,Z1771⟩,⟨Z2505,(R Z6747 u4 4),Z2505,Z2505⟩,⟨Z3522,Z7732,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1070,(R (R Z4836 u76 76) u96 96),Z1070,Z1070⟩,⟨(R u71 Z2016 71),Z5566,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2694,(R Z6876 u4 4),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z336 7),(R Z4043 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z4974,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u107 Z2224 107),(R Z5693 u100 100),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u57 Z2947 57),Z7077,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z629,(R Z4411 u120 120),Z629,Z629⟩,⟨(R Z1605 u127 127),Z5228,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2394 126),Z6057,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3333,Z7457,Z3333,Z3333⟩⟩,⟨⟨Z772,(R Z4681 u120 120),Z772,Z772⟩,⟨Z1835,(R Z5437 u96 96),Z1835,Z1835⟩,⟨(R Z2582 u18 18),(R Z6772 u4 4),(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3593,(R Z7762 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),(R Z4860 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2058,(R Z5598 u96 96),Z2058,Z2058⟩,⟨(R (R u117 Z2766 117) u125 125),Z6926,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4115,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R Z4996 u100 100),Z1372,Z1372⟩,⟨Z2255,Z5732,Z2255,Z2255⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7285,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z663,(R Z4463 u96 96),Z663,Z663⟩,⟨(R u65 Z1692 65),(R Z5251 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2456,(R Z6549 u28 28),Z2456,Z2456⟩,⟨Z3390,(R Z7592 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z825 1),(R Z4736 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1925,Z5465,Z1925,Z1925⟩,⟨Z2623,(R Z6809 u4 4),Z2623,Z2623⟩,⟨Z3653,Z7814,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R (R Z4781 u76 76) u120 120),Z917,Z917⟩,⟨Z1957,(R Z5513 u96 96),Z1957,Z1957⟩,⟨Z2659,(R (R Z6843 u4 4) u28 28),Z2659,Z2659⟩⟩,⟨⟨Z295,(R Z3974 u76 76),Z295,Z295⟩,⟨Z1182,Z4922,Z1182,Z1182⟩,⟨Z2136,(R (R Z5635 u96 96) u120 120),Z2136,Z2136⟩,⟨(R u63 Z2833 63),Z6979,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z473,(R Z4242 u120 120),Z473,Z473⟩,⟨(R Z1472 u61 61),(R Z5033 u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2325,(R Z5776 u120 120),Z2325,Z2325⟩,⟨Z3115,Z7364,Z3115,Z3115⟩⟩,⟨⟨(R Z702 u94 94),(R Z4543 u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1755,Z5287,Z1755,Z1755⟩,⟨Z2490,(R Z6733 u4 4),Z2490,Z2490⟩,⟨Z3458,Z7699,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3780,Z35,Z35⟩,⟨Z1044,(R Z4820 u76 76),Z1044,Z1044⟩,⟨(R u7 Z1984 7),Z5536,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u20 Z2675 20),(R Z6862 u4 4),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4018 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),Z4956,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2183 u122 122),(R Z5666 u100 100),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2900 u64 64),Z7022,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z547,(R Z4359 u120 120),Z547,Z547⟩,⟨Z1554,Z5212,Z1554,Z1554⟩,⟨(R u62 Z2365 62),(R Z5840 u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u63 Z3231 63),Z7442,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4640 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u107 Z1805 107),Z5421,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2515 57),(R (R Z6754 u4 4) u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3528,(R Z7737 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3831,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u18 18),(R (R Z4842 u76 76) u100 100),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u71 Z2022 71),(R Z5574 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6880 u4 4),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z343 7),Z4067,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z4980 u96 96),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u107 Z2230 107),(R Z5700 u100 100),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 Z2957 121),Z7139,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z637,(R (R Z4423 u96 96) u100 100),Z637,Z637⟩,⟨Z1620,(R (R Z5235 u96 96) u100 100),Z1620,Z1620⟩,⟨(R u63 Z2415 63),Z6269,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3341,Z7464,Z3341,Z3341⟩⟩,⟨⟨Z780,Z4687,Z780,Z780⟩,⟨Z1871,(R Z5443 u100 100),Z1871,Z1871⟩,⟨Z2589,(R Z6780 u4 4),Z2589,Z2589⟩,⟨Z3613,Z7771,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z4865 u76 76) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5603 u96 96),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6930,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4200,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1377,Z5002,Z1377,Z1377⟩,⟨Z2259,Z5738,Z2259,Z2259⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7320,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z667,(R Z4486 u100 100),Z667,Z667⟩,⟨(R u65 Z1700 65),(R Z5256 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,(R Z6714 u4 4),Z2463,Z2463⟩,⟨Z3422,Z7621,Z3422,Z3422⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4741 u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1931,(R Z5470 u120 120),Z1931,Z1931⟩,⟨Z2635,(R Z6814 u4 4),Z2635,Z2635⟩,⟨Z3663,Z7830,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R (R Z4801 u76 76) u100 100),Z958,Z958⟩,⟨Z1965,(R (R Z5518 u96 96) u120 120),Z1965,Z1965⟩,⟨Z2663,(R (R Z6847 u4 4) u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z302 7),(R Z3991 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u20 Z1193 20),Z4926,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2159,(R Z5641 u96 96),Z2159,Z2159⟩,⟨(R Z2848 u53 53),Z6989,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u90 Z485 90),Z4247,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1490,(R Z5039 u120 120),Z1490,Z1490⟩,⟨(R Z2342 u125 125),(R Z5786 u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R Z3119 u122 122),Z7390,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z710 7),Z4564,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1759 u100 100),Z5293,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2497,(R Z6739 u4 4),Z2497,Z2497⟩,⟨Z3500,Z7707,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3787,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4826 u76 76) u96 96) u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1992 7),Z5544,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u20 Z2679 20),(R Z6866 u4 4),(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4023 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4963 u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2188 u122 122),(R Z5680 u100 100),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2933 57),Z7027,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R Z4376 u100 100),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨(R u63 Z1571 63),Z5217,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u126 Z2380 126),(R Z5850 u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7446 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),Z4654,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,Z5426,Z1820,Z1820⟩,⟨(R u121 Z2542 121),(R Z6759 u4 4),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,(R Z7743 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u18 18),(R (R Z4847 u76 76) u100 100),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2041,(R (R Z5587 u96 96) u100 100),Z2041,Z2041⟩,⟨(R u117 Z2748 117),Z6905,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4091,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1361,(R Z4985 u96 96),Z1361,Z1361⟩,⟨(R u107 Z2237 107),Z5711,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7192 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z647,(R Z4432 u96 96),Z647,Z647⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5240 u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2431,Z6325,Z2431,Z2431⟩,⟨Z3376,Z7482,Z3376,Z3376⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4700 u120 120),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u117 Z1900 117),(R Z5448 u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2598,(R Z6785 u4 4),Z2598,Z2598⟩,⟨Z3617,Z7787,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z247,Z3879,Z247,Z247⟩,⟨(R u7 Z1148 7),(R (R Z4880 u76 76) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z5610 u96 96),Z2083,Z2083⟩,⟨(R u62 Z2787 62),(R Z6936 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4208 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,Z5007,Z1389,Z1389⟩,⟨(R u107 Z2269 107),Z5745,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7337,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z677,(R (R Z4501 u100 100) u120 120),Z677,Z677⟩,⟨Z1712,Z5262,Z1712,Z1712⟩,⟨(R Z2477 u64 64),(R Z6719 u4 4),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3430,(R Z7647 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4748 u76 76) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1945,(R Z5485 u120 120),Z1945,Z1945⟩,⟨Z2643,(R Z6825 u4 4),Z2643,Z2643⟩,⟨Z3675,Z7844,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z897 82),(R (R Z4772 u76 76) u100 100),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1950,Z5494,Z1950,Z1950⟩,⟨Z2649,(R Z6834 u4 4),Z2649,Z2649⟩⟩,⟨⟨Z287,Z3884,Z287,Z287⟩,⟨(R u71 Z1167 71),(R Z4887 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z5625 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6945,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z436,Z4224,Z436,Z436⟩,⟨(R u90 Z1424 90),Z5015,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2295,(R Z5765 u120 120),Z2295,Z2295⟩,⟨(R (R Z3097 u28 28) u64 64),Z7342,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z683,Z4515,Z683,Z683⟩,⟨Z1727,Z5270,Z1727,Z1727⟩,⟨Z2482,(R Z6724 u4 4),Z2482,Z2482⟩,⟨Z3446,Z7678,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z968 u84 84),(R (R Z4810 u76 76) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1972,(R Z5526 u100 100),Z1972,Z1972⟩,⟨Z2668,(R Z6854 u4 4),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z3999 u76 76) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1202,Z4932,Z1202,Z1202⟩,⟨Z2164,(R Z5656 u100 100),Z2164,Z2164⟩,⟨Z2882,(R Z6999 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R Z515 u43 43),(R Z4322 u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u62 Z1504 62),(R Z5048 u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2351 62),Z5823,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 Z3192 62),Z7414,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4579 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1764 u100 100),Z5301,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2502,(R Z6744 u4 4),Z2502,Z2502⟩,⟨Z3512,Z7727,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3824,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u117 Z1062 117),(R (R Z4832 u76 76) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2010 71),Z5560,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u20 Z2684 20),(R Z6872 u4 4),(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4038 u76 76) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),Z4971,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2221 107),(R Z5688 u100 100),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u57 Z2941 57),Z7059,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z621,Z4399,Z621,Z621⟩,⟨(R (R Z1602 u96 96) u127 127),Z5224,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u126 Z2390 126),(R Z5957 u4 4),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3322,(R Z7451 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z761,Z4667,Z761,Z761⟩,⟨Z1829,(R Z5433 u96 96),Z1829,Z1829⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6767 u4 4),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3579,(R Z7759 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3862,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u82 Z1114 82),(R Z4854 u76 76),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2048,(R (R Z5593 u96 96) u100 100),Z2048,Z2048⟩,⟨(R u117 Z2758 117),Z6921,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z368 71),Z4103,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1368,(R Z4992 u100 100),Z1368,Z1368⟩,⟨Z2242,Z5727,Z2242,Z2242⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7246,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z653,(R Z4448 u96 96),Z653,Z653⟩,⟨(R u1 Z1674 1),(R Z5247 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2451 u127 127),Z6513,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3385,Z7579,Z3385,Z3385⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4723 u120 120),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u117 Z1914 117),Z5456,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2613,(R Z6791 u4 4),Z2613,Z2613⟩,⟨Z3644,Z7808,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3713,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 Z909 82),(R Z4777 u76 76),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1954,(R (R Z5509 u96 96) u100 100),Z1954,Z1954⟩,⟨Z2656,(R (R Z6840 u4 4) u28 28),Z2656,Z2656⟩⟩,⟨⟨Z291,Z3947,Z291,Z291⟩,⟨(R u71 Z1174 71),(R (R Z4895 u76 76) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5630 u96 96),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z2818 126),Z6973,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z462,Z4232,Z462,Z462⟩,⟨(R Z1469 u61 61),Z5029,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2318 u61 61),(R Z5771 u120 120),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3106,(R Z7356 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z693,Z4531,Z693,Z693⟩,⟨Z1743,Z5275,Z1743,Z1743⟩,⟨Z2487,(R Z6729 u4 4),Z2487,Z2487⟩,⟨Z3454,(R Z7692 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R Z4816 u76 76),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨Z1976,Z5532,Z1976,Z1976⟩,⟨Z2672,(R Z6859 u4 4),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z319 71),(R Z4007 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z4953 u96 96),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2175,(R Z5661 u100 100),Z2175,Z2175⟩,⟨Z2894,Z7006,Z2894,Z2894⟩⟩,⟨⟨(R u107 Z535 107),Z4342,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u62 Z1516 62),(R Z5209 u96 96),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2360 62),Z5830,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3202 126),Z7435,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4627,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1787 u43 43),(R Z5418 u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2506,(R Z6749 u4 4),Z2506,Z2506⟩,⟨Z3524,(R Z7733 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3828,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1076,(R (R Z4838 u76 76) u100 100),Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z5567,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6877 u4 4),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4044 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1317 90),(R Z4976 u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u107 Z2225 107),(R (R Z5695 u100 100) u120 120),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7098,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z631,Z4415,Z631,Z631⟩,⟨Z1608,Z5229,Z1608,Z1608⟩,⟨Z2401,Z6145,Z2401,Z2401⟩,⟨Z3335,Z7458,Z3335,Z3335⟩⟩,⟨⟨Z774,(R Z4683 u120 120),Z774,Z774⟩,⟨(R Z1842 u4 4),(R Z5438 u96 96),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨(R Z2584 u18 18),(R Z6773 u4 4),(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3594,(R Z7763 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z4861 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,(R Z5600 u96 96),Z2071,Z2071⟩,⟨(R (R u117 Z2767 117) u125 125),Z6927,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4116,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R Z4997 u100 100),Z1373,Z1373⟩,⟨Z2256,Z5733,Z2256,Z2256⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7295,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z664,(R Z4471 u100 100),Z664,Z664⟩,⟨(R u65 Z1694 65),(R Z5252 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2458,Z6577,Z2458,Z2458⟩,⟨Z3412,Z7601,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z827 1),(R Z4737 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1927,Z5466,Z1927,Z1927⟩,⟨Z2632,(R Z6810 u4 4),Z2632,Z2632⟩,⟨Z3654,Z7818,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z924 20),(R Z4782 u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1959,(R Z5514 u96 96),Z1959,Z1959⟩,⟨Z2660,(R (R Z6844 u4 4) u28 28),Z2660,Z2660⟩⟩,⟨⟨Z296,(R Z3975 u76 76),Z296,Z296⟩,⟨(R u20 Z1187 20),Z4923,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2145,(R Z5636 u96 96),Z2145,Z2145⟩,⟨(R u63 Z2834 63),Z6981,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4243 u120 120),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1473 u61 61),Z5034,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2334,Z5777,Z2334,Z2334⟩,⟨Z3116,Z7372,Z3116,Z3116⟩⟩,⟨⟨(R Z703 u94 94),Z4547,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1756,(R Z5289 u120 120),Z1756,Z1756⟩,⟨Z2491,(R Z6735 u4 4),Z2491,Z2491⟩,⟨Z3469,Z7700,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1046 u53 53),(R Z4821 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1986 7),(R Z5539 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u20 Z2676 20),(R Z6863 u4 4),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4019 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1250 57),Z4958,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2185 u122 122),(R Z5667 u100 100),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2902 u64 64),Z7023,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z550,Z4363,Z550,Z550⟩,⟨(R u63 Z1557 63),Z5214,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 Z2367 62),Z5841,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7443,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4643,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 Z1808 107),Z5423,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2535 121),(R Z6755 u4 4),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,(R Z7739 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3832,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1099 u18 18),(R (R Z4843 u76 76) u100 100),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u71 Z2023 71),Z5575,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6881 u4 4),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4071 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,(R Z4981 u96 96),Z1341,Z1341⟩,⟨(R u107 Z2232 107),(R (R Z5705 u100 100) u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z2961 121),Z7143,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z641,(R (R Z4424 u96 96) u100 100),Z641,Z641⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5236 u96 96),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2423 u43 43),Z6273,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3372,Z7470,Z3372,Z3372⟩⟩,⟨⟨Z783,Z4688,Z783,Z783⟩,⟨(R Z1894 u53 53),(R Z5444 u100 100),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u82 Z2590 82),(R Z6782 u4 4),(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3614,Z7772,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3876,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z4866 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2080 u120 120),(R (R Z5605 u96 96) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z2772,Z6931,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z418 65),(R Z4203 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,Z5004,Z1378,Z1378⟩,⟨Z2260,(R Z5740 u120 120),Z2260,Z2260⟩,⟨(R u121 Z3048 121),Z7332,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z673,(R Z4492 u100 100),Z673,Z673⟩,⟨(R u65 Z1701 65),Z5258,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2467,(R Z6715 u4 4),Z2467,Z2467⟩,⟨Z3424,Z7630,Z3424,Z3424⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z4743 u76 76),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1935,Z5481,Z1935,Z1935⟩,⟨Z2637,(R Z6816 u4 4),Z2637,Z2637⟩,⟨Z3671,Z7831,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,(R Z4803 u76 76),Z961,Z961⟩,⟨Z1966,(R Z5519 u96 96),Z1966,Z1966⟩,⟨Z2664,(R Z6848 u4 4),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z304 7),(R Z3993 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z1195 20),Z4927,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2160,(R (R Z5644 u96 96) u120 120),Z2160,Z2160⟩,⟨(R u117 Z2863 117),Z6990,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u90 Z486 90),Z4315,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5040,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2344 u125 125),Z5817,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R Z3120 u122 122),Z7391,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z713 7),Z4567,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u100 100),(R Z5295 u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2498,(R Z6740 u4 4),Z2498,Z2498⟩,⟨Z3501,Z7710,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1054,(R (R Z4827 u76 76) u96 96),Z1054,Z1054⟩,⟨(R u7 Z1993 7),Z5545,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2680,(R Z6867 u4 4),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z328 71),(R Z4026 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4966 u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u107 Z2216 107),(R Z5681 u100 100),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z2936 57),Z7028,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),Z4379,(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1590,(R Z5219 u120 120),Z1590,Z1590⟩,⟨(R u126 Z2382 126),(R Z5854 u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3302 126),(R Z7447 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4655,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1821,(R Z5428 u120 120),Z1821,Z1821⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6760 u4 4),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3572,(R Z7746 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u82 Z1103 82),(R Z4849 u76 76),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2042,(R (R Z5588 u96 96) u100 100),Z2042,Z2042⟩,⟨(R u117 Z2749 117),Z6911,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z364 71),Z4092,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1362 u28 28),(R Z4986 u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2238 107),Z5712,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7197,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z649,(R Z4439 u96 96),Z649,Z649⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5241 u96 96),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u107 Z2432 107),Z6405,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3378,Z7483,Z3378,Z3378⟩⟩,⟨⟨(R Z806 u76 76),Z4702,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1902,(R Z5449 u100 100),Z1902,Z1902⟩,⟨(R u82 Z2599 82),(R Z6786 u4 4),(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3618,Z7788,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z267,Z3880,Z267,Z267⟩,⟨(R u71 Z1158 71),(R Z4881 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R Z5611 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z2789 62),Z6937,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4211,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R Z5009 u120 120),Z1390,Z1390⟩,⟨(R u107 Z2271 107),(R Z5750 u120 120),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3071,Z7338,Z3071,Z3071⟩⟩,⟨⟨Z678,(R (R Z4502 u100 100) u120 120),Z678,Z678⟩,⟨Z1715,Z5263,Z1715,Z1715⟩,⟨(R Z2478 u64 64),(R Z6720 u4 4),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3434,(R Z7650 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z853 65),(R Z4749 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1946,Z5486,Z1946,Z1946⟩,⟨Z2644,(R (R Z6829 u4 4) u28 28),Z2644,Z2644⟩,⟨Z3677,Z7845,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z4773 u76 76),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1951,Z5497,Z1951,Z1951⟩,⟨Z2651,(R Z6835 u4 4),Z2651,Z2651⟩⟩,⟨⟨Z288,Z3885,Z288,Z288⟩,⟨(R u71 Z1169 71),(R Z4889 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R Z5626 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6965,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z440,Z4226,Z440,Z440⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5016,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2299,Z5766,Z2299,Z2299⟩,⟨Z3102,(R Z7343 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z685,Z4523,Z685,Z685⟩,⟨Z1728,Z5271,Z1728,Z1728⟩,⟨Z2484,(R Z6725 u4 4),Z2484,Z2484⟩,⟨Z3447,Z7683,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z977 20),(R (R Z4813 u76 76) u96 96),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1973,(R Z5527 u100 100),Z1973,Z1973⟩,⟨Z2669,(R Z6856 u4 4),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4002 u76 76) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z4934 u120 120),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2166,(R Z5657 u100 100),Z2166,Z2166⟩,⟨Z2884,Z7003,Z2884,Z2884⟩⟩,⟨⟨(R Z518 u43 43),(R Z4324 u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u62 Z1509 62),Z5049,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2354 62),(R Z5825 u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 Z3193 62),Z7421,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z722 7),Z4582,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R Z5304 u120 120),Z1765,Z1765⟩,⟨Z2503,(R Z6745 u4 4),Z2503,Z2503⟩,⟨Z3515,Z7729,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1064 117),(R (R Z4833 u76 76) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2012 71),(R Z5563 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u20 Z2685 20),(R Z6874 u4 4),(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4039 u76 76) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),Z4972,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2222 107),(R (R Z5690 u100 100) u120 120),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u57 Z2945 57),Z7063,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z626,Z4400,Z626,Z626⟩,⟨(R (R Z1603 u96 96) u127 127),Z5225,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u126 Z2391 126),(R Z5961 u4 4),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3323,Z7455,Z3323,Z3323⟩⟩,⟨⟨Z770,Z4675,Z770,Z770⟩,⟨Z1830,(R Z5435 u96 96),Z1830,Z1830⟩,⟨Z2560,(R (R Z6769 u4 4) u28 28),Z2560,Z2560⟩,⟨Z3589,(R Z7760 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3863,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u82 Z1115 82),(R (R Z4856 u76 76) u120 120),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2052,(R (R (R Z5595 u96 96) u100 100) u120 120),Z2052,Z2052⟩,⟨(R u117 Z2761 117),(R Z6922 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4110 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1369,(R Z4994 u100 100),Z1369,Z1369⟩,⟨Z2253,(R Z5729 u120 120),Z2253,Z2253⟩,⟨(R u57 Z3020 57),(R Z7252 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z654,(R Z4451 u96 96),Z654,Z654⟩,⟨(R u1 Z1675 1),(R Z5248 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2454,Z6525,Z2454,Z2454⟩,⟨Z3386,Z7583,Z3386,Z3386⟩⟩,⟨⟨Z811,(R Z4724 u120 120),Z811,Z811⟩,⟨Z1919,Z5457,Z1919,Z1919⟩,⟨Z2619,(R Z6807 u4 4),Z2619,Z2619⟩,⟨Z3645,Z7810,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3715,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z4778 u76 76),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1955,(R Z5510 u96 96),Z1955,Z1955⟩,⟨Z2657,(R (R Z6841 u4 4) u28 28),Z2657,Z2657⟩⟩,⟨⟨Z293,Z3955,Z293,Z293⟩,⟨(R u71 Z1175 71),(R Z4896 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),(R Z5632 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2825,Z6976,Z2825,Z2825⟩⟩,⟨⟨(R Z463 u26 26),Z4234,(R Z463 u26 26),(R Z463 u26 26)⟩,⟨(R Z1470 u61 61),Z5030,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2319 u61 61),Z5772,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3107,(R Z7357 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R Z699 u94 94),Z4535,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1744,Z5285,Z1744,Z1744⟩,⟨Z2488,(R Z6731 u4 4),Z2488,Z2488⟩,⟨Z3455,(R Z7693 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u20 (R (R Z996 u4 4) u18 18) 20) u28 28),(R Z4818 u76 76),(R (R u20 (R (R Z996 u4 4) u18 18) 20) u28 28),(R (R u20 (R (R Z996 u4 4) u18 18) 20) u28 28)⟩,⟨Z1977,Z5534,Z1977,Z1977⟩,⟨(R u20 Z2673 20),(R Z6860 u4 4),(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4010 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z4954 u100 100),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2177,(R Z5664 u100 100),Z2177,Z2177⟩,⟨Z2897,Z7012,Z2897,Z2897⟩⟩,⟨⟨(R u107 Z538 107),Z4343,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u62 Z1520 62),(R Z5210 u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2362 62),(R Z5835 u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3207 126),Z7439,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4631,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1791 u43 43),(R Z5419 u100 100),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2507,(R Z6751 u4 4),Z2507,Z2507⟩,⟨Z3525,(R Z7734 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨Z1079,(R (R Z4839 u76 76) u100 100),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z5569 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6878 u4 4),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4055,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z4977,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u107 Z2226 107),(R Z5696 u100 100),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 Z2955 121),Z7126,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z632,Z4416,Z632,Z632⟩,⟨Z1609,(R Z5232 u120 120),Z1609,Z1609⟩,⟨(R u63 Z2404 63),Z6209,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3337,Z7459,Z3337,Z3337⟩⟩,⟨⟨Z777,(R Z4684 u120 120),Z777,Z777⟩,⟨(R Z1843 u4 4),(R (R Z5440 u96 96) u120 120),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R Z2586 u18 18),(R Z6774 u4 4),(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3595,(R Z7764 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3873,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z4862 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5601 u96 96),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6928,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4195,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1374,(R (R Z4999 u100 100) u120 120),Z1374,Z1374⟩,⟨Z2257,(R Z5735 u120 120),Z2257,Z2257⟩,⟨(R u57 Z3033 57),Z7298,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z665,(R Z4474 u100 100),Z665,Z665⟩,⟨(R u65 Z1695 65),(R Z5253 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,Z6593,Z2459,Z2459⟩,⟨Z3413,Z7603,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4738 u76 76) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1928,Z5467,Z1928,Z1928⟩,⟨Z2633,(R Z6811 u4 4),Z2633,Z2633⟩,⟨Z3656,Z7820,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z926 20),(R Z4799 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1962,(R Z5515 u96 96),Z1962,Z1962⟩,⟨Z2661,(R (R Z6845 u4 4) u28 28),Z2661,Z2661⟩⟩,⟨⟨Z297,(R Z3983 u76 76),Z297,Z297⟩,⟨(R u20 Z1189 20),(R Z4924 u96 96),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2151,(R Z5638 u96 96),Z2151,Z2151⟩,⟨(R u63 Z2842 63),Z6986,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4244 u120 120),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1485,Z5036,Z1485,Z1485⟩,⟨Z2336,(R Z5780 u120 120),Z2336,Z2336⟩,⟨Z3117,Z7388,Z3117,Z3117⟩⟩,⟨⟨(R Z704 u94 94),Z4559,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1757,Z5290,Z1757,Z1757⟩,⟨Z2493,(R Z6737 u4 4),Z2493,Z2493⟩,⟨Z3470,Z7701,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1049 u53 53),(R (R Z4823 u76 76) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1987 7),Z5540,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2677,(R Z6864 u4 4),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z325 71),(R Z4020 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1251 57),Z4959,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2186 u122 122),(R (R Z5669 u100 100) u120 120),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2903 u64 64),Z7024,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z553,(R Z4369 u96 96),Z553,Z553⟩,⟨(R u63 Z1560 63),Z5215,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 Z2368 62),(R Z5844 u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7444 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4644,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1814 u100 100),Z5424,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6756 u4 4),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3531,(R Z7740 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1100,(R (R Z4844 u76 76) u100 100),Z1100,Z1100⟩,⟨Z2030,Z5579,Z2030,Z2030⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6883 u4 4),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4079,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1355,(R Z4983 u96 96),Z1355,Z1355⟩,⟨(R u107 Z2233 107),Z5709,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z2962 121),Z7165,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z644,(R Z4427 u96 96),Z644,Z644⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5237 u96 96),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u107 Z2428 107),Z6305,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3373,Z7479,Z3373,Z3373⟩⟩,⟨⟨Z788,(R Z4698 u120 120),Z788,Z788⟩,⟨(R Z1897 u53 53),(R Z5446 u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u82 Z2593 82),(R (R Z6783 u4 4) u28 28),(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3615,Z7773,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3877,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R Z4876 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5606 u96 96),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u62 Z2783 62),Z6934,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4206 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,Z5005,Z1384,Z1384⟩,⟨Z2261,Z5741,Z2261,Z2261⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7333 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z675,(R Z4495 u100 100),Z675,Z675⟩,⟨(R u65 Z1703 65),Z5260,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,(R Z6716 u4 4),Z2472,Z2472⟩,⟨Z3425,Z7631,Z3425,Z3425⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z4745 u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1937,Z5482,Z1937,Z1937⟩,⟨Z2640,(R (R Z6819 u4 4) u28 28),Z2640,Z2640⟩,⟨Z3672,Z7833,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),(R Z4805 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1968,(R Z5521 u100 100),Z1968,Z1968⟩,⟨Z2665,(R Z6849 u4 4),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z306 7),(R Z3994 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1197,Z4929,Z1197,Z1197⟩,⟨Z2161,(R Z5645 u96 96),Z2161,Z2161⟩,⟨(R u117 Z2864 117),(R Z6993 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z488 u76 76),Z4316,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5042,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2345 u125 125),Z5818,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R Z3121 u122 122),Z7393,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z714 7),Z4570,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1761 u100 100),Z5296,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2499,(R Z6741 u4 4),Z2499,Z2499⟩,⟨Z3503,Z7719,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3791,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u117 Z1056 117),(R (R Z4828 u76 76) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1995 7),(R Z5548 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u20 Z2681 20),(R Z6868 u4 4),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4027 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4967 u100 100),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u107 Z2217 107),(R Z5682 u100 100),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u57 Z2937 57),Z7029,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z599,Z4383,Z599,Z599⟩,⟨Z1591,Z5220,Z1591,Z1591⟩,⟨(R u126 Z2384 126),Z5855,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7448 u28 28),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4662 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1823,Z5429,Z1823,Z1823⟩,⟨(R u121 Z2547 121),(R Z6762 u4 4),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,(R Z7750 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3859,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1105,(R Z4851 u76 76),Z1105,Z1105⟩,⟨Z2044,(R (R Z5590 u96 96) u100 100),Z2044,Z2044⟩,⟨(R u117 Z2752 117),Z6917,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u71 Z365 71),Z4094,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1363 u28 28),(R (R Z4988 u96 96) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2239 107),(R Z5714 u120 120),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7199,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z650,(R Z4440 u96 96),Z650,Z650⟩,⟨Z1659,(R Z5242 u96 96),Z1659,Z1659⟩,⟨(R u107 Z2434 107),Z6445,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3380,Z7485,Z3380,Z3380⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z4703,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u117 Z1903 117),(R (R Z5451 u100 100) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u82 Z2602 82),(R Z6788 u4 4),(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3619,Z7791,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z268,Z3881,Z268,Z268⟩,⟨(R u71 Z1161 71),(R Z4883 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2091 57),(R Z5612 u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z2790 62),Z6940,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4215,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,Z5010,Z1391,Z1391⟩,⟨(R u107 Z2274 107),Z5761,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3092 u64 64),Z7339,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z679,(R (R Z4503 u100 100) u120 120),Z679,Z679⟩,⟨Z1723,(R Z5265 u120 120),Z1723,Z1723⟩,⟨(R Z2479 u64 64),(R (R Z6721 u4 4) u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3437,Z7654,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z854 65),(R Z4769 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1947,Z5488,Z1947,Z1947⟩,⟨Z2645,(R Z6830 u4 4),Z2645,Z2645⟩,⟨Z3679,Z7849,Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z4774 u76 76),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1952,Z5501,Z1952,Z1952⟩,⟨Z2652,(R Z6837 u4 4),Z2652,Z2652⟩⟩,⟨⟨Z289,Z3886,Z289,Z289⟩,⟨(R u71 Z1171 71),(R (R Z4891 u76 76) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5627 u96 96),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z2815 126),Z6971,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z453,Z4227,Z453,Z453⟩,⟨Z1447,(R Z5018 u120 120),Z1447,Z1447⟩,⟨Z2310,Z5768,Z2310,Z2310⟩,⟨Z3104,Z7348,Z3104,Z3104⟩⟩,⟨⟨Z687,Z4525,Z687,Z687⟩,⟨Z1729,Z5272,Z1729,Z1729⟩,⟨Z2485,(R Z6726 u4 4),Z2485,Z2485⟩,⟨Z3451,(R Z7688 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R Z4814 u76 76) u100 100),(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨Z1974,(R (R Z5529 u100 100) u120 120),Z1974,Z1974⟩,⟨(R u20 Z2670 20),(R Z6857 u4 4),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4004 u76 76) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z4935,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2171,(R Z5658 u100 100),Z2171,Z2171⟩,⟨Z2885,Z7004,Z2885,Z2885⟩⟩,⟨⟨(R Z519 u43 43),Z4331,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u62 Z1510 62),(R Z5054 u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2356 62),Z5826,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7431,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4583,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1768,Z5305,Z1768,Z1768⟩,⟨Z2504,(R Z6746 u4 4),Z2504,Z2504⟩,⟨Z3519,Z7730,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3826,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u117 Z1067 117),(R (R (R Z4835 u76 76) u96 96) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2013 71),Z5564,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u20 Z2686 20),(R Z6875 u4 4),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z334,(R Z4042 u76 76),Z334,Z334⟩,⟨(R u121 Z1280 121),Z4973,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2223 107),(R Z5691 u100 100),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u57 Z2946 57),Z7073,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z628,Z4403,Z628,Z628⟩,⟨(R (R Z1604 u96 96) u127 127),Z5227,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u126 Z2393 126),(R Z5985 u4 4),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3328,Z7456,Z3328,Z3328⟩⟩,⟨⟨Z771,Z4676,Z771,Z771⟩,⟨Z1832,(R Z5436 u96 96),Z1832,Z1832⟩,⟨Z2581,(R Z6771 u4 4),Z2581,Z2581⟩,⟨Z3591,(R Z7761 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z194,Z3864,Z194,Z194⟩,⟨(R u82 Z1121 82),(R Z4857 u76 76),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2054,(R (R Z5596 u96 96) u100 100),Z2054,Z2054⟩,⟨(R u117 Z2764 117),Z6923,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4111 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1370,(R Z4995 u100 100),Z1370,Z1370⟩,⟨Z2254,Z5730,Z2254,Z2254⟩,⟨(R u57 Z3022 57),Z7263,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z657,(R (R Z4459 u96 96) u120 120),Z657,Z657⟩,⟨(R u65 Z1689 65),(R Z5250 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2455,(R Z6533 u28 28),Z2455,Z2455⟩,⟨Z3388,Z7586,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z823 1),(R Z4734 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,(R Z5461 u120 120),Z1924,Z1924⟩,⟨Z2620,(R (R Z6808 u4 4) u28 28),Z2620,Z2620⟩,⟨Z3651,Z7812,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3733,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u82 Z913 82) u84 84),(R Z4779 u76 76),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1956,(R Z5511 u96 96),Z1956,Z1956⟩,⟨Z2658,(R (R Z6842 u4 4) u28 28),Z2658,Z2658⟩⟩,⟨⟨Z294,(R Z3963 u120 120),Z294,Z294⟩,⟨Z1177,(R (R Z4901 u76 76) u120 120),Z1177,Z1177⟩,⟨(R u121 Z2128 121),(R Z5633 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 Z2830 63),Z6978,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u90 Z472 90),Z4235,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1471 u61 61),Z5031,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2320 u61 61),Z5774,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3114,(R Z7360 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R Z701 u94 94),(R Z4542 u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1746,Z5286,Z1746,Z1746⟩,⟨Z2489,(R Z6732 u4 4),Z2489,Z2489⟩,⟨Z3456,(R Z7695 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3778,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z4819 u76 76),Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z5535,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2674,(R Z6861 u4 4),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z321 71),(R Z4011 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,Z4955,Z1235,Z1235⟩,⟨Z2180,(R Z5665 u100 100),Z2180,Z2180⟩,⟨(R Z2899 u64 64),Z7016,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4351,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1553,Z5211,Z1553,Z1553⟩,⟨(R u62 Z2364 62),Z5838,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7440,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4639 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u107 Z1802 107),Z5420,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u57 Z2509 57),(R Z6753 u4 4),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3527,(R Z7736 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1097 u18 18),(R (R Z4841 u76 76) u100 100),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u71 Z2021 71),Z5570,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6879 u4 4),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4063,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z4979 u96 96) u100 100),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u107 Z2228 107),(R (R Z5699 u100 100) u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 Z2956 121),(R Z7132 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z635,(R (R Z4422 u96 96) u100 100),Z635,Z635⟩,⟨Z1614,Z5233,Z1614,Z1614⟩,⟨(R u63 Z2411 63),Z6245,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3339,Z7460,Z3339,Z3339⟩⟩,⟨⟨Z779,Z4686,Z779,Z779⟩,⟨(R Z1844 u4 4),(R Z5441 u96 96),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2587,(R Z6777 u4 4),Z2587,Z2587⟩,⟨Z3596,(R Z7768 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3874,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z4863 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2078 u100 100),(R Z5602 u96 96),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6929,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u1 Z401 1),Z4199,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1375,(R Z5000 u100 100),Z1375,Z1375⟩,⟨Z2258,Z5736,Z2258,Z2258⟩,⟨(R u121 Z3046 121),Z7302,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z666,(R Z4475 u100 100),Z666,Z666⟩,⟨(R u65 Z1698 65),(R (R Z5255 u100 100) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,(R Z6713 u4 4),Z2461,Z2461⟩,⟨Z3415,Z7615,Z3415,Z3415⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4739 u76 76) u100 100),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1930,Z5468,Z1930,Z1930⟩,⟨Z2634,(R Z6813 u4 4),Z2634,Z2634⟩,⟨Z3658,Z7822,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R (R Z4800 u76 76) u96 96),Z943,Z943⟩,⟨Z1963,(R Z5516 u96 96),Z1963,Z1963⟩,⟨Z2662,(R (R Z6846 u4 4) u28 28),Z2662,Z2662⟩⟩,⟨⟨Z298,(R Z3990 u76 76),Z298,Z298⟩,⟨Z1191,(R Z4925 u100 100),Z1191,Z1191⟩,⟨Z2157,(R (R Z5640 u96 96) u120 120),Z2157,Z2157⟩,⟨(R u63 Z2843 63),Z6988,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z484,Z4246,Z484,Z484⟩,⟨Z1487,Z5037,Z1487,Z1487⟩,⟨Z2339,Z5781,Z2339,Z2339⟩,⟨(R Z3118 u122 122),Z7389,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z707 7),Z4562,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,Z5292,Z1758,Z1758⟩,⟨Z2495,(R (R Z6738 u4 4) u28 28),Z2495,Z2495⟩,⟨Z3471,Z7703,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3784,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1051,(R Z4824 u76 76),Z1051,Z1051⟩,⟨(R u7 Z1990 7),Z5543,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2678,(R Z6865 u4 4),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z326 71),(R Z4022 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4960,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2187 u122 122),(R Z5670 u100 100),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2904 u64 64),Z7026,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z559,(R Z4371 u96 96),Z559,Z559⟩,⟨(R u63 Z1566 63),Z5216,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2377 126),Z5845,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7445 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4651,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,Z5425,Z1819,Z1819⟩,⟨(R u121 Z2541 121),(R Z6757 u4 4),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3533,(R Z7742 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1101 u18 18),(R (R (R Z4846 u76 76) u100 100) u120 120),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2035,(R Z5584 u120 120),Z2035,Z2035⟩,⟨(R u117 Z2746 117),Z6892,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z362 71),Z4083,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,(R Z4984 u96 96),Z1358,Z1358⟩,⟨(R u107 Z2236 107),Z5710,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 Z2963 121),Z7176,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z646,(R Z4431 u96 96),Z646,Z646⟩,⟨(R Z1630 u64 64),(R Z5239 u96 96),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2429,(R Z6309 u28 28),Z2429,Z2429⟩,⟨Z3375,Z7481,Z3375,Z3375⟩⟩,⟨⟨Z799,(R Z4699 u120 120),Z799,Z799⟩,⟨Z1899,(R Z5447 u100 100),Z1899,Z1899⟩,⟨(R u82 Z2596 82),(R Z6784 u4 4),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3616,Z7780,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3878,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z4877 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5609 u96 96),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u62 Z2786 62),Z6935,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4207 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,Z5006,Z1388,Z1388⟩,⟨Z2262,(R Z5744 u120 120),Z2262,Z2262⟩,⟨(R u121 Z3059 121),Z7334,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z676,(R Z4496 u100 100),Z676,Z676⟩,⟨(R u65 Z1704 65),Z5261,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2475 u64 64),(R Z6718 u4 4),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3427,(R Z7633 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z849 65),(R Z4746 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1942,Z5483,Z1942,Z1942⟩,⟨Z2642,(R Z6822 u4 4),Z2642,Z2642⟩,⟨Z3674,Z7834,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3757,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R Z4806 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1969,(R Z5524 u100 100),Z1969,Z1969⟩,⟨Z2666,(R Z6851 u4 4),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z307 7),(R Z3995 u76 76),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u20 Z1199 20),Z4930,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2162,(R (R Z5650 u96 96) u120 120),Z2162,Z2162⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6995 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z493,(R Z4318 u96 96),Z493,Z493⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5044 u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2346 u125 125),(R Z5820 u120 120),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R Z3123 u122 122),Z7396,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z716 7),Z4571,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1762 u100 100),Z5298,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2500,(R Z6742 u4 4),Z2500,Z2500⟩,⟨Z3509,Z7723,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3792,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1058 117),(R (R Z4830 u76 76) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1997 7),Z5549,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u20 Z2682 20),(R Z6869 u4 4),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4030 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),Z4968,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2219 107),(R (R Z5684 u100 100) u120 120),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u57 Z2939 57),Z7030,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z609,Z4391,Z609,Z609⟩,⟨(R Z1600 u96 96),(R Z5222 u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u126 Z2386 126),(R Z5860 u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3319,(R Z7449 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z754,(R Z4663 u120 120),Z754,Z754⟩,⟨Z1824,(R (R Z5431 u96 96) u100 100),Z1824,Z1824⟩,⟨(R u121 Z2548 121),(R Z6763 u4 4),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,(R Z7752 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3860,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u82 Z1108 82),(R Z4852 u76 76),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2046,(R (R Z5591 u96 96) u100 100),Z2046,Z2046⟩,⟨(R u117 Z2755 117),Z6919,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z366 71),Z4095,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),(R Z4989 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2240 107),Z5715,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7200,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z651,(R Z4443 u96 96),Z651,Z651⟩,⟨(R u1 Z1663 1),(R (R Z5244 u96 96) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2438 107),(R Z6493 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3382,Z7488,Z3382,Z3382⟩⟩,⟨⟨(R Z808 u96 96),Z4704,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u117 Z1905 117),(R Z5452 u100 100),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u82 Z2605 82),(R Z6789 u4 4),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3620,Z7792,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z269,Z3882,Z269,Z269⟩,⟨(R u71 Z1163 71),(R Z4884 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5614 u96 96) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 Z2792 62),Z6942,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4221,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,Z5013,Z1392,Z1392⟩,⟨Z2280,Z5762,Z2280,Z2280⟩,⟨(R (R Z3093 u28 28) u64 64),Z7340,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z680,(R (R Z4504 u100 100) u120 120),Z680,Z680⟩,⟨Z1724,Z5266,Z1724,Z1724⟩,⟨(R Z2480 u64 64),(R Z6722 u4 4),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3439,Z7657,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z856 65),(R Z4770 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1948,Z5489,Z1948,Z1948⟩,⟨Z2646,(R Z6831 u4 4),Z2646,Z2646⟩,⟨Z3689,Z7851,Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37875 ok37875)
